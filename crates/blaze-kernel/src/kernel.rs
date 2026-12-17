//! Trusted Proof Kernel (`ProofKernel`).
//!
//! This module is the **immutable narrow waist** of `blaze-kernel`:
//! - **Zero proof search, zero backtracking:** replay of flat, topologically
//!   ordered certificates plus trusted table lookups.
//! - **Reuses `blaze_qtt::Qty` directly:** zero multiplicity duplication (`Zero` erased at
//!   runtime, `One` linear exact-once, `Many` unrestricted).
//! - **4 Universal Checking Primitives:**
//!   1. QTT multiplicity & ghost-erasure checker ([`ProofKernel::verify_qtt`]).
//!   2. Definitional & congruence equality checker ([`ProofKernel::verify_equality`]).
//!   3. Interval & difference-logic arithmetic checker ([`ProofKernel::verify_arith`]).
//!   4. Horn-clause derivation + non-monotonic linear resource/frame checker discharging into the
//!      canonical narrow-waist **[`MemSafetyProof`]** ([`ProofKernel::certify_mem_safety`]).
//! - **Open [`ProofProducer`] seam:** any untrusted solver (egglog, linear resource solver,
//!   interval oracle, future SMT/polyhedral/neural synthesizers) plugs in and emits a
//!   [`KernelProof`] verified by the exact same tiny kernel.
//! - **Zero-overhead cross-game composition ([`ProofKernel::verify_composition`]):** functions
//!   proven under `BorrowGame`, `RegionGame`, `SepLogicGame`, or `StaticCap` compose directly
//!   across [`VerifiedMemSafety`] with **0 wrapper allocations and 0 runtime tag bytes**.

#![blaze::sans_io]

use blaze_blake3::{Engine, Hasher as Blake3Hasher, Mode};
use blaze_own::{Alloc, AllocFailure, DropWith, FixedVec, cap::CompactVec};
pub use blaze_qtt::Qty;

use crate::graph::{DefHash, qty_tag};

/// Strict intersection of half-open byte spans, including zero-length frames.
pub(crate) fn spans_overlap(a_lo: i128, a_hi: i128, b_lo: i128, b_hi: i128) -> bool {
    a_lo.max(b_lo) < a_hi.min(b_hi)
}

/// Maximum tuple arity for Horn-clause facts and atoms.
pub const MAX_ARITY: usize = 4;
/// Maximum number of body atoms in a single Horn clause.
pub const MAX_BODY_ATOMS: usize = 4;
/// Maximum number of inequality (`!=`) guards in a single Horn clause.
pub const MAX_NEQ_CONSTRAINTS: usize = 4;
/// Maximum number of logical variables in a Horn clause or rewrite pattern.
pub const MAX_RULE_VARS: usize = 16;
/// Maximum arity of an e-node / term application in equality certificates.
pub const MAX_ENODE_ARITY: usize = 4;
/// Maximum number of bindings checked in one linear-time QTT certificate.
pub const MAX_QTT_CERT_BINDINGS: usize = 64;
/// Maximum branch nesting depth in a QTT certificate.
pub const MAX_QTT_CERT_DEPTH: usize = 16;
/// Maximum number of resource slots on a function's [`BoundaryContract`].
pub const MAX_BOUNDARY_SLOTS: usize = 16;
/// Maximum number of live resources tracked during linear resource proof replay.
pub const MAX_TRACKED_RESOURCES: usize = 64;
/// Maximum number of active loans tracked during linear resource proof replay.
pub const MAX_TRACKED_LOANS: usize = 64;
/// Maximum difference-logic chain edges in an [`ArithProof`].
pub const MAX_DIFF_CHAIN: usize = 16;

const DOMAIN_PROOF_TREE: &[u8] = b"blaze-kernel.v1.proof_tree";
const DOMAIN_EQ_TERM: &[u8] = b"blaze-kernel.v1.eq_term";
const DOMAIN_EQ_PROOF: &[u8] = b"blaze-kernel.v1.eq_proof";
const DOMAIN_ARITH_PROOF: &[u8] = b"blaze-kernel.v1.arith_proof";
const DOMAIN_RESOURCE_PROOF: &[u8] = b"blaze-kernel.v1.resource_proof";
const DOMAIN_MEM_SAFETY: &[u8] = b"blaze-kernel.v1.mem_safety";
const DOMAIN_COMPOSITION: &[u8] = b"blaze-kernel.v1.composition";

// ---------------------------------------------------------------------------
// 1. Shared Flat Certificate Primitives (Horn Clauses, Equality, Arith, Resource)
// ---------------------------------------------------------------------------

/// Dense identifier for a predicate/relation in Horn-clause rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RelationId(pub u16);

/// Dense identifier for an inference rule or equality axiom.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(pub u32);

/// Dense identifier for an e-class in an e-graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EClassId(pub u32);

/// Semantic function/type constructor symbol in an e-node or equality term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermOp(pub u32);

/// Identifier for a memory resource / place / heaplet handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ResourceId(pub u32);

/// Identifier for a lexical scope or arena region.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopeId(pub u32);

/// Disjointness equivalence class: two distinct classes represent provably non-overlapping
/// memory footprints (via borrow disjointness, region separation, `P * Q`, or slice split).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DisjointClass(pub u32);

/// Identifier for a borrow loan handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LoanId(pub u32);

/// Flat integer-encoded ground tuple (`rel(args[0..arity])`).
///
/// Unused trailing elements in `args[arity..MAX_ARITY]` are canonically zeroed so equality,
/// ordering, and hashing are completely canonical.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Fact {
    pub rel: RelationId,
    pub arity: u8,
    pub args: [u32; MAX_ARITY],
}

impl Fact {
    pub(crate) fn is_canonical(&self) -> bool {
        let n = usize::from(self.arity);
        self.args.get(n..).is_some_and(|tail| tail.iter().all(|&arg| arg == 0))
    }

    #[inline]
    #[must_use]
    pub const fn new1(rel: RelationId, a: u32) -> Self {
        Self { rel, arity: 1, args: [a, 0, 0, 0] }
    }

    #[inline]
    #[must_use]
    pub const fn new2(rel: RelationId, a: u32, b: u32) -> Self {
        Self { rel, arity: 2, args: [a, b, 0, 0] }
    }

    #[inline]
    #[must_use]
    pub const fn new3(rel: RelationId, a: u32, b: u32, c: u32) -> Self {
        Self { rel, arity: 3, args: [a, b, c, 0] }
    }

    #[inline]
    #[must_use]
    pub const fn new4(rel: RelationId, a: u32, b: u32, c: u32, d: u32) -> Self {
        Self { rel, arity: 4, args: [a, b, c, d] }
    }

    /// Returns the active `args[0..arity]` slice.
    #[inline]
    #[must_use]
    pub fn args_slice(&self) -> &[u32] {
        self.args.get(..usize::from(self.arity)).unwrap_or(&self.args)
    }
}

/// Argument slot in a Horn-clause [`Atom`]: either a ground constant or a rule variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArgPattern {
    Const(u32),
    Var(u16),
}

/// Predicate pattern inside a [`HornClause`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Atom {
    pub rel: RelationId,
    pub arity: u8,
    pub args: [ArgPattern; MAX_ARITY],
}

impl Atom {
    #[inline]
    #[must_use]
    pub const fn new1(rel: RelationId, a: ArgPattern) -> Self {
        Self { rel, arity: 1, args: [a, ArgPattern::Const(0), ArgPattern::Const(0), ArgPattern::Const(0)] }
    }

    #[inline]
    #[must_use]
    pub const fn new2(rel: RelationId, a: ArgPattern, b: ArgPattern) -> Self {
        Self { rel, arity: 2, args: [a, b, ArgPattern::Const(0), ArgPattern::Const(0)] }
    }

    #[inline]
    #[must_use]
    pub const fn new3(rel: RelationId, a: ArgPattern, b: ArgPattern, c: ArgPattern) -> Self {
        Self { rel, arity: 3, args: [a, b, c, ArgPattern::Const(0)] }
    }

    #[inline]
    #[must_use]
    pub const fn new4(rel: RelationId, a: ArgPattern, b: ArgPattern, c: ArgPattern, d: ArgPattern) -> Self {
        Self { rel, arity: 4, args: [a, b, c, d] }
    }
}

/// Positive Horn clause `head :- body[0], ..., body[body_len - 1], neq[0], ...`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HornClause {
    pub id: RuleId,
    pub head: Atom,
    pub body_len: u8,
    pub body: [Atom; MAX_BODY_ATOMS],
    pub neq_len: u8,
    pub neq: [(u16, u16); MAX_NEQ_CONSTRAINTS],
}

impl HornClause {
    /// Creates a Horn clause with 1 body atom and no inequality guards.
    #[must_use]
    pub const fn rule1(id: RuleId, head: Atom, b0: Atom) -> Self {
        let empty = Atom::new1(RelationId(0), ArgPattern::Const(0));
        Self {
            id,
            head,
            body_len: 1,
            body: [b0, empty, empty, empty],
            neq_len: 0,
            neq: [(0, 0); MAX_NEQ_CONSTRAINTS],
        }
    }

    /// Creates a Horn clause with 2 body atoms and no inequality guards.
    #[must_use]
    pub const fn rule2(id: RuleId, head: Atom, b0: Atom, b1: Atom) -> Self {
        let empty = Atom::new1(RelationId(0), ArgPattern::Const(0));
        Self {
            id,
            head,
            body_len: 2,
            body: [b0, b1, empty, empty],
            neq_len: 0,
            neq: [(0, 0); MAX_NEQ_CONSTRAINTS],
        }
    }

    /// Creates a Horn clause with 3 body atoms and no inequality guards.
    #[must_use]
    pub const fn rule3(id: RuleId, head: Atom, b0: Atom, b1: Atom, b2: Atom) -> Self {
        let empty = Atom::new1(RelationId(0), ArgPattern::Const(0));
        Self {
            id,
            head,
            body_len: 3,
            body: [b0, b1, b2, empty],
            neq_len: 0,
            neq: [(0, 0); MAX_NEQ_CONSTRAINTS],
        }
    }

    /// Attaches a variable inequality constraint `var_a != var_b` to this clause.
    #[must_use]
    pub fn with_neq(mut self, var_a: u16, var_b: u16) -> Self {
        let idx = usize::from(self.neq_len);
        if let Some(slot) = self.neq.get_mut(idx) {
            *slot = (var_a, var_b);
            self.neq_len = self.neq_len.saturating_add(1);
        } else {
            // Preserve the infallible builder API, but make the clause invalid
            // instead of silently weakening it by discarding a guard.
            self.neq_len = u8::MAX;
        }
        self
    }
}

/// Justification for a single step in a linear [`ProofTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepDerivation {
    /// Ground EDB axiom present in the declared base facts.
    Base,
    /// Derived by applying `rule` to strictly earlier step indices `premises[0..premise_len]`.
    Derived {
        rule: RuleId,
        premise_len: u8,
        premises: [u32; MAX_BODY_ATOMS],
    },
}

/// One step in a topologically ordered Horn-clause [`ProofTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofStep {
    pub fact: Fact,
    pub derivation: StepDerivation,
}

/// Self-contained, topologically ordered Horn-clause derivation certificate.
///
/// Every premise step index strictly precedes the step that references it, enabling single-pass
/// replay with one trusted table lookup per step.
#[blaze::linear]
pub struct ProofTree {
    pub goal: Fact,
    pub steps: CompactVec<ProofStep>,
    pub digest: DefHash,
}

impl ProofTree {
    /// Frees the step buffer back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.steps.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ProofTree {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Computes the canonical BLAKE3 commitment over a [`ProofTree`]'s goal and steps.
#[must_use]
pub fn compute_proof_tree_digest(goal: Fact, steps: &[ProofStep]) -> DefHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(DOMAIN_PROOF_TREE);
    hash_fact(&mut h, &goal);
    let len = u64::try_from(steps.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    for step in steps {
        hash_fact(&mut h, &step.fact);
        match step.derivation {
            StepDerivation::Base => {
                h.update(&[0u8]);
            }
            StepDerivation::Derived { rule, premise_len, premises } => {
                h.update(&[1u8, premise_len]);
                h.update(&rule.0.to_le_bytes());
                for &p in premises.iter().take(usize::from(premise_len)) {
                    h.update(&p.to_le_bytes());
                }
            }
        }
    }
    DefHash(h.finalize())
}

fn hash_fact(h: &mut Blake3Hasher, fact: &Fact) {
    h.update(&fact.rel.0.to_le_bytes());
    h.update(&[fact.arity]);
    for &arg in fact.args.iter().take(usize::from(fact.arity)) {
        h.update(&arg.to_le_bytes());
    }
}

// ---------------------------------------------------------------------------
// 2. Definitional / Congruence Equality Certificates (Egglog -> Kernel)
// ---------------------------------------------------------------------------

/// Term node inside an [`EqualityProof`]'s immutable DAG table.
///
/// Every child `args[i]` MUST satisfy `args[i] < self_idx` (checked once by the kernel).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EqTermNode {
    pub op: TermOp,
    pub arity: u8,
    pub args: [u32; MAX_ENODE_ARITY],
}

impl EqTermNode {
    /// Nullary constant / atomic type / symbol term.
    #[inline]
    #[must_use]
    pub const fn leaf(op: TermOp) -> Self {
        Self { op, arity: 0, args: [0; MAX_ENODE_ARITY] }
    }

    /// Unary application `op(a0)`.
    #[inline]
    #[must_use]
    pub const fn app1(op: TermOp, a0: u32) -> Self {
        Self { op, arity: 1, args: [a0, 0, 0, 0] }
    }

    /// Binary application `op(a0, a1)`.
    #[inline]
    #[must_use]
    pub const fn app2(op: TermOp, a0: u32, a1: u32) -> Self {
        Self { op, arity: 2, args: [a0, a1, 0, 0] }
    }
}

/// Declared equality axiom trusted by the kernel (ground hash identity or shallow pattern).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeclaredEqAxiom {
    pub rule_id: RuleId,
    /// Canonical hash of the left-hand term (computed via [`hash_eq_term`]).
    pub lhs_hash: DefHash,
    /// Canonical hash of the right-hand term (computed via [`hash_eq_term`]).
    pub rhs_hash: DefHash,
}

/// Computes the canonical BLAKE3 hash of a term given its children's already-computed hashes.
#[must_use]
pub fn hash_eq_term(op: TermOp, child_hashes: &[DefHash]) -> DefHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(DOMAIN_EQ_TERM);
    h.update(&op.0.to_le_bytes());
    let arity = u8::try_from(child_hashes.len()).unwrap_or(u8::MAX);
    h.update(&[arity]);
    for ch in child_hashes {
        h.update(ch.as_bytes());
    }
    DefHash(h.finalize())
}

/// One linear proof step in an [`EqualityProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EqStep {
    /// Reflexivity: `term == term`.
    Refl { term: u32 },
    /// Symmetry: if `step` proved `a == b`, proves `b == a`.
    Sym { step: u32 },
    /// Transitivity: if `left` proved `a == b` and `right` proved `b == c`, proves `a == c`.
    Trans { left: u32, right: u32 },
    /// Congruence: `op(a_0..a_{k-1}) == op(b_0..b_{k-1})` from `arg_steps[i]: a_i == b_i`.
    Cong {
        lhs: u32,
        rhs: u32,
        arity: u8,
        arg_steps: [u32; MAX_ENODE_ARITY],
    },
    /// Declared axiom application: `lhs == rhs` witnessed by `rule_id`.
    Axiom {
        rule_id: RuleId,
        lhs: u32,
        rhs: u32,
    },
}

/// Self-contained congruence & rewrite equality certificate.
#[blaze::linear]
pub struct EqualityProof {
    pub lhs_term: u32,
    pub rhs_term: u32,
    pub terms: CompactVec<EqTermNode>,
    pub steps: CompactVec<EqStep>,
    pub digest: DefHash,
}

impl EqualityProof {
    /// Frees the term and step buffers back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.steps.free();
        self.terms.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for EqualityProof {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Computes the canonical BLAKE3 commitment over an [`EqualityProof`].
#[must_use]
pub fn compute_eq_proof_digest(
    lhs_term: u32,
    rhs_term: u32,
    terms: &[EqTermNode],
    steps: &[EqStep],
) -> DefHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(DOMAIN_EQ_PROOF);
    h.update(&lhs_term.to_le_bytes());
    h.update(&rhs_term.to_le_bytes());
    let tlen = u64::try_from(terms.len()).unwrap_or(u64::MAX);
    h.update(&tlen.to_le_bytes());
    for t in terms {
        h.update(&t.op.0.to_le_bytes());
        h.update(&[t.arity]);
        for &arg in t.args.iter().take(usize::from(t.arity)) {
            h.update(&arg.to_le_bytes());
        }
    }
    let slen = u64::try_from(steps.len()).unwrap_or(u64::MAX);
    h.update(&slen.to_le_bytes());
    for step in steps {
        match *step {
            EqStep::Refl { term } => {
                h.update(&[0u8]);
                h.update(&term.to_le_bytes());
            }
            EqStep::Sym { step: s } => {
                h.update(&[1u8]);
                h.update(&s.to_le_bytes());
            }
            EqStep::Trans { left, right } => {
                h.update(&[2u8]);
                h.update(&left.to_le_bytes());
                h.update(&right.to_le_bytes());
            }
            EqStep::Cong { lhs, rhs, arity, arg_steps } => {
                h.update(&[3u8, arity]);
                h.update(&lhs.to_le_bytes());
                h.update(&rhs.to_le_bytes());
                for &s in arg_steps.iter().take(usize::from(arity)) {
                    h.update(&s.to_le_bytes());
                }
            }
            EqStep::Axiom { rule_id, lhs, rhs } => {
                h.update(&[4u8]);
                h.update(&rule_id.0.to_le_bytes());
                h.update(&lhs.to_le_bytes());
                h.update(&rhs.to_le_bytes());
            }
        }
    }
    DefHash(h.finalize())
}

// ---------------------------------------------------------------------------
// 3. Interval / Difference-Logic Arithmetic Certificates (ArithOracle -> Kernel)
// ---------------------------------------------------------------------------

/// One difference-logic constraint edge `from - to <= weight` used inside a linear proof chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiffEdgeWitness {
    pub from_var: u16,
    pub to_var: u16,
    pub weight: i128,
}

/// Exact arithmetic obligation discharged in linear time by [`ProofKernel::verify_arith`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithClaim {
    /// Proves `0 <= idx_lo <= idx_hi < len_lo <= len_hi` (bounds check eliminated).
    InBounds {
        idx_lo: i128,
        idx_hi: i128,
        len_lo: i128,
        len_hi: i128,
    },
    /// Proves half-open byte intervals `[a_lo, a_hi)` and `[b_lo, b_hi)` are disjoint.
    DisjointByteRanges {
        a_lo: i128,
        a_hi: i128,
        b_lo: i128,
        b_hi: i128,
    },
    /// Proves `[base, base + len)` splits cleanly into disjoint `[base, base + mid)` and
    /// `[base + mid, base + len)` with zero overflow.
    SlicePartition {
        base: i128,
        len: i128,
        mid: i128,
    },
    /// Proves `start_var - end_var <= required_max` via telescoping sum of `diff_chain`.
    DifferenceBound {
        start_var: u16,
        end_var: u16,
        required_max: i128,
    },
}

/// Self-contained arithmetic certificate checked in `O(|diff_chain|)` by [`ProofKernel`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArithProof {
    pub claim: ArithClaim,
    pub diff_chain: FixedVec<DiffEdgeWitness, MAX_DIFF_CHAIN>,
    pub digest: DefHash,
}

/// Computes the canonical BLAKE3 commitment over an [`ArithProof`].
#[must_use]
pub fn compute_arith_proof_digest(
    claim: ArithClaim,
    diff_chain: &[DiffEdgeWitness],
) -> DefHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(DOMAIN_ARITH_PROOF);
    match claim {
        ArithClaim::InBounds { idx_lo, idx_hi, len_lo, len_hi } => {
            h.update(&[0u8]);
            h.update(&idx_lo.to_le_bytes());
            h.update(&idx_hi.to_le_bytes());
            h.update(&len_lo.to_le_bytes());
            h.update(&len_hi.to_le_bytes());
        }
        ArithClaim::DisjointByteRanges { a_lo, a_hi, b_lo, b_hi } => {
            h.update(&[1u8]);
            h.update(&a_lo.to_le_bytes());
            h.update(&a_hi.to_le_bytes());
            h.update(&b_lo.to_le_bytes());
            h.update(&b_hi.to_le_bytes());
        }
        ArithClaim::SlicePartition { base, len, mid } => {
            h.update(&[2u8]);
            h.update(&base.to_le_bytes());
            h.update(&len.to_le_bytes());
            h.update(&mid.to_le_bytes());
        }
        ArithClaim::DifferenceBound { start_var, end_var, required_max } => {
            h.update(&[3u8]);
            h.update(&start_var.to_le_bytes());
            h.update(&end_var.to_le_bytes());
            h.update(&required_max.to_le_bytes());
        }
    }
    let len = u64::try_from(diff_chain.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    for edge in diff_chain {
        h.update(&edge.from_var.to_le_bytes());
        h.update(&edge.to_var.to_le_bytes());
        h.update(&edge.weight.to_le_bytes());
    }
    DefHash(h.finalize())
}

// ---------------------------------------------------------------------------
// 4. QTT Multiplicity & Ghost Erasure Certificate
// ---------------------------------------------------------------------------

/// Binding declared at entry to a [`QttTermCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QttBindingDecl {
    pub id: u16,
    pub qty: Qty,
    pub node: DefHash,
}

/// Linear sequence of QTT resource-checking operations checked in one pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QttCheckOp {
    /// Uses `binding` inside context multiplicity `ctx_qty`. If `sink_is_runtime` is true and the
    /// binding has `Qty::Zero`, the kernel rejects with [`KernelError::GhostLeakToRuntime`].
    Use {
        binding: u16,
        ctx_qty: Qty,
        sink_is_runtime: bool,
    },
    /// Explicitly erases a `Qty::Zero` ghost witness at compile time (0 runtime bytes).
    EraseGhost { binding: u16 },
    /// Opens a structured branch (`if` / `match`) saving pre-branch usage counts.
    BranchBegin,
    /// Switches to the alternate branch arm, recording the previous arm's final usage counts.
    BranchAlt,
    /// Joins all arms, verifying identical `Qty::One` consumption on every arm.
    BranchEnd,
}

/// Linear-time checkable QTT certificate for one function or proof obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QttTermCert {
    pub bindings: FixedVec<QttBindingDecl, MAX_QTT_CERT_BINDINGS>,
    pub ops: FixedVec<QttCheckOp, 128>,
}

impl QttTermCert {
    /// Creates an empty QTT certificate.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { bindings: FixedVec::new(), ops: FixedVec::new() }
    }
}

/// Summary produced by [`ProofKernel::verify_qtt`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedQtt {
    pub erased_ghosts: u32,
    pub linear_consumed: u32,
    pub ghost_nodes_remaining: u32,
}

// ---------------------------------------------------------------------------
// 5. Non-Monotonic Linear Resource / Frame Certificate & Canonical MemSafetyProof
// ---------------------------------------------------------------------------

/// Memory access discipline across a function or composition boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum AccessMode {
    /// Immutable shared read (`&T`).
    SharedRead = 0,
    /// Unique mutable access (`&mut T`).
    ExclusiveWrite = 1,
    /// Owned linear consumption (by-value move / `#[blaze::linear]`).
    OwnedConsume = 2,
}

impl AccessMode {
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::SharedRead => 0,
            Self::ExclusiveWrite => 1,
            Self::OwnedConsume => 2,
        }
    }

    /// True if this access requires exclusive non-aliased ownership.
    #[inline]
    #[must_use]
    pub const fn is_exclusive(self) -> bool {
        match self {
            Self::SharedRead => false,
            Self::ExclusiveWrite | Self::OwnedConsume => true,
        }
    }
}

/// Provenance tag naming which library game generated a [`MemSafetyProof`].
///
/// Purely informational: [`ProofKernel`] enforces the exact same universal invariants regardless
/// of which game emitted the proof!
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum SafetyGameKind {
    Borrow = 0,
    Region = 1,
    SepLogic = 2,
    StaticCap = 3,
}

impl SafetyGameKind {
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Borrow => 0,
            Self::Region => 1,
            Self::SepLogic => 2,
            Self::StaticCap => 3,
        }
    }
}

/// One resource obligation at a function's ABI boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ResourceSlot {
    pub res: ResourceId,
    pub mode: AccessMode,
    pub qty: Qty,
    pub scope: ScopeId,
    pub disjoint_group: DisjointClass,
}

/// Canonical boundary contract shared by all safety games.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryContract {
    pub slots: FixedVec<ResourceSlot, MAX_BOUNDARY_SLOTS>,
}

impl BoundaryContract {
    /// Creates an empty boundary contract.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { slots: FixedVec::new() }
    }
}

/// One non-monotonic linear resource / frame transition step checked by [`ProofKernel::verify_resource`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceOp {
    /// Introduces a resource live in `scope` with byte span `[byte_lo, byte_hi)`.
    Alloc {
        res: ResourceId,
        mode: AccessMode,
        qty: Qty,
        scope: ScopeId,
        disjoint_group: DisjointClass,
        byte_lo: i128,
        byte_hi: i128,
    },
    /// Creates a shared loan `&src` active in `scope`.
    BorrowShared {
        src: ResourceId,
        loan: LoanId,
        scope: ScopeId,
    },
    /// Creates an exclusive loan `&mut src` active in `scope`.
    BorrowMut {
        src: ResourceId,
        loan: LoanId,
        scope: ScopeId,
    },
    /// Non-monotonically ends an active loan, restoring access to its source resource.
    ReleaseLoan {
        loan: LoanId,
    },
    /// Separating conjunction split `whole -> left * right` at `split_at`, linearly consuming
    /// `whole` and producing two provably disjoint sub-resources.
    SplitFrame {
        whole: ResourceId,
        left: ResourceId,
        right: ResourceId,
        left_group: DisjointClass,
        right_group: DisjointClass,
        split_at: i128,
    },
    /// Recombines two contiguous disjoint frames `left * right -> whole`.
    JoinFrame {
        left: ResourceId,
        right: ResourceId,
        whole: ResourceId,
        whole_group: DisjointClass,
    },
    /// Exact-once consumption of `res`.
    Consume {
        res: ResourceId,
    },
    /// Non-monotonic region teardown: ends `scope` and verifies zero active loans escape it.
    EndScope {
        scope: ScopeId,
    },
}

/// Linear resource & frame transition trace checked in `O(|ops|)` by [`ProofKernel::verify_resource`].
#[blaze::linear]
pub struct ResourceProof {
    pub ops: CompactVec<ResourceOp>,
    pub digest: DefHash,
}

impl ResourceProof {
    /// Frees the operation buffer back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.ops.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ResourceProof {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Computes the canonical BLAKE3 commitment over a [`ResourceProof`]'s operations.
#[must_use]
pub fn compute_resource_proof_digest(ops: &[ResourceOp]) -> DefHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(DOMAIN_RESOURCE_PROOF);
    let len = u64::try_from(ops.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    for op in ops {
        match *op {
            ResourceOp::Alloc { res, mode, qty, scope, disjoint_group, byte_lo, byte_hi } => {
                h.update(&[0u8, mode.tag(), qty_tag(qty)]);
                h.update(&res.0.to_le_bytes());
                h.update(&scope.0.to_le_bytes());
                h.update(&disjoint_group.0.to_le_bytes());
                h.update(&byte_lo.to_le_bytes());
                h.update(&byte_hi.to_le_bytes());
            }
            ResourceOp::BorrowShared { src, loan, scope } => {
                h.update(&[1u8]);
                h.update(&src.0.to_le_bytes());
                h.update(&loan.0.to_le_bytes());
                h.update(&scope.0.to_le_bytes());
            }
            ResourceOp::BorrowMut { src, loan, scope } => {
                h.update(&[2u8]);
                h.update(&src.0.to_le_bytes());
                h.update(&loan.0.to_le_bytes());
                h.update(&scope.0.to_le_bytes());
            }
            ResourceOp::ReleaseLoan { loan } => {
                h.update(&[3u8]);
                h.update(&loan.0.to_le_bytes());
            }
            ResourceOp::SplitFrame { whole, left, right, left_group, right_group, split_at } => {
                h.update(&[4u8]);
                h.update(&whole.0.to_le_bytes());
                h.update(&left.0.to_le_bytes());
                h.update(&right.0.to_le_bytes());
                h.update(&left_group.0.to_le_bytes());
                h.update(&right_group.0.to_le_bytes());
                h.update(&split_at.to_le_bytes());
            }
            ResourceOp::JoinFrame { left, right, whole, whole_group } => {
                h.update(&[5u8]);
                h.update(&left.0.to_le_bytes());
                h.update(&right.0.to_le_bytes());
                h.update(&whole.0.to_le_bytes());
                h.update(&whole_group.0.to_le_bytes());
            }
            ResourceOp::Consume { res } => {
                h.update(&[6u8]);
                h.update(&res.0.to_le_bytes());
            }
            ResourceOp::EndScope { scope } => {
                h.update(&[7u8]);
                h.update(&scope.0.to_le_bytes());
            }
        }
    }
    DefHash(h.finalize())
}

/// Canonical narrow-waist memory safety certificate discharged by ANY safety game
/// (`BorrowGame`, `RegionGame`, `SepLogicGame`, `StaticCap`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemSafetyProof {
    pub fn_hash: DefHash,
    pub game: SafetyGameKind,
    pub abi_boundary: BoundaryContract,
    pub derivation_goal: Fact,
    pub derivation_digest: DefHash,
    pub resource_digest: DefHash,
    pub arith_digest: Option<DefHash>,
    pub qtt_erased_ghosts: u32,
    pub qtt_linear_consumed: u32,
    /// Must be `0` — enforces zero runtime tags / zero wrapper overhead across game boundaries.
    pub runtime_tag_bytes: u8,
    pub proof_digest: DefHash,
}

/// Computes the canonical BLAKE3 commitment over all fields of a [`MemSafetyProof`] except
/// `proof_digest`.
#[must_use]
pub fn compute_mem_safety_digest(proof: &MemSafetyProof) -> DefHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(DOMAIN_MEM_SAFETY);
    h.update(proof.fn_hash.as_bytes());
    h.update(&[proof.game.tag(), proof.runtime_tag_bytes]);
    let slot_len = u64::try_from(proof.abi_boundary.slots.len()).unwrap_or(u64::MAX);
    h.update(&slot_len.to_le_bytes());
    for slot in proof.abi_boundary.slots.as_slice() {
        h.update(&slot.res.0.to_le_bytes());
        h.update(&[slot.mode.tag(), qty_tag(slot.qty)]);
        h.update(&slot.scope.0.to_le_bytes());
        h.update(&slot.disjoint_group.0.to_le_bytes());
    }
    hash_fact(&mut h, &proof.derivation_goal);
    h.update(proof.derivation_digest.as_bytes());
    h.update(proof.resource_digest.as_bytes());
    match proof.arith_digest {
        Some(ad) => {
            h.update(&[1u8]);
            h.update(ad.as_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    h.update(&proof.qtt_erased_ghosts.to_le_bytes());
    h.update(&proof.qtt_linear_consumed.to_le_bytes());
    DefHash(h.finalize())
}

/// Unforgeable proof token (Rule 74 `verify-once`) produced ONLY by
/// [`ProofKernel::certify_mem_safety`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedMemSafety {
    proof: MemSafetyProof,
}

impl VerifiedMemSafety {
    /// Returns the certified [`MemSafetyProof`].
    #[inline]
    #[must_use]
    pub const fn proof(&self) -> &MemSafetyProof {
        &self.proof
    }

    /// Function content hash certified by this token.
    #[inline]
    #[must_use]
    pub const fn fn_hash(&self) -> DefHash {
        self.proof.fn_hash
    }

    /// Game provenance that emitted this certificate.
    #[inline]
    #[must_use]
    pub const fn game(&self) -> SafetyGameKind {
        self.proof.game
    }
}

/// Explicit argument binding from one caller resource slot to one callee resource slot across a
/// cross-game call boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallBinding {
    pub caller_slot: u8,
    pub callee_slot: u8,
}

/// One callee invocation inside a cross-game composition check.
#[derive(Clone, Copy, Debug)]
pub struct CalleeInvocation<'a> {
    pub callee: &'a VerifiedMemSafety,
    pub bindings: &'a [CallBinding],
}

/// Verified cross-game composition witness returned by [`ProofKernel::verify_composition`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompositionProof {
    pub caller_hash: DefHash,
    pub callee_count: u32,
    pub checked_bindings: u32,
    pub wrapper_allocations: u32,
    pub runtime_tag_bytes: u8,
    pub digest: DefHash,
}

/// Unified certificate enum emitted by any untrusted [`ProofProducer`] and checked by
/// [`ProofKernel`].
#[blaze::linear]
pub enum KernelProof {
    Derivation(ProofTree),
    Equality(EqualityProof),
    Arithmetic(ArithProof),
    Resource(ResourceProof),
}

impl KernelProof {
    /// Frees any owned certificate buffers back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Derivation(t) => t.free(),
            Self::Equality(e) => e.free(),
            Self::Arithmetic(_) => {}
            Self::Resource(r) => r.free(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for KernelProof {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Open pluggable solver seam: any untrusted solver (egglog, linear resource solver, interval
/// arithmetic oracle, or future SMT/polyhedral/neural synthesizer) implements `ProofProducer`
/// to emit a [`KernelProof`] checked by [`ProofKernel`].
pub trait ProofProducer {
    /// Solver-specific query input.
    type Query;
    /// Solver-specific failure diagnostic.
    type Error;

    /// Solves `query` and emits a self-contained [`KernelProof`] for kernel verification.
    fn produce(
        &mut self,
        query: &Self::Query,
    ) -> Result<KernelProof, Self::Error> using alloc: Alloc<'_>;
}

// ---------------------------------------------------------------------------
// 6. Kernel Error Types & Verification Routines
// ---------------------------------------------------------------------------

/// Typed error returned whenever a certificate fails verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelError {
    /// Allocator failure inside verification scratch.
    AllocFailed,
    /// Certificate BLAKE3 digest did not match its recomputed canonical commitment (tampering).
    DigestMismatch,
    /// Non-zero runtime wrapper tag bytes rejected (violates zero-overhead waist invariant).
    NonZeroRuntimeOverhead { tag_bytes: u8 },
    /// Empty proof where at least one step was required.
    EmptyProof,
    /// Proof root did not match claimed goal.
    GoalMismatch,
    /// Proof step references a future or out-of-range step (non-topological / cyclic).
    NonTopologicalStep { step: u32, referenced: u32 },
    /// Claimed `Base` step was not present in the declared trusted base facts.
    UntrustedBaseFact(Fact),
    /// Referenced rule ID does not exist in the declared rule table.
    UnknownRule(RuleId),
    /// Rule premise count or unification failed.
    InvalidRuleApplication { step: u32, rule: RuleId },
    /// Rule `neq` guard failed (`a == b`).
    NeqGuardViolated { step: u32, rule: RuleId },
    /// Term node inside an equality proof referenced a non-earlier child or invalid arity.
    InvalidEqTerm { term: u32 },
    /// Equality step failed congruence, transitivity, or axiom verification.
    InvalidEqStep { step: u32 },
    /// Arithmetic inequality, disjointness, overflow, or difference chain check failed.
    InvalidArithProof,
    /// `Qty::Zero` ghost value leaked into a runtime sink or callee slot.
    GhostLeakToRuntime { binding: u16 },
    /// `Qty::One` linear resource was dropped without being consumed.
    LinearDropped { binding: u16 },
    /// `Qty::One` linear resource was consumed more than once.
    LinearDuplicated { binding: u16 },
    /// `Qty::One` linear resource had mismatched consumption across branch arms.
    LinearBranchMismatch { binding: u16 },
    /// Unknown or duplicate binding ID or malformed QTT branch structure.
    InvalidQttCert,
    /// QTT counts recorded inside [`MemSafetyProof`] disagreed with verified QTT certificate.
    QttSummaryMismatch,
    /// Resource replay violated ownership, aliasing, frame disjointness, or scope liveness.
    ResourceViolation { op_index: u32 },
    /// Boundary contract had duplicate resource IDs or aliasing exclusive slots.
    InvalidBoundaryContract,
    /// Cross-game call binding referenced an out-of-range slot index.
    InvalidCallSlot { caller_slot: u8, callee_slot: u8 },
    /// Cross-game call attempted to escalate `SharedRead` to `ExclusiveWrite`/`OwnedConsume`.
    AccessModeEscalation { caller_slot: u8, callee_slot: u8 },
    /// Cross-game call passed aliased resources into exclusive callee slots.
    CrossGameAliasViolation { res: ResourceId },
    /// Cross-game call passed a resource whose scope does not outlive the callee's scope.
    ScopeOutlivesViolation { caller_scope: ScopeId, callee_scope: ScopeId },
}

impl From<AllocFailure> for KernelError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

/// Verified token returned by [`ProofKernel::verify_proof_tree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedDerivation {
    pub goal: Fact,
    pub steps_checked: u32,
    pub digest: DefHash,
}

/// Verified token returned by [`ProofKernel::verify_equality`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedEquality {
    pub lhs_hash: DefHash,
    pub rhs_hash: DefHash,
    pub steps_checked: u32,
    pub digest: DefHash,
}

/// Verified token returned by [`ProofKernel::verify_arith`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedArith {
    pub claim: ArithClaim,
    pub digest: DefHash,
}

/// Verified token returned by [`ProofKernel::verify_resource`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedResource {
    pub ops_checked: u32,
    pub digest: DefHash,
}

/// Stateless trusted proof kernel. Equality allocates scratch for the term
/// hashes, proven pairs and trusted axiom index.
pub struct ProofKernel;

impl ProofKernel {
    /// Verifies a QTT multiplicity & ghost-erasure certificate in strict `O(|bindings| + |ops|)`.
    pub fn verify_qtt(cert: &QttTermCert) -> Result<VerifiedQtt, KernelError> {
        #[derive(Clone, Copy)]
        struct Usage {
            used: Qty,
            erased: bool,
        }
        type State = [Usage; MAX_QTT_CERT_BINDINGS];
        enum Branch {
            Before(State),
            FirstArm(State),
        }

        let invalid = KernelError::InvalidQttCert;
        let bindings = cert.bindings.as_slice();
        for (i, decl) in bindings.iter().enumerate() {
            if bindings.iter().take(i).any(|prev| prev.id == decl.id) {
                return Err(invalid);
            }
        }

        let mut state = [Usage { used: Qty::Zero, erased: false }; MAX_QTT_CERT_BINDINGS];
        let mut branches = FixedVec::<Branch, MAX_QTT_CERT_DEPTH>::new();
        for &op in cert.ops.as_slice() {
            match op {
                QttCheckOp::Use { binding, ctx_qty, sink_is_runtime } => {
                    let (decl, usage) = bindings.iter().zip(state.iter_mut())
                        .find(|(decl, _)| decl.id == binding).ok_or(invalid)?;
                    if sink_is_runtime && decl.qty.is_erased() {
                        return Err(KernelError::GhostLeakToRuntime { binding });
                    }
                    if sink_is_runtime != ctx_qty.is_runtime() {
                        return Err(invalid);
                    }
                    let delta = ctx_qty.mul(Qty::One);
                    let next = usage.used.add(delta);
                    if decl.qty == Qty::One && next == Qty::Many {
                        return Err(KernelError::LinearDuplicated { binding });
                    }
                    usage.used = next;
                }
                QttCheckOp::EraseGhost { binding } => {
                    let (_, usage) = bindings.iter().zip(state.iter_mut())
                        .find(|(decl, _)| decl.id == binding && decl.qty.is_erased())
                        .ok_or(invalid)?;
                    usage.erased = true;
                }
                QttCheckOp::BranchBegin => {
                    branches.try_push(Branch::Before(state)).map_err(|_| invalid)?;
                }
                QttCheckOp::BranchAlt => {
                    let top = branches.as_mut_slice().last_mut().ok_or(invalid)?;
                    let Branch::Before(saved) = top else {
                        return Err(invalid);
                    };
                    let first = core::mem::replace(&mut state, *saved);
                    *top = Branch::FirstArm(first);
                }
                QttCheckOp::BranchEnd => {
                    let Some(Branch::FirstArm(first)) = branches.pop() else {
                        return Err(invalid);
                    };
                    for (decl, (a, b)) in bindings.iter().zip(first.iter().zip(state.iter_mut())) {
                        if decl.qty == Qty::One && a.used != b.used {
                            return Err(KernelError::LinearBranchMismatch { binding: decl.id });
                        }
                        b.used = a.used.join(b.used);
                        b.erased = a.erased && b.erased;
                    }
                }
            }
        }

        if !branches.is_empty() {
            return Err(invalid);
        }

        let mut erased_ghosts = 0u32;
        let mut linear_consumed = 0u32;
        let mut ghost_nodes_remaining = 0u32;

        for (decl, usage) in bindings.iter().zip(state.iter()) {
            match decl.qty {
                Qty::Zero => {
                    if usage.used != Qty::Zero {
                        return Err(KernelError::GhostLeakToRuntime { binding: decl.id });
                    }
                    if usage.erased {
                        erased_ghosts = erased_ghosts.checked_add(1).ok_or(invalid)?;
                    } else {
                        ghost_nodes_remaining = ghost_nodes_remaining.checked_add(1).ok_or(invalid)?;
                    }
                }
                Qty::One => {
                    if usage.used == Qty::Zero {
                        return Err(KernelError::LinearDropped { binding: decl.id });
                    }
                    if usage.used != Qty::One {
                        return Err(KernelError::LinearDuplicated { binding: decl.id });
                    }
                    linear_consumed = linear_consumed.checked_add(1).ok_or(invalid)?;
                }
                Qty::Many => {}
            }
        }

        Ok(VerifiedQtt { erased_ghosts, linear_consumed, ghost_nodes_remaining })
    }

    /// Verifies a topologically ordered Horn-clause [`ProofTree`]. Supply sorted
    /// facts and strictly increasing rule IDs for logarithmic lookups. Without
    /// scratch allocation, unordered tables require a scan per corresponding
    /// step (quadratic when tables and proof grow together). The first rule
    /// with a given ID wins, so sorting duplicate IDs must preserve their order.
    pub fn verify_proof_tree(
        rules: &[HornClause],
        base_facts: &[Fact],
        tree: &ProofTree,
    ) -> Result<VerifiedDerivation, KernelError> {
        let steps = tree.steps.as_slice();
        if steps.is_empty() {
            return Err(KernelError::EmptyProof);
        }
        let steps_checked = u32::try_from(steps.len()).map_err(|_| KernelError::InvalidRuleApplication {
            step: u32::MAX,
            rule: RuleId(0),
        })?;
        let expected_digest = compute_proof_tree_digest(tree.goal, steps);
        if tree.digest != expected_digest {
            return Err(KernelError::DigestMismatch);
        }
        let Some(last) = steps.last() else {
            return Err(KernelError::EmptyProof);
        };
        if last.fact != tree.goal {
            return Err(KernelError::GoalMismatch);
        }

        let sorted_facts = base_facts.iter().zip(base_facts.iter().skip(1)).all(|(a, b)| a <= b);
        let sorted_rules = rules.iter().zip(rules.iter().skip(1)).all(|(a, b)| a.id < b.id);
        for (step_u32, step) in (0..steps_checked).zip(steps.iter()) {
            match step.derivation {
                StepDerivation::Base => {
                    let trusted = if sorted_facts {
                        base_facts.binary_search(&step.fact).is_ok()
                    } else {
                        base_facts.contains(&step.fact)
                    };
                    if !trusted || !step.fact.is_canonical() {
                        return Err(KernelError::UntrustedBaseFact(step.fact));
                    }
                }
                StepDerivation::Derived { rule, premise_len, premises } => {
                    let clause = if sorted_rules {
                        rules.binary_search_by_key(&rule, |r| r.id)
                            .map_err(|_| KernelError::UnknownRule(rule))
                            .and_then(|i| rules.get(i).ok_or(KernelError::UnknownRule(rule)))?
                    } else if let Some(clause) = rules.iter().find(|r| r.id == rule) {
                        clause
                    } else {
                        return Err(KernelError::UnknownRule(rule));
                    };
                    let body_n = usize::from(clause.body_len);
                    let neq_n = usize::from(clause.neq_len);
                    if premise_len != clause.body_len
                        || body_n > MAX_BODY_ATOMS
                        || neq_n > MAX_NEQ_CONSTRAINTS
                        || usize::from(clause.head.arity) > MAX_ARITY
                        || usize::from(step.fact.arity) > MAX_ARITY
                    {
                        return Err(KernelError::InvalidRuleApplication { step: step_u32, rule });
                    }
                    let mut env = [None::<u32>; MAX_RULE_VARS];
                    for (atom, &p_idx) in clause.body.iter().zip(premises.iter()).take(body_n) {
                        if p_idx >= step_u32 {
                            return Err(KernelError::NonTopologicalStep {
                                step: step_u32,
                                referenced: p_idx,
                            });
                        }
                        let p_usize = usize::try_from(p_idx).unwrap_or(usize::MAX);
                        let Some(premise_step) = steps.get(p_usize) else {
                            return Err(KernelError::NonTopologicalStep {
                                step: step_u32,
                                referenced: p_idx,
                            });
                        };
                        if usize::from(atom.arity) > MAX_ARITY
                            || !unify_atom(atom, &premise_step.fact, &mut env)
                        {
                            return Err(KernelError::InvalidRuleApplication {
                                step: step_u32,
                                rule,
                            });
                        }
                    }
                    for &(va, vb) in clause.neq.iter().take(neq_n) {
                        let a_val = env.get(usize::from(va)).and_then(|v| *v);
                        let b_val = env.get(usize::from(vb)).and_then(|v| *v);
                        if !matches!((a_val, b_val), (Some(x), Some(y)) if x != y) {
                            return Err(KernelError::NeqGuardViolated {
                                step: step_u32,
                                rule,
                            });
                        }
                    }
                    let Some(inst) = instantiate_atom(&clause.head, &env) else {
                        return Err(KernelError::InvalidRuleApplication { step: step_u32, rule });
                    };
                    if inst != step.fact {
                        return Err(KernelError::InvalidRuleApplication { step: step_u32, rule });
                    }
                }
            }
        }

        Ok(VerifiedDerivation { goal: tree.goal, steps_checked, digest: tree.digest })
    }

    /// Verifies a definitional / congruence [`EqualityProof`] in expected
    /// `O(|terms| + |steps| + |axioms|)` time.
    pub fn verify_equality(
        axioms: &[DeclaredEqAxiom],
        proof: &EqualityProof,
    ) -> Result<VerifiedEquality, KernelError> using alloc: Alloc<'_> {
        let terms = proof.terms.as_slice();
        let steps = proof.steps.as_slice();
        if terms.is_empty() || steps.is_empty() {
            return Err(KernelError::EmptyProof);
        }
        let steps_checked = u32::try_from(steps.len())
            .map_err(|_| KernelError::InvalidEqStep { step: u32::MAX })?;
        let expected_digest = compute_eq_proof_digest(proof.lhs_term, proof.rhs_term, terms, steps);
        if proof.digest != expected_digest {
            return Err(KernelError::DigestMismatch);
        }

        let term_count = terms.len();
        let lhs_idx = usize::try_from(proof.lhs_term).unwrap_or(usize::MAX);
        let rhs_idx = usize::try_from(proof.rhs_term).unwrap_or(usize::MAX);
        if lhs_idx >= term_count || rhs_idx >= term_count {
            return Err(KernelError::GoalMismatch);
        }

        // Single linear pass to validate term DAG acyclicity and compute canonical hashes.
        let term_hashes = CompactVec::<DefHash>::try_with_capacity(term_count)?;
        let mut guard_hashes = blaze_own::LinearGuard::new(term_hashes, |v| v.drop_with(alloc));
        for (i, node) in terms.iter().enumerate() {
            let i_u32 = u32::try_from(i).map_err(|_| KernelError::InvalidEqTerm { term: u32::MAX })?;
            let arity = usize::from(node.arity);
            let mut ch = [DefHash::ZERO; MAX_ENODE_ARITY];
            // Only preceding nodes have hashes, so a successful lookup also proves acyclicity.
            let invalid = KernelError::InvalidEqTerm { term: i_u32 };
            let children = ch.get_mut(..arity).ok_or(invalid)?;
            for (dst, &child) in children.iter_mut().zip(node.args.iter()) {
                let index = usize::try_from(child).map_err(|_| invalid)?;
                *dst = *guard_hashes.as_slice().get(index).ok_or(invalid)?;
            }
            let h = hash_eq_term(node.op, children);
            if guard_hashes.try_push(h).is_err() {
                return Err(KernelError::AllocFailed);
            }
        }

        // Index complete directed pairs once. A rule can have multiple instances.
        let keys = blaze_hash::cap::Set::<(RuleId, DefHash, DefHash)>::new();
        let mut trusted = blaze_own::LinearGuard::new(keys, |v| v.drop_with(alloc));
        for ax in axioms {
            let _ = trusted.try_insert((ax.rule_id, ax.lhs_hash, ax.rhs_hash))
                .map_err(|_| KernelError::AllocFailed)?;
        }

        // Single linear pass over steps recording each step's proven `(lhs, rhs)` pair.
        let proven = CompactVec::<(u32, u32)>::try_with_capacity(steps.len())?;
        let mut guard_proven = blaze_own::LinearGuard::new(proven, |v| v.drop_with(alloc));
        let term_hash = |term: u32| {
            let invalid = KernelError::InvalidEqTerm { term };
            let index = usize::try_from(term).map_err(|_| invalid)?;
            guard_hashes.as_slice().get(index).copied().ok_or(invalid)
        };

        for (idx_u32, &step) in (0..steps_checked).zip(steps.iter()) {
            let invalid = KernelError::InvalidEqStep { step: idx_u32 };
            let prior = |referenced: u32| {
                let error = KernelError::NonTopologicalStep { step: idx_u32, referenced };
                let index = usize::try_from(referenced).map_err(|_| error)?;
                guard_proven.as_slice().get(index).copied().ok_or(error)
            };
            let pair = match step {
                EqStep::Refl { term } => {
                    if usize::try_from(term).unwrap_or(usize::MAX) >= term_count {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    (term, term)
                }
                EqStep::Sym { step: prev } => {
                    let (a, b) = prior(prev)?;
                    (b, a)
                }
                EqStep::Trans { left, right } => {
                    let (a, b1) = prior(left)?;
                    let (b2, c) = prior(right)?;
                    if term_hash(b1)? != term_hash(b2)? {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    (a, c)
                }
                EqStep::Cong { lhs, rhs, arity, arg_steps } => {
                    let lt = terms.get(usize::try_from(lhs).map_err(|_| invalid)?).ok_or(invalid)?;
                    let rt = terms.get(usize::try_from(rhs).map_err(|_| invalid)?).ok_or(invalid)?;
                    if lt.op != rt.op || lt.arity != arity || rt.arity != arity {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    let args = lt.args.iter().zip(rt.args.iter());
                    for (&s, (&l, &r)) in arg_steps.iter().zip(args).take(usize::from(arity)) {
                        let (pl, pr) = prior(s)?;
                        if term_hash(pl)? != term_hash(l)? || term_hash(pr)? != term_hash(r)? {
                            return Err(KernelError::InvalidEqStep { step: idx_u32 });
                        }
                    }
                    (lhs, rhs)
                }
                EqStep::Axiom { rule_id, lhs, rhs } => {
                    let lh = term_hash(lhs).map_err(|_| invalid)?;
                    let rh = term_hash(rhs).map_err(|_| invalid)?;
                    if !trusted.contains(&(rule_id, lh, rh))
                        && !trusted.contains(&(rule_id, rh, lh))
                    {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    (lhs, rhs)
                }
            };
            if guard_proven.try_push(pair).is_err() {
                return Err(KernelError::AllocFailed);
            }
        }

        let &(final_l, final_r) = guard_proven.as_slice().last().ok_or(KernelError::EmptyProof)?;
        let lhs_hash = term_hash(proof.lhs_term)?;
        let rhs_hash = term_hash(proof.rhs_term)?;
        let got_l = term_hash(final_l)?;
        let got_r = term_hash(final_r)?;
        if got_l != lhs_hash || got_r != rhs_hash {
            return Err(KernelError::GoalMismatch);
        }

        Ok(VerifiedEquality { lhs_hash, rhs_hash, steps_checked, digest: proof.digest })
    }

    /// Verifies an [`ArithProof`] certificate with no external difference-edge assumptions.
    pub fn verify_arith(proof: &ArithProof) -> Result<VerifiedArith, KernelError> {
        Self::verify_arith_with_edges(proof, &[])
    }

    /// Verifies an [`ArithProof`] using checked `i128` arithmetic. Each difference
    /// edge scans `trusted_edges`, costing O(chain length × trusted edge count)
    /// with at most [`MAX_DIFF_CHAIN`] scans.
    pub fn verify_arith_with_edges(
        proof: &ArithProof,
        trusted_edges: &[DiffEdgeWitness],
    ) -> Result<VerifiedArith, KernelError> {
        let expected = compute_arith_proof_digest(proof.claim, proof.diff_chain.as_slice());
        if proof.digest != expected {
            return Err(KernelError::DigestMismatch);
        }
        match proof.claim {
            ArithClaim::InBounds { idx_lo, idx_hi, len_lo, len_hi } => {
                if idx_lo < 0 || idx_lo > idx_hi || len_lo > len_hi || idx_hi >= len_lo {
                    return Err(KernelError::InvalidArithProof);
                }
            }
            ArithClaim::DisjointByteRanges { a_lo, a_hi, b_lo, b_hi } => {
                if a_lo > a_hi || b_lo > b_hi {
                    return Err(KernelError::InvalidArithProof);
                }
                if spans_overlap(a_lo, a_hi, b_lo, b_hi) {
                    return Err(KernelError::InvalidArithProof);
                }
            }
            ArithClaim::SlicePartition { base, len, mid } => {
                if len < 0 || mid < 0 || mid > len {
                    return Err(KernelError::InvalidArithProof);
                }
                let Some(mid_end) = base.checked_add(mid) else {
                    return Err(KernelError::InvalidArithProof);
                };
                let Some(full_end) = base.checked_add(len) else {
                    return Err(KernelError::InvalidArithProof);
                };
                if mid_end < base || mid_end > full_end {
                    return Err(KernelError::InvalidArithProof);
                }
            }
            ArithClaim::DifferenceBound { start_var, end_var, required_max } => {
                let chain = proof.diff_chain.as_slice();
                if chain.is_empty() {
                    if start_var != end_var || 0 > required_max {
                        return Err(KernelError::InvalidArithProof);
                    }
                } else {
                    let mut cur = start_var;
                    let mut total: i128 = 0;
                    for edge in chain {
                        if edge.from_var != cur || !trusted_edges.contains(edge) {
                            return Err(KernelError::InvalidArithProof);
                        }
                        total = total
                            .checked_add(edge.weight)
                            .ok_or(KernelError::InvalidArithProof)?;
                        cur = edge.to_var;
                    }
                    if cur != end_var || total > required_max {
                        return Err(KernelError::InvalidArithProof);
                    }
                }
            }
        }
        Ok(VerifiedArith { claim: proof.claim, digest: proof.digest })
    }

    /// Replays and verifies a non-monotonic [`ResourceProof`] trace in strict `O(|ops|)`.
    pub fn verify_resource(
        proof: &ResourceProof,
        boundary: &BoundaryContract,
    ) -> Result<VerifiedResource, KernelError> {
        let ops = proof.ops.as_slice();
        if conflicting_slot(boundary).is_some() {
            return Err(KernelError::InvalidBoundaryContract);
        }
        let expected = compute_resource_proof_digest(ops);
        if proof.digest != expected {
            return Err(KernelError::DigestMismatch);
        }

        #[derive(Clone, Copy)]
        struct ResEntry {
            id: ResourceId,
            mode: AccessMode,
            qty: Qty,
            scope: ScopeId,
            group: DisjointClass,
            byte_lo: i128,
            byte_hi: i128,
            live: bool,
            consumed: bool,
            active_shared: u32,
            active_mut: bool,
        }

        #[derive(Clone, Copy)]
        struct LoanEntry {
            loan: LoanId,
            src_idx: usize,
            scope: ScopeId,
            is_mut: bool,
            active: bool,
        }

        let empty_res = ResEntry {
            id: ResourceId(0),
            mode: AccessMode::SharedRead,
            qty: Qty::Many,
            scope: ScopeId(0),
            group: DisjointClass(0),
            byte_lo: 0,
            byte_hi: 0,
            live: false,
            consumed: false,
            active_shared: 0,
            active_mut: false,
        };
        let empty_loan = LoanEntry {
            loan: LoanId(0),
            src_idx: 0,
            scope: ScopeId(0),
            is_mut: false,
            active: false,
        };

        fn find_live_res(slice: &[ResEntry], target: ResourceId) -> Option<usize> {
            slice.iter().position(|r| r.live && r.id == target)
        }

        fn append<T>(
            entries: &mut [T],
            len: &mut usize,
            value: T,
            violation: KernelError,
        ) -> Result<(), KernelError> {
            let slot = entries.get_mut(*len).ok_or(violation)?;
            *len = len.checked_add(1).ok_or(violation)?;
            *slot = value;
            Ok(())
        }

        let mut resources = [empty_res; MAX_TRACKED_RESOURCES];
        let mut res_len = 0usize;
        let mut loans = [empty_loan; MAX_TRACKED_LOANS];
        let mut loan_len = 0usize;
        let mut closed_scopes = [ScopeId(0); MAX_TRACKED_RESOURCES];
        let mut closed_len = 0usize;

        let end_idx = u32::try_from(ops.len())
            .map_err(|_| KernelError::ResourceViolation { op_index: u32::MAX })?;
        for (op_index, &op) in (0..end_idx).zip(ops.iter()) {
            let violation = KernelError::ResourceViolation { op_index };
            let entries = resources.get_mut(..res_len).ok_or(violation)?;
            let issued = loans.get_mut(..loan_len).ok_or(violation)?;
            let closed = closed_scopes.get(..closed_len).ok_or(violation)?;
            match op {
                ResourceOp::Alloc { res, mode, qty, scope, disjoint_group, byte_lo, byte_hi } => {
                    if byte_lo > byte_hi || closed.contains(&scope) {
                        return Err(violation);
                    }
                    // Overlapping shared reads must belong to the same alias class.
                    for r in entries.iter().filter(|r| r.live) {
                        if r.id == res
                            || (spans_overlap(byte_lo, byte_hi, r.byte_lo, r.byte_hi)
                                && (mode.is_exclusive() || r.mode.is_exclusive()
                                    || r.group != disjoint_group))
                        {
                            return Err(violation);
                        }
                    }
                    let entry = ResEntry {
                        id: res,
                        mode,
                        qty,
                        scope,
                        group: disjoint_group,
                        byte_lo,
                        byte_hi,
                        live: true,
                        ..empty_res
                    };
                    append(&mut resources, &mut res_len, entry, violation)?;
                }
                ResourceOp::BorrowShared { src, loan, scope }
                | ResourceOp::BorrowMut { src, loan, scope } => {
                    if closed.contains(&scope) || issued.iter().any(|l| l.active && l.loan == loan) {
                        return Err(violation);
                    }
                    let src_idx = find_live_res(entries, src).ok_or(violation)?;
                    let source = entries.get_mut(src_idx).ok_or(violation)?;
                    if source.consumed || source.active_mut || source.qty.is_erased() {
                        return Err(violation);
                    }
                    let is_mut = matches!(op, ResourceOp::BorrowMut { .. });
                    if is_mut {
                        if !source.mode.is_exclusive() || source.active_shared > 0 {
                            return Err(violation);
                        }
                        source.active_mut = true;
                    } else {
                        source.active_shared = source.active_shared.checked_add(1).ok_or(violation)?;
                    }
                    let entry = LoanEntry { loan, src_idx, scope, is_mut, active: true };
                    append(&mut loans, &mut loan_len, entry, violation)?;
                }
                ResourceOp::ReleaseLoan { loan } => {
                    let entry = issued.iter_mut().find(|l| l.active && l.loan == loan)
                        .ok_or(violation)?;
                    let source = entries.get_mut(entry.src_idx).ok_or(violation)?;
                    if entry.is_mut {
                        source.active_mut = false;
                    } else {
                        source.active_shared = source.active_shared.checked_sub(1).ok_or(violation)?;
                    }
                    entry.active = false;
                }
                ResourceOp::SplitFrame {
                    whole,
                    left,
                    right,
                    left_group,
                    right_group,
                    split_at,
                } => {
                    if left == right || left_group == right_group
                        || find_live_res(entries, left).is_some()
                        || find_live_res(entries, right).is_some()
                    {
                        return Err(violation);
                    }
                    let w_idx = find_live_res(entries, whole).ok_or(violation)?;
                    let source = entries.get_mut(w_idx).ok_or(violation)?;
                    let w = *source;
                    if w.consumed
                        || !w.mode.is_exclusive()
                        || w.active_mut
                        || w.active_shared > 0
                        || split_at < w.byte_lo
                        || split_at > w.byte_hi
                    {
                        return Err(violation);
                    }
                    // Consume `whole` linearly and materialize disjoint `left * right`.
                    source.live = false;
                    source.consumed = true;
                    let lhs = ResEntry { id: left, group: left_group, byte_hi: split_at, ..w };
                    let rhs = ResEntry { id: right, group: right_group, byte_lo: split_at, ..w };
                    append(&mut resources, &mut res_len, lhs, violation)?;
                    append(&mut resources, &mut res_len, rhs, violation)?;
                }
                ResourceOp::JoinFrame { left, right, whole, whole_group } => {
                    if left == right {
                        return Err(violation);
                    }
                    let l_idx = find_live_res(entries, left).ok_or(violation)?;
                    let r_idx = find_live_res(entries, right).ok_or(violation)?;
                    let l = *entries.get(l_idx).ok_or(violation)?;
                    let r = *entries.get(r_idx).ok_or(violation)?;
                    if l.consumed
                        || r.consumed
                        || l.active_mut
                        || r.active_mut
                        || l.active_shared > 0
                        || r.active_shared > 0
                        || l.mode != r.mode
                        || l.qty != r.qty
                        || l.byte_hi != r.byte_lo
                        || l.scope != r.scope
                        || l.group == r.group
                        || find_live_res(entries, whole).is_some()
                    {
                        return Err(violation);
                    }
                    for other in entries.iter() {
                        if other.live && other.id != left && other.id != right
                            && other.group != whole_group
                            && spans_overlap(l.byte_lo, r.byte_hi, other.byte_lo, other.byte_hi)
                        {
                            return Err(violation);
                        }
                    }
                    for idx in [l_idx, r_idx] {
                        let source = entries.get_mut(idx).ok_or(violation)?;
                        source.live = false;
                        source.consumed = true;
                    }
                    let joined = ResEntry { id: whole, group: whole_group, byte_hi: r.byte_hi, ..l };
                    append(&mut resources, &mut res_len, joined, violation)?;
                }
                ResourceOp::Consume { res } => {
                    let r_idx = find_live_res(entries, res).ok_or(violation)?;
                    let source = entries.get_mut(r_idx).ok_or(violation)?;
                    if source.consumed || source.active_mut || source.active_shared > 0 {
                        return Err(violation);
                    }
                    source.live = false;
                    source.consumed = true;
                }
                ResourceOp::EndScope { scope } => {
                    // Any active loan bound to or borrowing from `scope` MUST already be
                    // released before the region ends (prevents dangling arena escapes).
                    for loan in issued.iter().filter(|l| l.active) {
                        let source = entries.get(loan.src_idx).ok_or(violation)?;
                        if loan.scope == scope || source.scope == scope {
                            return Err(violation);
                        }
                    }
                    for r in entries.iter_mut().filter(|r| r.live && r.scope == scope) {
                        if r.qty == Qty::One && !r.consumed {
                            return Err(violation);
                        }
                        r.live = false;
                    }
                    if !closed.contains(&scope) {
                        append(&mut closed_scopes, &mut closed_len, scope, violation)?;
                    }
                }
            }
        }

        let violation = KernelError::ResourceViolation { op_index: end_idx };
        // Verify no active loans leaked past end of trace.
        if loans.get(..loan_len).ok_or(violation)?.iter().any(|loan| loan.active) {
            return Err(violation);
        }

        // Bijective boundary verification: every declared boundary slot MUST match a surviving
        // live resource with identical `(res, mode, qty, scope, disjoint_group)`.
        let entries = resources.get(..res_len).ok_or(violation)?;
        for slot in boundary.slots.as_slice() {
            let r_idx = find_live_res(entries, slot.res).ok_or(violation)?;
            let r = entries.get(r_idx).ok_or(violation)?;
            if r.mode != slot.mode
                || r.qty != slot.qty
                || r.scope != slot.scope
                || r.group != slot.disjoint_group
            {
                return Err(violation);
            }
        }

        // Every surviving live `Qty::One` resource MUST be accounted for in the boundary.
        for r in entries {
            if r.live && r.qty == Qty::One && !r.consumed {
                let exported = boundary.slots.as_slice().iter().any(|s| s.res == r.id);
                if !exported {
                    return Err(violation);
                }
            }
        }

        Ok(VerifiedResource { ops_checked: end_idx, digest: proof.digest })
    }

    /// Certifies a [`MemSafetyProof`] relative to the supplied rules and facts.
    /// The caller must establish that these assumptions, the goal, and the
    /// traces describe the function identified by `fn_hash`. Verification checks:
    /// 1. Zero runtime overhead (`runtime_tag_bytes == 0`) & valid BLAKE3 digest.
    /// 2. Sound [`BoundaryContract`] (unique resource IDs, disjoint exclusive classes).
    /// 3. Valid QTT multiplicity & ghost erasure certificate (`ghost_nodes_remaining == 0`).
    /// 4. Valid Horn-clause [`ProofTree`] matching `derivation_goal` & `derivation_digest`.
    /// 5. Valid non-monotonic linear [`ResourceProof`] matching `resource_digest`.
    /// 6. Optional [`ArithProof`] (e.g., byte-range disjointness / slice partition).
    pub fn certify_mem_safety(
        proof: MemSafetyProof,
        qtt_cert: &QttTermCert,
        rules: &[HornClause],
        base_facts: &[Fact],
        derivation: &ProofTree,
        resource_proof: &ResourceProof,
        arith_proof: Option<&ArithProof>,
    ) -> Result<VerifiedMemSafety, KernelError> {
        if proof.runtime_tag_bytes != 0 {
            return Err(KernelError::NonZeroRuntimeOverhead {
                tag_bytes: proof.runtime_tag_bytes,
            });
        }
        let expected_digest = compute_mem_safety_digest(&proof);
        if proof.proof_digest != expected_digest {
            return Err(KernelError::DigestMismatch);
        }

        let qtt = Self::verify_qtt(qtt_cert)?;
        if qtt.ghost_nodes_remaining != 0
            || qtt.erased_ghosts != proof.qtt_erased_ghosts
            || qtt.linear_consumed != proof.qtt_linear_consumed
        {
            return Err(KernelError::QttSummaryMismatch);
        }

        let deriv = Self::verify_proof_tree(rules, base_facts, derivation)?;
        if deriv.goal != proof.derivation_goal || deriv.digest != proof.derivation_digest {
            return Err(KernelError::GoalMismatch);
        }

        let res = Self::verify_resource(resource_proof, &proof.abi_boundary)?;
        if res.digest != proof.resource_digest {
            return Err(KernelError::DigestMismatch);
        }

        match (proof.arith_digest, arith_proof) {
            (Some(expected_ad), Some(arith)) => {
                let verified_arith = Self::verify_arith(arith)?;
                if verified_arith.digest != expected_ad {
                    return Err(KernelError::DigestMismatch);
                }
            }
            (None, None) => {}
            (Some(_), None) | (None, Some(_)) => {
                return Err(KernelError::DigestMismatch);
            }
        }

        Ok(VerifiedMemSafety { proof })
    }

    /// Verifies cross-game composition across the canonical [`VerifiedMemSafety`] waist in
    /// one pass with **0 wrapper allocations and 0 runtime tag bytes**. Supply
    /// outlives pairs in lexicographic order for logarithmic lookup per cross-scope
    /// binding. Unsorted pairs require a linear scan per lookup, up to
    /// O(bindings × outlives pairs) work.
    ///
    /// Proves that a caller (e.g. `BorrowGame`) can safely invoke any sequence of callees (e.g.
    /// `RegionGame` helper + `SepLogicGame` kernel) while preserving:
    /// - liveness (`caller_scope == callee_scope` or `(caller_scope, callee_scope)` in
    ///   `verified_outlives`),
    /// - exact callee-slot coverage (every callee slot bound once, zero missing/duplicate slots),
    /// - strict access mode lattice (`SharedRead` <= `ExclusiveWrite` <= `OwnedConsume`),
    /// - alias freedom across callee exclusive arguments,
    /// - exact-once consumption across sequential calls,
    /// - strict `Qty::Zero` ghost non-leakage.
    pub fn verify_composition(
        caller: &VerifiedMemSafety,
        calls: &[CalleeInvocation<'_>],
        verified_outlives: &[(ScopeId, ScopeId)],
    ) -> Result<CompositionProof, KernelError> {
        let caller_slots = caller.proof.abi_boundary.slots.as_slice();
        if caller.proof.runtime_tag_bytes != 0 {
            return Err(KernelError::NonZeroRuntimeOverhead {
                tag_bytes: caller.proof.runtime_tag_bytes,
            });
        }

        // Tracks which caller slots have been consumed by an `OwnedConsume` callee.
        let mut caller_consumed = [false; MAX_BOUNDARY_SLOTS];
        let mut total_bindings = 0u32;

        let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
        h.update(DOMAIN_COMPOSITION);
        h.update(caller.proof.proof_digest.as_bytes());
        let callee_count = u32::try_from(calls.len())
            .map_err(|_| KernelError::InvalidBoundaryContract)?;
        let sorted_outlives = verified_outlives.iter()
            .zip(verified_outlives.iter().skip(1))
            .all(|(a, b)| a <= b);
        h.update(&callee_count.to_le_bytes());

        for call in calls {
            if call.callee.proof.runtime_tag_bytes != 0 {
                return Err(KernelError::NonZeroRuntimeOverhead {
                    tag_bytes: call.callee.proof.runtime_tag_bytes,
                });
            }
            h.update(call.callee.proof.proof_digest.as_bytes());

            let callee_slots = call.callee.proof.abi_boundary.slots.as_slice();
            let mut used_in_call = [None::<AccessMode>; MAX_BOUNDARY_SLOTS];
            // A group is present exactly when its callee slot has been bound.
            let mut caller_groups = [None; MAX_BOUNDARY_SLOTS];
            let groups = caller_groups.get_mut(..callee_slots.len())
                .ok_or(KernelError::InvalidBoundaryContract)?;

            for &binding in call.bindings {
                let c_idx = usize::from(binding.caller_slot);
                let k_idx = usize::from(binding.callee_slot);
                let invalid_slot = KernelError::InvalidCallSlot {
                    caller_slot: binding.caller_slot,
                    callee_slot: binding.callee_slot,
                };
                let c_slot = caller_slots.get(c_idx).ok_or(invalid_slot)?;
                let k_slot = callee_slots.get(k_idx).ok_or(invalid_slot)?;
                if groups.get(k_idx).ok_or(invalid_slot)?.is_some() {
                    return Err(invalid_slot);
                }

                // 1. Verified scope / liveness outlives check.
                let pair = (c_slot.scope, k_slot.scope);
                let outlives = c_slot.scope == k_slot.scope || if sorted_outlives {
                    verified_outlives.binary_search(&pair).is_ok()
                } else {
                    verified_outlives.contains(&pair)
                };
                if !outlives {
                    return Err(KernelError::ScopeOutlivesViolation {
                        caller_scope: c_slot.scope,
                        callee_scope: k_slot.scope,
                    });
                }

                // 2. QTT ghost non-leakage check.
                if c_slot.qty.is_erased() && k_slot.qty.is_runtime() {
                    return Err(KernelError::GhostLeakToRuntime {
                        binding: u16::from(binding.caller_slot),
                    });
                }

                // 3. Strict access mode lattice (`SharedRead` <= `ExclusiveWrite` <= `OwnedConsume`).
                let mode_ok = match (c_slot.mode, k_slot.mode) {
                    (AccessMode::SharedRead, AccessMode::SharedRead)
                    | (AccessMode::ExclusiveWrite, AccessMode::SharedRead | AccessMode::ExclusiveWrite)
                    | (
                        AccessMode::OwnedConsume,
                        AccessMode::SharedRead | AccessMode::ExclusiveWrite | AccessMode::OwnedConsume,
                    ) => true,
                    (AccessMode::SharedRead, AccessMode::ExclusiveWrite | AccessMode::OwnedConsume)
                    | (AccessMode::ExclusiveWrite, AccessMode::OwnedConsume) => false,
                };
                if !mode_ok {
                    return Err(KernelError::AccessModeEscalation {
                        caller_slot: binding.caller_slot,
                        callee_slot: binding.callee_slot,
                    });
                }

                // 4. Simultaneous aliasing check inside this call's argument list.
                // Shared aliases cannot establish distinct disjoint classes either.
                for (other, group) in callee_slots.iter().zip(groups.iter()) {
                    if *group == Some(c_slot.disjoint_group)
                        && other.disjoint_group != k_slot.disjoint_group
                    {
                        return Err(KernelError::CrossGameAliasViolation { res: c_slot.res });
                    }
                }
                *groups.get_mut(k_idx).ok_or(invalid_slot)? = Some(c_slot.disjoint_group);
                let usage = used_in_call.get_mut(c_idx).ok_or(invalid_slot)?;
                if let Some(previous) = *usage {
                    if previous.is_exclusive() || k_slot.mode.is_exclusive() {
                        return Err(KernelError::CrossGameAliasViolation { res: c_slot.res });
                    }
                }
                *usage = Some(k_slot.mode);

                // 5. Linear consumption across sequential calls.
                let consumed = caller_consumed.get_mut(c_idx).ok_or(invalid_slot)?;
                if *consumed {
                    return Err(KernelError::LinearDuplicated {
                        binding: u16::from(binding.caller_slot),
                    });
                }
                if k_slot.mode == AccessMode::OwnedConsume {
                    // A move cannot discard or duplicate a linear obligation.
                    if c_slot.qty == Qty::One && k_slot.qty != Qty::One {
                        return Err(invalid_slot);
                    }
                    *consumed = true;
                }

                h.update(&[binding.caller_slot, binding.callee_slot]);
                total_bindings = total_bindings.checked_add(1)
                    .ok_or(KernelError::InvalidBoundaryContract)?;
            }

            // Every callee boundary slot MUST be supplied by the caller.
            if let Some(k) = groups.iter().position(Option::is_none) {
                return Err(KernelError::InvalidCallSlot {
                    caller_slot: u8::MAX,
                    callee_slot: u8::try_from(k).map_err(|_| KernelError::InvalidBoundaryContract)?,
                });
            }
        }

        Ok(CompositionProof {
            caller_hash: caller.proof.fn_hash,
            callee_count,
            checked_bindings: total_bindings,
            wrapper_allocations: 0,
            runtime_tag_bytes: 0,
            digest: DefHash(h.finalize()),
        })
    }
}

// ---------------------------------------------------------------------------
// Boundary and Horn-clause helpers
// ---------------------------------------------------------------------------

/// Checks boundary contract well-formedness: unique `ResourceId`s and pairwise distinct
/// `DisjointClass` across all exclusive/owned slots.
pub(crate) fn conflicting_slot(boundary: &BoundaryContract) -> Option<ResourceId> {
    let mut slots = boundary.slots.as_slice();
    while let Some((slot, remaining)) = slots.split_first() {
        for other in remaining {
            if slot.res == other.res
                || ((slot.mode.is_exclusive() || other.mode.is_exclusive())
                    && slot.disjoint_group == other.disjoint_group)
            {
                return Some(other.res);
            }
        }
        slots = remaining;
    }
    None
}

/// Deterministically unifies `atom` against ground `fact`, binding rule variables in `env`.
pub(crate) fn unify_atom(
    atom: &Atom,
    fact: &Fact,
    env: &mut [Option<u32>; MAX_RULE_VARS],
) -> bool {
    if atom.rel != fact.rel || atom.arity != fact.arity || !fact.is_canonical() {
        return false;
    }
    for (&pattern, &arg) in atom.args.iter().zip(fact.args_slice()) {
        match pattern {
            ArgPattern::Const(c) => {
                if arg != c {
                    return false;
                }
            }
            ArgPattern::Var(v) => {
                let v_idx = usize::from(v);
                let Some(slot) = env.get_mut(v_idx) else {
                    return false;
                };
                match *slot {
                    Some(bound) => {
                        if bound != arg {
                            return false;
                        }
                    }
                    None => {
                        *slot = Some(arg);
                    }
                }
            }
        }
    }
    true
}

/// Instantiates `atom` under substitution `env` into a canonical ground [`Fact`].
pub(crate) fn instantiate_atom(
    atom: &Atom,
    env: &[Option<u32>; MAX_RULE_VARS],
) -> Option<Fact> {
    let mut args = [0u32; MAX_ARITY];
    let patterns = atom.args.get(..usize::from(atom.arity))?;
    for (arg, &pattern) in args.iter_mut().zip(patterns) {
        *arg = match pattern {
            ArgPattern::Const(c) => c,
            ArgPattern::Var(v) => (*env.get(usize::from(v))?)?,
        };
    }
    Some(Fact { rel: atom.rel, arity: atom.arity, args })
}
