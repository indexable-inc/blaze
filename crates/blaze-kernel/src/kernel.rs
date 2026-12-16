//! Universal Tiny Linear-Time Trusted Proof Kernel (`ProofKernel`).
//!
//! This module is the **immutable narrow waist** of `blaze-kernel`:
//! - **Zero proof search, zero backtracking:** one pass over flat, topologically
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

use crate::arith::spans_overlap;
use crate::graph::{DefHash, qty_tag};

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
        n <= MAX_ARITY && self.args[n..].iter().all(|&arg| arg == 0)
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
        let n = usize::from(self.arity).min(MAX_ARITY);
        &self.args[..n]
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
        if idx < MAX_NEQ_CONSTRAINTS {
            self.neq[idx] = (var_a, var_b);
            self.neq_len += 1;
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
/// `O(|steps|)` verification with zero search.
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
                let n = usize::from(premise_len).min(MAX_BODY_ATOMS);
                for &p in &premises[..n] {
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
    let n = usize::from(fact.arity).min(MAX_ARITY);
    for &arg in &fact.args[..n] {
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

/// Self-contained, linear-time checkable congruence & rewrite equality certificate.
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
        let n = usize::from(t.arity).min(MAX_ENODE_ARITY);
        for &arg in &t.args[..n] {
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
                let n = usize::from(arity).min(MAX_ENODE_ARITY);
                for &s in &arg_steps[..n] {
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

    /// Solves `query` and emits a self-contained [`KernelProof`] for linear-time kernel checking.
    fn produce(
        &mut self,
        query: &Self::Query,
    ) -> Result<KernelProof, Self::Error> using alloc: Alloc<'_>;
}

// ---------------------------------------------------------------------------
// 6. Kernel Error Types & Linear-Time Verification Routines
// ---------------------------------------------------------------------------

/// Typed error returned whenever a certificate fails linear-time verification.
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
        let count = cert.bindings.len();
        let mut decl_ids = [0u16; MAX_QTT_CERT_BINDINGS];
        let mut decl_qtys = [Qty::Zero; MAX_QTT_CERT_BINDINGS];
        let mut used = [Qty::Zero; MAX_QTT_CERT_BINDINGS];
        let mut ghost_erased = [false; MAX_QTT_CERT_BINDINGS];

        let mut i = 0usize;
        while i < count {
            let b = cert.bindings.as_slice()[i];
            let mut j = 0usize;
            while j < i {
                if decl_ids[j] == b.id {
                    return Err(KernelError::InvalidQttCert);
                }
                j += 1;
            }
            decl_ids[i] = b.id;
            decl_qtys[i] = b.qty;
            i += 1;
        }

        let mut saved_pre = [[Qty::Zero; MAX_QTT_CERT_BINDINGS]; MAX_QTT_CERT_DEPTH];
        let mut saved_arm1 = [[Qty::Zero; MAX_QTT_CERT_BINDINGS]; MAX_QTT_CERT_DEPTH];
        let mut saved_erased_pre = [[false; MAX_QTT_CERT_BINDINGS]; MAX_QTT_CERT_DEPTH];
        let mut saved_erased_arm1 = [[false; MAX_QTT_CERT_BINDINGS]; MAX_QTT_CERT_DEPTH];
        let mut in_alt = [false; MAX_QTT_CERT_DEPTH];
        let mut depth = 0usize;

        for &op in cert.ops.as_slice() {
            match op {
                QttCheckOp::Use { binding, ctx_qty, sink_is_runtime } => {
                    let Some(slot) = find_binding(&decl_ids[..count], binding) else {
                        return Err(KernelError::InvalidQttCert);
                    };
                    if sink_is_runtime && decl_qtys[slot].is_erased() {
                        return Err(KernelError::GhostLeakToRuntime { binding });
                    }
                    if sink_is_runtime != ctx_qty.is_runtime() {
                        return Err(KernelError::InvalidQttCert);
                    }
                    let delta = ctx_qty.mul(Qty::One);
                    let next = used[slot].add(delta);
                    if decl_qtys[slot] == Qty::One && next == Qty::Many {
                        return Err(KernelError::LinearDuplicated { binding });
                    }
                    used[slot] = next;
                }
                QttCheckOp::EraseGhost { binding } => {
                    let Some(slot) = find_binding(&decl_ids[..count], binding) else {
                        return Err(KernelError::InvalidQttCert);
                    };
                    if !decl_qtys[slot].is_erased() {
                        return Err(KernelError::InvalidQttCert);
                    }
                    ghost_erased[slot] = true;
                }
                QttCheckOp::BranchBegin => {
                    if depth >= MAX_QTT_CERT_DEPTH {
                        return Err(KernelError::InvalidQttCert);
                    }
                    saved_pre[depth] = used;
                    saved_erased_pre[depth] = ghost_erased;
                    in_alt[depth] = false;
                    depth += 1;
                }
                QttCheckOp::BranchAlt => {
                    if depth == 0 || in_alt[depth - 1] {
                        return Err(KernelError::InvalidQttCert);
                    }
                    saved_arm1[depth - 1] = used;
                    saved_erased_arm1[depth - 1] = ghost_erased;
                    used = saved_pre[depth - 1];
                    ghost_erased = saved_erased_pre[depth - 1];
                    in_alt[depth - 1] = true;
                }
                QttCheckOp::BranchEnd => {
                    if depth == 0 || !in_alt[depth - 1] {
                        return Err(KernelError::InvalidQttCert);
                    }
                    let d = depth - 1;
                    let arm1 = saved_arm1[d];
                    let arm1_erased = saved_erased_arm1[d];
                    let mut k = 0usize;
                    while k < count {
                        if decl_qtys[k] == Qty::One && arm1[k] != used[k] {
                            return Err(KernelError::LinearBranchMismatch {
                                binding: decl_ids[k],
                            });
                        }
                        used[k] = arm1[k].join(used[k]);
                        ghost_erased[k] = arm1_erased[k] && ghost_erased[k];
                        k += 1;
                    }
                    depth = d;
                }
            }
        }

        if depth != 0 {
            return Err(KernelError::InvalidQttCert);
        }

        let mut erased_ghosts = 0u32;
        let mut linear_consumed = 0u32;
        let mut ghost_nodes_remaining = 0u32;

        let mut k = 0usize;
        while k < count {
            match decl_qtys[k] {
                Qty::Zero => {
                    if used[k] != Qty::Zero {
                        return Err(KernelError::GhostLeakToRuntime { binding: decl_ids[k] });
                    }
                    if ghost_erased[k] {
                        erased_ghosts += 1;
                    } else {
                        ghost_nodes_remaining += 1;
                    }
                }
                Qty::One => {
                    if used[k] == Qty::Zero {
                        return Err(KernelError::LinearDropped { binding: decl_ids[k] });
                    }
                    if used[k] != Qty::One {
                        return Err(KernelError::LinearDuplicated { binding: decl_ids[k] });
                    }
                    linear_consumed += 1;
                }
                Qty::Many => {}
            }
            k += 1;
        }

        Ok(VerifiedQtt { erased_ghosts, linear_consumed, ghost_nodes_remaining })
    }

    /// Verifies a topologically ordered Horn-clause [`ProofTree`]. Sorted trusted
    /// tables allow logarithmic lookups. Arbitrary input order requires scans.
    pub fn verify_proof_tree(
        rules: &[HornClause],
        base_facts: &[Fact],
        tree: &ProofTree,
    ) -> Result<VerifiedDerivation, KernelError> {
        let steps = tree.steps.as_slice();
        if steps.is_empty() {
            return Err(KernelError::EmptyProof);
        }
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

        let sorted_facts = base_facts.is_sorted();
        let sorted_rules = rules.windows(2).all(|pair| pair[0].id < pair[1].id);
        for (idx, step) in steps.iter().enumerate() {
            let step_u32 = u32::try_from(idx).map_err(|_| KernelError::InvalidRuleApplication {
                step: u32::MAX,
                rule: RuleId(0),
            })?;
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
                            .map(|i| &rules[i]).map_err(|_| KernelError::UnknownRule(rule))?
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
                    let mut b = 0usize;
                    while b < body_n {
                        let p_idx = premises[b];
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
                        if usize::from(clause.body[b].arity) > MAX_ARITY
                            || !unify_atom(&clause.body[b], &premise_step.fact, &mut env)
                        {
                            return Err(KernelError::InvalidRuleApplication {
                                step: step_u32,
                                rule,
                            });
                        }
                        b += 1;
                    }
                    let mut g = 0usize;
                    while g < neq_n {
                        let (va, vb) = clause.neq[g];
                        let a_val = env.get(usize::from(va)).and_then(|v| *v);
                        let b_val = env.get(usize::from(vb)).and_then(|v| *v);
                        if !matches!((a_val, b_val), (Some(x), Some(y)) if x != y) {
                            return Err(KernelError::NeqGuardViolated {
                                step: step_u32,
                                rule,
                            });
                        }
                        g += 1;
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

        let steps_checked = u32::try_from(steps.len()).unwrap_or(u32::MAX);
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
            if arity > MAX_ENODE_ARITY {
                return Err(KernelError::InvalidEqTerm { term: i_u32 });
            }
            let mut ch = [DefHash::ZERO; MAX_ENODE_ARITY];
            let mut a = 0usize;
            while a < arity {
                let child = node.args[a];
                if child >= i_u32 {
                    return Err(KernelError::InvalidEqTerm { term: i_u32 });
                }
                let c_idx = usize::try_from(child).unwrap_or(usize::MAX);
                ch[a] = guard_hashes.as_slice()[c_idx];
                a += 1;
            }
            let h = hash_eq_term(node.op, &ch[..arity]);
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

        for (idx, &step) in steps.iter().enumerate() {
            let idx_u32 = u32::try_from(idx).map_err(|_| KernelError::InvalidEqStep { step: u32::MAX })?;
            let pair = match step {
                EqStep::Refl { term } => {
                    if usize::try_from(term).unwrap_or(usize::MAX) >= term_count {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    (term, term)
                }
                EqStep::Sym { step: prev } => {
                    if prev >= idx_u32 {
                        return Err(KernelError::NonTopologicalStep {
                            step: idx_u32,
                            referenced: prev,
                        });
                    }
                    let (a, b) = guard_proven.as_slice()[usize::try_from(prev).unwrap_or(0)];
                    (b, a)
                }
                EqStep::Trans { left, right } => {
                    if left >= idx_u32 {
                        return Err(KernelError::NonTopologicalStep {
                            step: idx_u32,
                            referenced: left,
                        });
                    }
                    if right >= idx_u32 {
                        return Err(KernelError::NonTopologicalStep {
                            step: idx_u32,
                            referenced: right,
                        });
                    }
                    let (a, b1) = guard_proven.as_slice()[usize::try_from(left).unwrap_or(0)];
                    let (b2, c) = guard_proven.as_slice()[usize::try_from(right).unwrap_or(0)];
                    let b1_hash = guard_hashes.as_slice()[usize::try_from(b1).unwrap_or(0)];
                    let b2_hash = guard_hashes.as_slice()[usize::try_from(b2).unwrap_or(0)];
                    if b1_hash != b2_hash {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    (a, c)
                }
                EqStep::Cong { lhs, rhs, arity, arg_steps } => {
                    let l_usize = usize::try_from(lhs).unwrap_or(usize::MAX);
                    let r_usize = usize::try_from(rhs).unwrap_or(usize::MAX);
                    if l_usize >= term_count || r_usize >= term_count {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    let lt = terms[l_usize];
                    let rt = terms[r_usize];
                    if lt.op != rt.op || lt.arity != arity || rt.arity != arity {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    let n = usize::from(arity).min(MAX_ENODE_ARITY);
                    let mut a = 0usize;
                    while a < n {
                        let s = arg_steps[a];
                        if s >= idx_u32 {
                            return Err(KernelError::NonTopologicalStep {
                                step: idx_u32,
                                referenced: s,
                            });
                        }
                        let (pl, pr) = guard_proven.as_slice()[usize::try_from(s).unwrap_or(0)];
                        let want_l = guard_hashes.as_slice()[usize::try_from(lt.args[a]).unwrap_or(0)];
                        let want_r = guard_hashes.as_slice()[usize::try_from(rt.args[a]).unwrap_or(0)];
                        let got_l = guard_hashes.as_slice()[usize::try_from(pl).unwrap_or(0)];
                        let got_r = guard_hashes.as_slice()[usize::try_from(pr).unwrap_or(0)];
                        if got_l != want_l || got_r != want_r {
                            return Err(KernelError::InvalidEqStep { step: idx_u32 });
                        }
                        a += 1;
                    }
                    (lhs, rhs)
                }
                EqStep::Axiom { rule_id, lhs, rhs } => {
                    let l_usize = usize::try_from(lhs).unwrap_or(usize::MAX);
                    let r_usize = usize::try_from(rhs).unwrap_or(usize::MAX);
                    if l_usize >= term_count || r_usize >= term_count {
                        return Err(KernelError::InvalidEqStep { step: idx_u32 });
                    }
                    let lh = guard_hashes.as_slice()[l_usize];
                    let rh = guard_hashes.as_slice()[r_usize];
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
        let lhs_hash = guard_hashes.as_slice()[lhs_idx];
        let rhs_hash = guard_hashes.as_slice()[rhs_idx];
        let got_l = guard_hashes.as_slice()[usize::try_from(final_l).unwrap_or(0)];
        let got_r = guard_hashes.as_slice()[usize::try_from(final_r).unwrap_or(0)];
        if got_l != lhs_hash || got_r != rhs_hash {
            return Err(KernelError::GoalMismatch);
        }

        let steps_checked = u32::try_from(steps.len()).unwrap_or(u32::MAX);
        Ok(VerifiedEquality { lhs_hash, rhs_hash, steps_checked, digest: proof.digest })
    }

    /// Verifies an [`ArithProof`] certificate with no external difference-edge assumptions.
    pub fn verify_arith(proof: &ArithProof) -> Result<VerifiedArith, KernelError> {
        Self::verify_arith_with_edges(proof, &[])
    }

    /// Verifies an [`ArithProof`] certificate in strict `O(|diff_chain|)` using checked `i128`
    /// arithmetic, verifying that every edge in a `DifferenceBound` chain appears in
    /// `trusted_edges`.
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
            let mut i = 0usize;
            while i < slice.len() {
                if slice[i].live && slice[i].id == target {
                    return Some(i);
                }
                i += 1;
            }
            None
        }

        fn find_active_loan(slice: &[LoanEntry], target: LoanId) -> Option<usize> {
            let mut i = 0usize;
            while i < slice.len() {
                if slice[i].active && slice[i].loan == target {
                    return Some(i);
                }
                i += 1;
            }
            None
        }

        let mut resources = [empty_res; MAX_TRACKED_RESOURCES];
        let mut res_len = 0usize;
        let mut loans = [empty_loan; MAX_TRACKED_LOANS];
        let mut loan_len = 0usize;
        let mut closed_scopes = [ScopeId(0); MAX_TRACKED_RESOURCES];
        let mut closed_len = 0usize;

        fn is_scope_closed(closed: &[ScopeId], target: ScopeId) -> bool {
            let mut i = 0usize;
            while i < closed.len() {
                if closed[i] == target {
                    return true;
                }
                i += 1;
            }
            false
        }

        for (idx, &op) in ops.iter().enumerate() {
            let op_index = u32::try_from(idx).unwrap_or(u32::MAX);
            match op {
                ResourceOp::Alloc { res, mode, qty, scope, disjoint_group, byte_lo, byte_hi } => {
                    if byte_lo > byte_hi
                        || res_len >= MAX_TRACKED_RESOURCES
                        || is_scope_closed(&closed_scopes[..closed_len], scope)
                    {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    // Overlapping shared reads must belong to the same alias class.
                    let mut i = 0usize;
                    while i < res_len {
                        let r = &resources[i];
                        if r.live {
                            if r.id == res {
                                return Err(KernelError::ResourceViolation { op_index });
                            }
                            if spans_overlap(byte_lo, byte_hi, r.byte_lo, r.byte_hi)
                                && (mode.is_exclusive() || r.mode.is_exclusive()
                                    || r.group != disjoint_group)
                            {
                                return Err(KernelError::ResourceViolation { op_index });
                            }
                        }
                        i += 1;
                    }
                    resources[res_len] = ResEntry {
                        id: res,
                        mode,
                        qty,
                        scope,
                        group: disjoint_group,
                        byte_lo,
                        byte_hi,
                        live: true,
                        consumed: false,
                        active_shared: 0,
                        active_mut: false,
                    };
                    res_len += 1;
                }
                ResourceOp::BorrowShared { src, loan, scope } => {
                    if is_scope_closed(&closed_scopes[..closed_len], scope) {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    let Some(r_idx) = find_live_res(&resources[..res_len], src) else {
                        return Err(KernelError::ResourceViolation { op_index });
                    };
                    if resources[r_idx].consumed || resources[r_idx].active_mut
                        || resources[r_idx].qty.is_erased()
                    {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    if loan_len >= MAX_TRACKED_LOANS || find_active_loan(&loans[..loan_len], loan).is_some() {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    resources[r_idx].active_shared += 1;
                    loans[loan_len] = LoanEntry {
                        loan,
                        src_idx: r_idx,
                        scope,
                        is_mut: false,
                        active: true,
                    };
                    loan_len += 1;
                }
                ResourceOp::BorrowMut { src, loan, scope } => {
                    if is_scope_closed(&closed_scopes[..closed_len], scope) {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    let Some(r_idx) = find_live_res(&resources[..res_len], src) else {
                        return Err(KernelError::ResourceViolation { op_index });
                    };
                    if resources[r_idx].consumed
                        || resources[r_idx].qty.is_erased()
                        || !resources[r_idx].mode.is_exclusive()
                        || resources[r_idx].active_mut
                        || resources[r_idx].active_shared > 0
                    {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    if loan_len >= MAX_TRACKED_LOANS || find_active_loan(&loans[..loan_len], loan).is_some() {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    resources[r_idx].active_mut = true;
                    loans[loan_len] = LoanEntry {
                        loan,
                        src_idx: r_idx,
                        scope,
                        is_mut: true,
                        active: true,
                    };
                    loan_len += 1;
                }
                ResourceOp::ReleaseLoan { loan } => {
                    let Some(l_idx) = find_active_loan(&loans[..loan_len], loan) else {
                        return Err(KernelError::ResourceViolation { op_index });
                    };
                    let entry = loans[l_idx];
                    loans[l_idx].active = false;
                    if entry.is_mut {
                        resources[entry.src_idx].active_mut = false;
                    } else {
                        resources[entry.src_idx].active_shared =
                            resources[entry.src_idx].active_shared.saturating_sub(1);
                    }
                }
                ResourceOp::SplitFrame {
                    whole,
                    left,
                    right,
                    left_group,
                    right_group,
                    split_at,
                } => {
                    if left == right || left_group == right_group {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    let Some(w_idx) = find_live_res(&resources[..res_len], whole) else {
                        return Err(KernelError::ResourceViolation { op_index });
                    };
                    let w = resources[w_idx];
                    if w.consumed
                        || !w.mode.is_exclusive()
                        || w.active_mut
                        || w.active_shared > 0
                        || split_at < w.byte_lo
                        || split_at > w.byte_hi
                        || res_len + 2 > MAX_TRACKED_RESOURCES
                    {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    if find_live_res(&resources[..res_len], left).is_some()
                        || find_live_res(&resources[..res_len], right).is_some()
                    {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    // Consume `whole` linearly and materialize disjoint `left * right`.
                    resources[w_idx].live = false;
                    resources[w_idx].consumed = true;
                    resources[res_len] = ResEntry {
                        id: left,
                        mode: w.mode,
                        qty: w.qty,
                        scope: w.scope,
                        group: left_group,
                        byte_lo: w.byte_lo,
                        byte_hi: split_at,
                        live: true,
                        consumed: false,
                        active_shared: 0,
                        active_mut: false,
                    };
                    resources[res_len + 1] = ResEntry {
                        id: right,
                        mode: w.mode,
                        qty: w.qty,
                        scope: w.scope,
                        group: right_group,
                        byte_lo: split_at,
                        byte_hi: w.byte_hi,
                        live: true,
                        consumed: false,
                        active_shared: 0,
                        active_mut: false,
                    };
                    res_len += 2;
                }
                ResourceOp::JoinFrame { left, right, whole, whole_group } => {
                    if left == right {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    let Some(l_idx) = find_live_res(&resources[..res_len], left) else {
                        return Err(KernelError::ResourceViolation { op_index });
                    };
                    let Some(r_idx) = find_live_res(&resources[..res_len], right) else {
                        return Err(KernelError::ResourceViolation { op_index });
                    };
                    let l = resources[l_idx];
                    let r = resources[r_idx];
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
                        || find_live_res(&resources[..res_len], whole).is_some()
                        || res_len >= MAX_TRACKED_RESOURCES
                    {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    for other in &resources[..res_len] {
                        if other.live && other.id != left && other.id != right
                            && other.group != whole_group
                            && spans_overlap(l.byte_lo, r.byte_hi, other.byte_lo, other.byte_hi)
                        {
                            return Err(KernelError::ResourceViolation { op_index });
                        }
                    }
                    resources[l_idx].live = false;
                    resources[l_idx].consumed = true;
                    resources[r_idx].live = false;
                    resources[r_idx].consumed = true;
                    resources[res_len] = ResEntry {
                        id: whole,
                        mode: l.mode,
                        qty: l.qty,
                        scope: l.scope,
                        group: whole_group,
                        byte_lo: l.byte_lo,
                        byte_hi: r.byte_hi,
                        live: true,
                        consumed: false,
                        active_shared: 0,
                        active_mut: false,
                    };
                    res_len += 1;
                }
                ResourceOp::Consume { res } => {
                    let Some(r_idx) = find_live_res(&resources[..res_len], res) else {
                        return Err(KernelError::ResourceViolation { op_index });
                    };
                    if resources[r_idx].consumed
                        || resources[r_idx].active_mut
                        || resources[r_idx].active_shared > 0
                    {
                        return Err(KernelError::ResourceViolation { op_index });
                    }
                    resources[r_idx].live = false;
                    resources[r_idx].consumed = true;
                }
                ResourceOp::EndScope { scope } => {
                    // Any active loan bound to or borrowing from `scope` MUST already be
                    // released before the region ends (prevents dangling arena escapes).
                    let mut l = 0usize;
                    while l < loan_len {
                        if loans[l].active
                            && (loans[l].scope == scope || resources[loans[l].src_idx].scope == scope)
                        {
                            return Err(KernelError::ResourceViolation { op_index });
                        }
                        l += 1;
                    }
                    let mut i = 0usize;
                    while i < res_len {
                        if resources[i].live && resources[i].scope == scope {
                            if resources[i].qty == Qty::One && !resources[i].consumed {
                                return Err(KernelError::ResourceViolation { op_index });
                            }
                            resources[i].live = false;
                        }
                        i += 1;
                    }
                    if !is_scope_closed(&closed_scopes[..closed_len], scope) {
                        if closed_len >= MAX_TRACKED_RESOURCES {
                            return Err(KernelError::ResourceViolation { op_index });
                        }
                        closed_scopes[closed_len] = scope;
                        closed_len += 1;
                    }
                }
            }
        }

        let end_idx = u32::try_from(ops.len()).unwrap_or(u32::MAX);
        // Verify no active loans leaked past end of trace.
        let mut l = 0usize;
        while l < loan_len {
            if loans[l].active {
                return Err(KernelError::ResourceViolation { op_index: end_idx });
            }
            l += 1;
        }

        // Bijective boundary verification: every declared boundary slot MUST match a surviving
        // live resource with identical `(res, mode, qty, scope, disjoint_group)`.
        for slot in boundary.slots.as_slice() {
            let Some(r_idx) = find_live_res(&resources[..res_len], slot.res) else {
                return Err(KernelError::ResourceViolation { op_index: end_idx });
            };
            let r = resources[r_idx];
            if r.mode != slot.mode
                || r.qty != slot.qty
                || r.scope != slot.scope
                || r.group != slot.disjoint_group
            {
                return Err(KernelError::ResourceViolation { op_index: end_idx });
            }
        }

        // Every surviving live `Qty::One` resource MUST be accounted for in the boundary.
        let mut i = 0usize;
        while i < res_len {
            let r = resources[i];
            if r.live && r.qty == Qty::One && !r.consumed {
                let exported = boundary.slots.as_slice().iter().any(|s| s.res == r.id);
                if !exported {
                    return Err(KernelError::ResourceViolation { op_index: end_idx });
                }
            }
            i += 1;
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
    /// one pass with **0 wrapper allocations and 0 runtime tag bytes**. Sorted
    /// outlives pairs allow logarithmic lookup per cross-scope binding.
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
        let sorted_outlives = verified_outlives.is_sorted();
        h.update(&callee_count.to_le_bytes());

        for call in calls {
            if call.callee.proof.runtime_tag_bytes != 0 {
                return Err(KernelError::NonZeroRuntimeOverhead {
                    tag_bytes: call.callee.proof.runtime_tag_bytes,
                });
            }
            h.update(call.callee.proof.proof_digest.as_bytes());

            let callee_slots = call.callee.proof.abi_boundary.slots.as_slice();
            let mut used_in_call_shared = [false; MAX_BOUNDARY_SLOTS];
            let mut used_in_call_excl = [false; MAX_BOUNDARY_SLOTS];
            let mut callee_slot_bound = [false; MAX_BOUNDARY_SLOTS];
            let mut caller_groups = [None; MAX_BOUNDARY_SLOTS];

            for &binding in call.bindings {
                let c_idx = usize::from(binding.caller_slot);
                let k_idx = usize::from(binding.callee_slot);
                let Some(&c_slot) = caller_slots.get(c_idx) else {
                    return Err(KernelError::InvalidCallSlot {
                        caller_slot: binding.caller_slot,
                        callee_slot: binding.callee_slot,
                    });
                };
                let Some(&k_slot) = callee_slots.get(k_idx) else {
                    return Err(KernelError::InvalidCallSlot {
                        caller_slot: binding.caller_slot,
                        callee_slot: binding.callee_slot,
                    });
                };
                if callee_slot_bound[k_idx] {
                    return Err(KernelError::InvalidCallSlot {
                        caller_slot: binding.caller_slot,
                        callee_slot: binding.callee_slot,
                    });
                }
                callee_slot_bound[k_idx] = true;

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
                for (other, group) in callee_slots.iter().zip(caller_groups.iter()) {
                    if *group == Some(c_slot.disjoint_group)
                        && other.disjoint_group != k_slot.disjoint_group
                    {
                        return Err(KernelError::CrossGameAliasViolation { res: c_slot.res });
                    }
                }
                caller_groups[k_idx] = Some(c_slot.disjoint_group);
                if k_slot.mode.is_exclusive() {
                    if used_in_call_excl[c_idx] || used_in_call_shared[c_idx] {
                        return Err(KernelError::CrossGameAliasViolation { res: c_slot.res });
                    }
                    used_in_call_excl[c_idx] = true;
                } else {
                    if used_in_call_excl[c_idx] {
                        return Err(KernelError::CrossGameAliasViolation { res: c_slot.res });
                    }
                    used_in_call_shared[c_idx] = true;
                }

                // 5. Linear consumption across sequential calls.
                if caller_consumed[c_idx] {
                    return Err(KernelError::LinearDuplicated {
                        binding: u16::from(binding.caller_slot),
                    });
                }
                if k_slot.mode == AccessMode::OwnedConsume {
                    // A move cannot discard or duplicate a linear obligation.
                    if c_slot.qty == Qty::One && k_slot.qty != Qty::One {
                        return Err(KernelError::InvalidCallSlot {
                            caller_slot: binding.caller_slot,
                            callee_slot: binding.callee_slot,
                        });
                    }
                    caller_consumed[c_idx] = true;
                }

                h.update(&[binding.caller_slot, binding.callee_slot]);
                total_bindings = total_bindings.checked_add(1)
                    .ok_or(KernelError::InvalidBoundaryContract)?;
            }

            // Every callee boundary slot MUST be supplied by the caller.
            let mut k = 0usize;
            while k < callee_slots.len() {
                if !callee_slot_bound[k] {
                    return Err(KernelError::InvalidCallSlot {
                        caller_slot: u8::MAX,
                        callee_slot: u8::try_from(k).unwrap_or(u8::MAX),
                    });
                }
                k += 1;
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
// Internal Linear Helpers (Zero Search, Zero Allocation)
// ---------------------------------------------------------------------------

fn find_binding(ids: &[u16], target: u16) -> Option<usize> {
    let mut i = 0usize;
    while i < ids.len() {
        if ids[i] == target {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Checks boundary contract well-formedness: unique `ResourceId`s and pairwise distinct
/// `DisjointClass` across all exclusive/owned slots.
pub(crate) fn conflicting_slot(boundary: &BoundaryContract) -> Option<ResourceId> {
    let slots = boundary.slots.as_slice();
    let mut i = 0usize;
    while i < slots.len() {
        let mut j = i + 1;
        while j < slots.len() {
            if slots[i].res == slots[j].res {
                return Some(slots[j].res);
            }
            if (slots[i].mode.is_exclusive() || slots[j].mode.is_exclusive())
                && slots[i].disjoint_group == slots[j].disjoint_group
            {
                return Some(slots[j].res);
            }
            j += 1;
        }
        i += 1;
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
    let n = usize::from(atom.arity);
    let mut i = 0usize;
    while i < n {
        match atom.args[i] {
            ArgPattern::Const(c) => {
                if fact.args[i] != c {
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
                        if bound != fact.args[i] {
                            return false;
                        }
                    }
                    None => {
                        *slot = Some(fact.args[i]);
                    }
                }
            }
        }
        i += 1;
    }
    true
}

/// Instantiates `atom` under substitution `env` into a canonical ground [`Fact`].
pub(crate) fn instantiate_atom(
    atom: &Atom,
    env: &[Option<u32>; MAX_RULE_VARS],
) -> Option<Fact> {
    let mut args = [0u32; MAX_ARITY];
    let n = usize::from(atom.arity);
    if n > MAX_ARITY {
        return None;
    }
    let mut i = 0usize;
    while i < n {
        match atom.args[i] {
            ArgPattern::Const(c) => args[i] = c,
            ArgPattern::Var(v) => {
                let val = (*env.get(usize::from(v))?)?;
                args[i] = val;
            }
        }
        i += 1;
    }
    Some(Fact { rel: atom.rel, arity: atom.arity, args })
}
