//! Lean 4.35.0 `BlazeSemantics.Air` Equivalence Proof Emitter, Banned-Token Auditor, and
//! Rule-74 BLAKE3 Proof Receipt Verifier (`src/lean_proof.rs`).
//!
//! Emits self-contained Lean 4 theorem modules importing `BlazeSemantics.Air` and
//! `Std.Tactic.BVDecide`, proving both:
//! - Conditional refinement: `∀ env, <name>_precond env → ExprRefinesAt <spec> <cand> env`
//! - Unconditional `BlazeSemantics.Air.ExprRefines (.assume <precond_expr> <spec>) <cand>`
//!
//! Guarantees zero banned tokens (`sorry`, `axiom`, `unsafe`, `admit`, `implemented_by`,
//! `native_decide`) in emitted Lean source, and binds every [`VerifiedProofReceipt`] via
//! domain-separated BLAKE3 digests over `(spec_decl, candidate_expr, lean_source, lean_version)`.

use blaze_blake3::Hasher;

use crate::spec::{
    CostObjective, MAX_EXPR_NODES, Postcondition, Precondition, PrimitivePrecond, SpecDecl,
    SpecError, SpecExpr, SpecNode, UnOp,
};

/// Pinned Lean 4 toolchain version matching `lean/lean-toolchain`.
pub const EXPECTED_LEAN_VERSION: &str = "leanprover/lean4:v4.35.0";

/// Maximum byte size of an emitted Lean 4 proof module in zero-allocation stack storage.
pub const MAX_LEAN_PROOF_BYTES: usize = 16_384;

/// Banned Lean 4 tokens that must NEVER appear in any emitted or verified proof artifact.
const BANNED_LEAN_TOKENS: [&str; 8] = [
    "sorry",
    "sorryAx",
    "axiom",
    "unsafe",
    "admit",
    "implemented_by",
    "native_decide",
    "extern",
];

/// Required structural anchors that every valid emitted proof module must contain.
const REQUIRED_LEAN_ANCHORS: [&str; 6] = [
    "import BlazeSemantics.Air",
    "import Std.Tactic.BVDecide",
    "namespace BlazeSemantics.SpecSynth",
    "ExprRefinesAt",
    "bv_decide",
    "end BlazeSemantics.SpecSynth",
];

/// Fixed-capacity ASCII identifier buffer (zero heap allocation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NameBuf<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> Default for NameBuf<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> NameBuf<N> {
    /// Creates an empty identifier buffer.
    pub const fn new() -> Self {
        Self { bytes: [0u8; N], len: 0 }
    }

    /// Length in bytes.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Valid UTF-8 view of the stored identifier.
    #[inline]
    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len]).unwrap_or_default()
    }

    fn push_str(&mut self, s: &str) -> bool {
        let src = s.as_bytes();
        let end = self.len.saturating_add(src.len());
        if end > N {
            return false;
        }
        self.bytes[self.len..end].copy_from_slice(src);
        self.len = end;
        true
    }
}

/// Fixed-capacity UTF-8 Lean 4 source buffer (zero heap allocation, zero `core::fmt`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LeanSourceBuf {
    bytes: [u8; MAX_LEAN_PROOF_BYTES],
    len: usize,
    line_count: u32,
}

impl Default for LeanSourceBuf {
    fn default() -> Self {
        Self::new()
    }
}

impl LeanSourceBuf {
    /// Creates an empty Lean source buffer.
    pub const fn new() -> Self {
        Self {
            bytes: [0u8; MAX_LEAN_PROOF_BYTES],
            len: 0,
            line_count: 0,
        }
    }

    /// Clears buffer contents in place.
    pub fn clear(&mut self) {
        self.len = 0;
        self.line_count = 0;
    }

    /// Byte length of valid emitted Lean 4 source.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[cfg(test)]
    pub(crate) fn corrupt_byte_for_test(&mut self, index: usize, new_byte: u8) {
        if index < self.len {
            self.bytes[index] = new_byte;
        }
    }

    /// True if zero bytes have been emitted.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Number of emitted lines.
    #[inline]
    pub const fn line_count(&self) -> u32 {
        self.line_count
    }

    /// Raw UTF-8 bytes of the emitted module.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// Valid UTF-8 string view of the emitted module.
    #[inline]
    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len]).unwrap_or_default()
    }

    fn push_byte(&mut self, b: u8) -> Result<(), LeanEmitError> {
        if self.len >= MAX_LEAN_PROOF_BYTES {
            return Err(LeanEmitError::BufferOverflow { max_bytes: MAX_LEAN_PROOF_BYTES });
        }
        self.bytes[self.len] = b;
        self.len += 1;
        if b == b'\n' {
            self.line_count = self.line_count.saturating_add(1);
        }
        Ok(())
    }

    fn push_str(&mut self, s: &str) -> Result<(), LeanEmitError> {
        let src = s.as_bytes();
        let end = self.len.saturating_add(src.len());
        if end > MAX_LEAN_PROOF_BYTES {
            return Err(LeanEmitError::BufferOverflow { max_bytes: MAX_LEAN_PROOF_BYTES });
        }
        self.bytes[self.len..end].copy_from_slice(src);
        self.len = end;
        let mut newlines = 0u32;
        for &b in src {
            if b == b'\n' {
                newlines = newlines.saturating_add(1);
            }
        }
        self.line_count = self.line_count.saturating_add(newlines);
        Ok(())
    }

    fn push_u64_dec(&mut self, mut n: u64) -> Result<(), LeanEmitError> {
        if n == 0 {
            return self.push_byte(b'0');
        }
        let mut digits = [0u8; 20];
        let mut count = 0usize;
        while n > 0 && count < digits.len() {
            let rem = (n % 10).to_le_bytes()[0];
            digits[count] = b'0' + rem;
            n /= 10;
            count += 1;
        }
        while count > 0 {
            count -= 1;
            self.push_byte(digits[count])?;
        }
        Ok(())
    }

    fn push_bv64_hex(&mut self, v: u64) -> Result<(), LeanEmitError> {
        if v == 0 {
            return self.push_str("0#64");
        }
        if v == 1 {
            return self.push_str("1#64");
        }
        const HEX: [u8; 16] = *b"0123456789ABCDEF";
        self.push_str("0x")?;
        let mut started = false;
        let mut shift = 60u32;
        loop {
            let nibble = usize::from(((v >> shift) & 0xF).to_le_bytes()[0]);
            if nibble != 0 || started || shift == 0 {
                started = true;
                self.push_byte(HEX[nibble])?;
            }
            if shift == 0 {
                break;
            }
            shift -= 4;
        }
        self.push_str("#64")
    }
}

/// Complete emitted Lean 4 equivalence proof artifact ready for Lean 4.35.0 verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LeanProofModule {
    pub spec_name: &'static str,
    pub candidate_name: &'static str,
    pub theorem_name: NameBuf<128>,
    pub source: LeanSourceBuf,
    pub source_digest: [u8; 32],
    pub spec_digest: [u8; 32],
    pub candidate_digest: [u8; 32],
}

impl Default for LeanProofModule {
    fn default() -> Self {
        Self::empty()
    }
}

impl LeanProofModule {
    /// Empty uninitialized proof module sentinel for zero-allocation in-place emission.
    pub const fn empty() -> Self {
        Self {
            spec_name: "",
            candidate_name: "",
            theorem_name: NameBuf::new(),
            source: LeanSourceBuf::new(),
            source_digest: [0u8; 32],
            spec_digest: [0u8; 32],
            candidate_digest: [0u8; 32],
        }
    }

    /// Emitted Lean 4 source text.
    #[inline]
    pub fn as_str(&self) -> &str {
        self.source.as_str()
    }

    /// Emitted primary theorem identifier (`<spec>_<cand>_sound`).
    #[inline]
    pub fn theorem_name(&self) -> &str {
        self.theorem_name.as_str()
    }
}

/// Untrusted claim produced by an external Lean 4 checker run before receipt sealing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProofReceiptClaim {
    /// Exact Lean toolchain version string reported by the checker.
    pub lean_version: &'static str,
    /// True iff Lean 4 exited with status 0 and zero errors.
    pub exit_ok: bool,
    /// BLAKE3 digest of the `.lean` file actually fed to the checker.
    pub claimed_source_digest: [u8; 32],
    /// Heartbeats reported by Lean 4 (informational audit telemetry).
    pub heartbeats_used: u32,
}

/// Rule-74 private-field proof token sealing a verified Lean 4 equivalence proof.
///
/// Downstream promotion gates accept [`VerifiedProofReceipt`] so verification runs once and
/// cannot be forged, bypassed, or replayed across mismatched specs or candidates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedProofReceipt {
    receipt_digest: [u8; 32],
    lean_source_digest: [u8; 32],
    line_count: u32,
    byte_len: u32,
}

impl VerifiedProofReceipt {
    /// Domain-separated BLAKE3 receipt digest binding `(spec, candidate, lean_source, version)`.
    #[inline]
    pub const fn receipt_digest(&self) -> &[u8; 32] {
        &self.receipt_digest
    }

    /// BLAKE3 digest of the verified Lean 4 source module.
    #[inline]
    pub const fn lean_source_digest(&self) -> &[u8; 32] {
        &self.lean_source_digest
    }

    /// Line count of the verified Lean 4 module.
    #[inline]
    pub const fn line_count(&self) -> u32 {
        self.line_count
    }

    /// Byte length of the verified Lean 4 module.
    #[inline]
    pub const fn byte_len(&self) -> u32 {
        self.byte_len
    }
}

/// Typed Lean 4 emission failure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LeanEmitError {
    /// Input spec or candidate failed structural validation.
    InvalidSpec(SpecError),
    /// Spec or candidate identifier was empty or contained non-ASCII-identifier characters.
    InvalidIdentifier { name: &'static str },
    /// Combined theorem name exceeded the 128-byte [`NameBuf`] cap.
    TheoremNameTooLong { spec: &'static str, candidate: &'static str },
    /// Emitted Lean 4 module exceeded [`MAX_LEAN_PROOF_BYTES`].
    BufferOverflow { max_bytes: usize },
    /// Emitted Lean 4 source failed the post-emission banned-token / anchor self-audit.
    AuditFailed(ProofVerifyError),
}

/// Typed Lean 4 proof receipt verification failure (Rule 3: loud refusal naming exact cause).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofVerifyError {
    /// Lean checker reported a non-zero exit status.
    CheckerFailed,
    /// Lean toolchain version did not match [`EXPECTED_LEAN_VERSION`].
    VersionMismatch { expected: &'static str, actual: &'static str },
    /// Source bytes did not match `module.source_digest` or `claim.claimed_source_digest`.
    SourceDigestMismatch,
    /// Module's sealed `spec_digest` did not match the live [`SpecDecl`].
    SpecDigestMismatch,
    /// Module's sealed `candidate_digest` did not match the live candidate [`SpecExpr`].
    CandidateDigestMismatch,
    /// Forbidden Lean escape hatch token appeared in the proof source.
    BannedTokenFound { token: &'static str },
    /// Required structural anchor (import, namespace, `ExprRefinesAt`, `bv_decide`) was missing.
    MissingRequiredAnchor { anchor: &'static str },
    /// Proof module source was empty.
    EmptySource,
}

/// Validates that `name` is a non-empty ASCII Lean identifier (`[A-Za-z_][A-Za-z0-9_]*`).
fn is_valid_lean_ident(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    let mut i = 1usize;
    while i < bytes.len() {
        let b = bytes[i];
        if !(b.is_ascii_alphanumeric() || b == b'_') {
            return false;
        }
        i += 1;
    }
    true
}

/// Computes a deterministic domain-separated BLAKE3 digest of a [`SpecExpr`].
pub fn digest_spec_expr(expr: &SpecExpr) -> [u8; 32] {
    let mut h = Hasher::new();
    h.update(b"blaze-spec-expr-v1\0");
    let nodes = expr.nodes();
    h.update(&u16::try_from(nodes.len()).unwrap_or_default().to_le_bytes());
    h.update(&expr.root().0.to_le_bytes());
    let mut i = 0usize;
    while i < nodes.len() {
        match nodes[i] {
            SpecNode::Var(id) => {
                h.update(&[1, id]);
            }
            SpecNode::Const(v) => {
                h.update(&[2]);
                h.update(&v.to_le_bytes());
            }
            SpecNode::UnOp { op, x } => {
                h.update(&[3, op.tag_byte()]);
                match op {
                    UnOp::ZExt(w) | UnOp::Trunc(w) => {
                        h.update(&[w.tag_byte()]);
                    }
                    UnOp::Not | UnOp::Neg => {}
                }
                h.update(&x.0.to_le_bytes());
            }
            SpecNode::BinOp { op, lhs, rhs } => {
                h.update(&[4, op.tag_byte()]);
                h.update(&lhs.0.to_le_bytes());
                h.update(&rhs.0.to_le_bytes());
            }
            SpecNode::Cmp { cond, lhs, rhs } => {
                h.update(&[5, cond.tag_byte()]);
                h.update(&lhs.0.to_le_bytes());
                h.update(&rhs.0.to_le_bytes());
            }
            SpecNode::Select { cond, t_val, f_val } => {
                h.update(&[6]);
                h.update(&cond.0.to_le_bytes());
                h.update(&t_val.0.to_le_bytes());
                h.update(&f_val.0.to_le_bytes());
            }
            SpecNode::Assume { cond, body } => {
                h.update(&[7]);
                h.update(&cond.0.to_le_bytes());
                h.update(&body.0.to_le_bytes());
            }
        }
        i += 1;
    }
    h.finalize()
}

fn hash_primitive_precond(h: &mut Hasher, p: PrimitivePrecond) {
    match p {
        PrimitivePrecond::VarLt { var, bound } => {
            h.update(&[1, var]);
            h.update(&bound.to_le_bytes());
        }
        PrimitivePrecond::VarNonZero { var } => {
            h.update(&[2, var]);
        }
        PrimitivePrecond::VarIsPow2 { var } => {
            h.update(&[3, var]);
        }
        PrimitivePrecond::VarUle { lhs, rhs } => {
            h.update(&[4, lhs, rhs]);
        }
        PrimitivePrecond::SumNoOverflow { lhs, rhs } => {
            h.update(&[5, lhs, rhs]);
        }
    }
}

/// Computes a deterministic domain-separated BLAKE3 digest of a [`SpecDecl`].
pub fn digest_spec_decl(spec: &SpecDecl) -> [u8; 32] {
    let mut h = Hasher::new();
    h.update(b"blaze-spec-decl-v1\0");
    h.update(spec.name.as_bytes());
    h.update(&[0, spec.arity]);
    match spec.requires {
        Precondition::True => {
            h.update(&[1]);
        }
        Precondition::VarLt { var, bound } => {
            h.update(&[2, var]);
            h.update(&bound.to_le_bytes());
        }
        Precondition::VarNonZero { var } => {
            h.update(&[3, var]);
        }
        Precondition::VarIsPow2 { var } => {
            h.update(&[4, var]);
        }
        Precondition::AlignUpNoOverflow { val_var, align_var } => {
            h.update(&[5, val_var, align_var]);
        }
        Precondition::And2 { first, second } => {
            h.update(&[6]);
            hash_primitive_precond(&mut h, first);
            hash_primitive_precond(&mut h, second);
        }
    }
    match spec.ensures {
        Postcondition::ExactSpec => {
            h.update(&[1]);
        }
        Postcondition::BoolResult => {
            h.update(&[2]);
        }
        Postcondition::AlignedAndUge { val_var, align_var } => {
            h.update(&[3, val_var, align_var]);
        }
        Postcondition::MinOfTwo { lhs, rhs } => {
            h.update(&[4, lhs, rhs]);
        }
        Postcondition::ResultUleVar { var } => {
            h.update(&[5, var]);
        }
        Postcondition::ResultUltPow2 { shift_var } => {
            h.update(&[6, shift_var]);
        }
    }
    let obj_tag: u8 = match spec.objective {
        CostObjective::MinCycles => 1,
        CostObjective::MinUops => 2,
        CostObjective::MinBytes => 3,
        CostObjective::MaxComplexity => 4,
    };
    h.update(&[obj_tag]);
    h.update(spec.chip.name().as_bytes());
    h.update(&digest_spec_expr(&spec.spec_body));
    h.finalize()
}

/// Renders a single [`SpecExpr`] DAG into linear-size Lean 4 `let`-bound `AirExpr` syntax.
fn render_air_expr(buf: &mut LeanSourceBuf, expr: &SpecExpr) -> Result<(), LeanEmitError> {
    let nodes = expr.nodes();
    let reachable = expr.reachable_mask();
    let mut i = 0usize;
    while i < nodes.len() && i < MAX_EXPR_NODES {
        let is_reach = ((reachable >> u32::try_from(i).unwrap_or_default()) & 1) == 1;
        if is_reach {
            buf.push_str("  let n")?;
            buf.push_u64_dec(u64::try_from(i).unwrap_or_default())?;
            buf.push_str(" : AirExpr := ")?;
            match nodes[i] {
                SpecNode::Var(id) => {
                    buf.push_str("AirExpr.var ")?;
                    buf.push_u64_dec(u64::from(id))?;
                }
                SpecNode::Const(v) => {
                    buf.push_str("AirExpr.const ")?;
                    buf.push_bv64_hex(v)?;
                }
                SpecNode::UnOp { op, x } => {
                    buf.push_str("AirExpr.unop ")?;
                    match op {
                        UnOp::Not => buf.push_str("UnOp.not")?,
                        UnOp::Neg => buf.push_str("UnOp.neg")?,
                        UnOp::ZExt(w) => {
                            buf.push_str("(UnOp.zext ")?;
                            buf.push_str(w.lean_ctor())?;
                            buf.push_str(")")?;
                        }
                        UnOp::Trunc(w) => {
                            buf.push_str("(UnOp.trunc ")?;
                            buf.push_str(w.lean_ctor())?;
                            buf.push_str(")")?;
                        }
                    }
                    buf.push_str(" n")?;
                    buf.push_u64_dec(u64::from(x.0))?;
                }
                SpecNode::BinOp { op, lhs, rhs } => {
                    buf.push_str("AirExpr.binop ")?;
                    buf.push_str(op.lean_ctor())?;
                    buf.push_str(" n")?;
                    buf.push_u64_dec(u64::from(lhs.0))?;
                    buf.push_str(" n")?;
                    buf.push_u64_dec(u64::from(rhs.0))?;
                }
                SpecNode::Cmp { cond, lhs, rhs } => {
                    buf.push_str("AirExpr.cmp ")?;
                    buf.push_str(cond.lean_ctor())?;
                    buf.push_str(" n")?;
                    buf.push_u64_dec(u64::from(lhs.0))?;
                    buf.push_str(" n")?;
                    buf.push_u64_dec(u64::from(rhs.0))?;
                }
                SpecNode::Select { cond, t_val, f_val } => {
                    buf.push_str("AirExpr.select n")?;
                    buf.push_u64_dec(u64::from(cond.0))?;
                    buf.push_str(" n")?;
                    buf.push_u64_dec(u64::from(t_val.0))?;
                    buf.push_str(" n")?;
                    buf.push_u64_dec(u64::from(f_val.0))?;
                }
                SpecNode::Assume { cond, body } => {
                    buf.push_str("AirExpr.assume n")?;
                    buf.push_u64_dec(u64::from(cond.0))?;
                    buf.push_str(" n")?;
                    buf.push_u64_dec(u64::from(body.0))?;
                }
            }
            buf.push_str("\n")?;
        }
        i += 1;
    }
    buf.push_str("  n")?;
    buf.push_u64_dec(u64::from(expr.root().0))?;
    buf.push_str("\n")
}

/// Renders a [`PrimitivePrecond`] as a Lean 4 `Prop` over `env : ValId → BitVec 64`.
fn render_primitive_prop(buf: &mut LeanSourceBuf, p: PrimitivePrecond) -> Result<(), LeanEmitError> {
    match p {
        PrimitivePrecond::VarLt { var, bound } => {
            buf.push_str("(env ")?;
            buf.push_u64_dec(u64::from(var))?;
            buf.push_str(").ult ")?;
            buf.push_bv64_hex(bound)?;
            buf.push_str(" = true")
        }
        PrimitivePrecond::VarNonZero { var } => {
            buf.push_str("env ")?;
            buf.push_u64_dec(u64::from(var))?;
            buf.push_str(" ≠ 0#64")
        }
        PrimitivePrecond::VarIsPow2 { var } => {
            buf.push_str("(env ")?;
            buf.push_u64_dec(u64::from(var))?;
            buf.push_str(" ≠ 0#64 ∧ (env ")?;
            buf.push_u64_dec(u64::from(var))?;
            buf.push_str(" &&& (env ")?;
            buf.push_u64_dec(u64::from(var))?;
            buf.push_str(" - 1#64)) = 0#64)")
        }
        PrimitivePrecond::VarUle { lhs, rhs } => {
            buf.push_str("(env ")?;
            buf.push_u64_dec(u64::from(lhs))?;
            buf.push_str(").ule (env ")?;
            buf.push_u64_dec(u64::from(rhs))?;
            buf.push_str(") = true")
        }
        PrimitivePrecond::SumNoOverflow { lhs, rhs } => {
            buf.push_str("(env ")?;
            buf.push_u64_dec(u64::from(lhs))?;
            buf.push_str(").ule (0xFFFFFFFFFFFFFFFF#64 - env ")?;
            buf.push_u64_dec(u64::from(rhs))?;
            buf.push_str(") = true")
        }
    }
}

/// Renders a [`Precondition`] as a Lean 4 `Prop` over `env : ValId → BitVec 64`.
fn render_precond_prop(buf: &mut LeanSourceBuf, pre: &Precondition) -> Result<(), LeanEmitError> {
    match *pre {
        Precondition::True => buf.push_str("True"),
        Precondition::VarLt { var, bound } => {
            render_primitive_prop(buf, PrimitivePrecond::VarLt { var, bound })
        }
        Precondition::VarNonZero { var } => {
            render_primitive_prop(buf, PrimitivePrecond::VarNonZero { var })
        }
        Precondition::VarIsPow2 { var } => {
            render_primitive_prop(buf, PrimitivePrecond::VarIsPow2 { var })
        }
        Precondition::AlignUpNoOverflow { val_var, align_var } => {
            render_primitive_prop(buf, PrimitivePrecond::VarIsPow2 { var: align_var })?;
            buf.push_str(" ∧ (env ")?;
            buf.push_u64_dec(u64::from(val_var))?;
            buf.push_str(").ule (0xFFFFFFFFFFFFFFFF#64 - (env ")?;
            buf.push_u64_dec(u64::from(align_var))?;
            buf.push_str(" - 1#64)) = true")
        }
        Precondition::And2 { first, second } => {
            buf.push_str("(")?;
            render_primitive_prop(buf, first)?;
            buf.push_str(") ∧ (")?;
            render_primitive_prop(buf, second)?;
            buf.push_str(")")
        }
    }
}

/// Emits a self-contained Lean 4.35.0 equivalence proof module into `out` (zero allocation).
///
/// The emitted module imports `BlazeSemantics.Air` and `Std.Tactic.BVDecide`, contains zero
/// banned tokens, and proves both conditional `ExprRefinesAt` and unconditional `ExprRefines`
/// over `AirExpr.assume`.
pub fn emit_lean_proof_into(
    spec: &SpecDecl,
    candidate_name: &'static str,
    candidate: &SpecExpr,
    out: &mut LeanProofModule,
) -> Result<(), LeanEmitError> {
    spec.validate().map_err(LeanEmitError::InvalidSpec)?;
    candidate.validate(spec.arity).map_err(LeanEmitError::InvalidSpec)?;

    if !is_valid_lean_ident(spec.name) {
        return Err(LeanEmitError::InvalidIdentifier { name: spec.name });
    }
    if !is_valid_lean_ident(candidate_name) {
        return Err(LeanEmitError::InvalidIdentifier { name: candidate_name });
    }

    let precond_expr = spec.requires.to_spec_expr().map_err(LeanEmitError::InvalidSpec)?;

    let mut thm_name: NameBuf<128> = NameBuf::new();
    if !(thm_name.push_str(spec.name)
        && thm_name.push_str("_")
        && thm_name.push_str(candidate_name)
        && thm_name.push_str("_sound"))
    {
        return Err(LeanEmitError::TheoremNameTooLong {
            spec: spec.name,
            candidate: candidate_name,
        });
    }

    out.spec_name = spec.name;
    out.candidate_name = candidate_name;
    out.theorem_name = thm_name;
    out.source.clear();

    let buf = &mut out.source;
    buf.push_str("import BlazeSemantics.Air\n")?;
    buf.push_str("import Std.Tactic.BVDecide\n\n")?;
    buf.push_str("/-!\n")?;
    buf.push_str("# BlazeSemantics.SpecSynth — Auto-Emitted Spec-First Equivalence Proof\n\n")?;
    buf.push_str("Specification: `")?;
    buf.push_str(spec.name)?;
    buf.push_str("`\nCandidate: `")?;
    buf.push_str(candidate_name)?;
    buf.push_str("`\nTarget microarchitecture: `")?;
    buf.push_str(spec.chip.name())?;
    buf.push_str("`\nPure Lean 4.35.0 core proof obligations — complete derivations only.\n-/\n\n")?;
    buf.push_str("set_option maxHeartbeats 200000\n\n")?;
    buf.push_str("namespace BlazeSemantics.SpecSynth\n\n")?;
    buf.push_str("open BlazeLir\n")?;
    buf.push_str("open BlazeSemantics.Air\n\n")?;

    // Conditional environment-parameterized Alive2 refinement predicate.
    buf.push_str("/-- Pointwise Alive2 expression refinement at SSA environment `env`. -/\n")?;
    buf.push_str("def ExprRefinesAt (src dst : AirExpr) (env : ValId → BitVec 64) : Prop :=\n")?;
    buf.push_str("  Refines (evalExpr env src) (evalExpr env dst)\n\n")?;

    // Reference specification AIR expression.
    buf.push_str("/-- Reference specification `AirExpr` for `")?;
    buf.push_str(spec.name)?;
    buf.push_str("`. -/\n")?;
    buf.push_str("def ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_spec : AirExpr :=\n")?;
    render_air_expr(buf, &spec.spec_body)?;
    buf.push_str("\n")?;

    // Candidate implementation AIR expression.
    buf.push_str("/-- Candidate implementation `AirExpr` for `")?;
    buf.push_str(candidate_name)?;
    buf.push_str("`. -/\n")?;
    buf.push_str("def ")?;
    buf.push_str(candidate_name)?;
    buf.push_str("_cand : AirExpr :=\n")?;
    render_air_expr(buf, candidate)?;
    buf.push_str("\n")?;

    // Precondition expression for `AirExpr.assume`.
    buf.push_str("/-- Executable precondition `AirExpr` for `")?;
    buf.push_str(spec.name)?;
    buf.push_str("`. -/\n")?;
    buf.push_str("def ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_precond_expr : AirExpr :=\n")?;
    render_air_expr(buf, &precond_expr)?;
    buf.push_str("\n")?;

    // Logical precondition Prop.
    buf.push_str("/-- Contract precondition (`requires`) for `")?;
    buf.push_str(spec.name)?;
    buf.push_str("`. -/\n")?;
    buf.push_str("def ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_precond (env : ValId → BitVec 64) : Prop :=\n  ")?;
    render_precond_prop(buf, &spec.requires)?;
    buf.push_str("\n\n")?;

    // Primary conditional equivalence theorem.
    buf.push_str("/-- Soundness theorem: under `")?;
    buf.push_str(spec.name)?;
    buf.push_str("_precond`, `")?;
    buf.push_str(candidate_name)?;
    buf.push_str("` refines `")?;
    buf.push_str(spec.name)?;
    buf.push_str("` across all 2^64 bitvectors. -/\n")?;
    buf.push_str("theorem ")?;
    buf.push_str(thm_name.as_str())?;
    buf.push_str(" :\n    ∀ env, ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_precond env → ExprRefinesAt ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_spec ")?;
    buf.push_str(candidate_name)?;
    buf.push_str("_cand env := by\n")?;
    buf.push_str("  intro env hpre\n")?;
    buf.push_str("  simp only [ExprRefinesAt, ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_spec, ")?;
    buf.push_str(candidate_name)?;
    buf.push_str("_cand, ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_precond,\n")?;
    buf.push_str("    Refines, evalExpr, Outcome.bind, evalUnOp, evalBinOp, evalIntCond, Width.mask] at hpre ⊢\n")?;
    buf.push_str("  intro hne\n")?;
    buf.push_str("  repeat (first | split at hne | split)\n")?;
    buf.push_str("  all_goals (simp_all only [Outcome.ok.injEq, reduceCtorEq] <;> bv_decide)\n\n")?;

    // Unconditional `BlazeSemantics.Air.ExprRefines` form using `AirExpr.assume`.
    buf.push_str("/-- Unconditional `BlazeSemantics.Air.ExprRefines` theorem over `AirExpr.assume`. -/\n")?;
    buf.push_str("theorem ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_")?;
    buf.push_str(candidate_name)?;
    buf.push_str("_exprRefines :\n    ExprRefines (AirExpr.assume ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_precond_expr ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_spec) ")?;
    buf.push_str(candidate_name)?;
    buf.push_str("_cand := by\n")?;
    buf.push_str("  intro env hne\n")?;
    buf.push_str("  simp only [")?;
    buf.push_str(spec.name)?;
    buf.push_str("_precond_expr, ")?;
    buf.push_str(spec.name)?;
    buf.push_str("_spec, ")?;
    buf.push_str(candidate_name)?;
    buf.push_str("_cand,\n")?;
    buf.push_str("    evalExpr, Outcome.bind, evalUnOp, evalBinOp, evalIntCond, Width.mask] at hne ⊢\n")?;
    buf.push_str("  repeat (first | split at hne | split)\n")?;
    buf.push_str("  all_goals (simp_all only [Outcome.ok.injEq, reduceCtorEq] <;> bv_decide)\n\n")?;

    buf.push_str("end BlazeSemantics.SpecSynth\n")?;

    out.spec_digest = digest_spec_decl(spec);
    out.candidate_digest = digest_spec_expr(candidate);
    out.source_digest = blaze_blake3::hash(out.source.as_bytes());

    audit_lean_source(out.source.as_str()).map_err(LeanEmitError::AuditFailed)?;
    Ok(())
}

/// Checks whether ASCII byte `b` can be part of a Lean identifier token.
#[inline]
const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

/// Returns `true` if `token` occurs as a standalone identifier word inside `src`.
fn contains_word(src: &str, token: &str) -> bool {
    let hay = src.as_bytes();
    let needle = token.as_bytes();
    if needle.is_empty() || needle.len() > hay.len() {
        return false;
    }
    let last = hay.len() - needle.len();
    let mut i = 0usize;
    while i <= last {
        let mut matched = true;
        let mut j = 0usize;
        while j < needle.len() {
            if hay[i + j] != needle[j] {
                matched = false;
                break;
            }
            j += 1;
        }
        if matched {
            let left_ok = i == 0 || !is_ident_byte(hay[i - 1]);
            let right_idx = i + needle.len();
            let right_ok = right_idx == hay.len() || !is_ident_byte(hay[right_idx]);
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Audits Lean 4 source text for banned escape-hatch tokens and mandatory structural anchors.
pub fn audit_lean_source(src: &str) -> Result<(), ProofVerifyError> {
    if src.is_empty() {
        return Err(ProofVerifyError::EmptySource);
    }
    let mut i = 0usize;
    while i < BANNED_LEAN_TOKENS.len() {
        let tok = BANNED_LEAN_TOKENS[i];
        if contains_word(src, tok) {
            return Err(ProofVerifyError::BannedTokenFound { token: tok });
        }
        i += 1;
    }
    let mut j = 0usize;
    while j < REQUIRED_LEAN_ANCHORS.len() {
        let anchor = REQUIRED_LEAN_ANCHORS[j];
        if !src.contains(anchor) {
            return Err(ProofVerifyError::MissingRequiredAnchor { anchor });
        }
        j += 1;
    }
    Ok(())
}

/// Verifies a [`ProofReceiptClaim`] against `(spec, candidate, module)` and seals a Rule-74
/// [`VerifiedProofReceipt`] bound by domain-separated BLAKE3 digests.
pub fn verify_proof_receipt(
    spec: &SpecDecl,
    candidate: &SpecExpr,
    module: &LeanProofModule,
    claim: &ProofReceiptClaim,
) -> Result<VerifiedProofReceipt, ProofVerifyError> {
    if !claim.exit_ok {
        return Err(ProofVerifyError::CheckerFailed);
    }
    if claim.lean_version != EXPECTED_LEAN_VERSION {
        return Err(ProofVerifyError::VersionMismatch {
            expected: EXPECTED_LEAN_VERSION,
            actual: claim.lean_version,
        });
    }

    let live_source_digest = blaze_blake3::hash(module.source.as_bytes());
    if live_source_digest != module.source_digest
        || claim.claimed_source_digest != live_source_digest
    {
        return Err(ProofVerifyError::SourceDigestMismatch);
    }

    let live_spec_digest = digest_spec_decl(spec);
    if live_spec_digest != module.spec_digest {
        return Err(ProofVerifyError::SpecDigestMismatch);
    }

    let live_cand_digest = digest_spec_expr(candidate);
    if live_cand_digest != module.candidate_digest {
        return Err(ProofVerifyError::CandidateDigestMismatch);
    }

    audit_lean_source(module.source.as_str())?;

    let mut receipt_hasher = Hasher::new();
    receipt_hasher.update(b"blaze-spec-synth-receipt-v1\0");
    receipt_hasher.update(&live_spec_digest);
    receipt_hasher.update(&live_cand_digest);
    receipt_hasher.update(&live_source_digest);
    receipt_hasher.update(claim.lean_version.as_bytes());
    let receipt_digest = receipt_hasher.finalize();

    let byte_len = u32::try_from(module.source.len()).unwrap_or(u32::MAX);
    Ok(VerifiedProofReceipt {
        receipt_digest,
        lean_source_digest: live_source_digest,
        line_count: module.source.line_count(),
        byte_len,
    })
}
