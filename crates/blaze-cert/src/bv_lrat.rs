//! Native fixed-width Bitvector CDCL + LRAT proof-carrying verification kernel.
//!
//! # Architecture (Zero TCB Expansion)
//! 1. **Tiny Independent LRAT/RUP Checker ([`verify_lrat_text`]):** zero search, zero heuristics,
//!    strict DIMACS CNF + LRAT parser and linear Reverse Unit Propagation (RUP) verifier.
//! 2. **Exact 2's-Complement Bit-Blaster:** AIG / Tseitin CNF lowering for `1..=64`-bit
//!    bitvectors with algebraic simplification, structural gate CSE, shared restoring `UDiv`/`URem`,
//!    and fast paths for power-of-2 multiply/divide/remainder and constant shifts.
//! 3. **Proof-Producing CDCL SAT Solver:** 2-watched-literal BCP with blocker literals, VSIDS
//!    binary max-heap, phase saving, 1-UIP conflict analysis with iterative clause minimization,
//!    Luby restarts, and unified topological LRAT hint generation.
//! 4. **Self-Check Gate (Rule 74):** before [`prove_bv`] returns [`BvVerdict::Proved`], it runs
//!    [`verify_lrat_text`] on the emitted CNF + LRAT text.

use blaze_int::{Int, idx, len32};
use blaze_own::cap::{String, Vec};
use blaze_own::Alloc;

use crate::guarded::{Guarded, format_scratch, guard};

// =================================================================================================
// Public Bitvector IR & Builder API
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BvId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PredId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvBinOp {
    Add,
    Sub,
    Mul,
    UDiv,
    URem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    LShr,
    AShr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvUnOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvCmp {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvTerm {
    Var { idx: u32, width: u8 },
    Const { val: u64, width: u8 },
    BinOp { op: BvBinOp, lhs: BvId, rhs: BvId, width: u8 },
    UnOp { op: BvUnOp, inner: BvId, width: u8 },
    Ite { cond: PredId, then_v: BvId, else_v: BvId, width: u8 },
    ZExt { inner: BvId, to_width: u8 },
    SExt { inner: BvId, to_width: u8 },
    Trunc { inner: BvId, to_width: u8 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvPred {
    BoolVar(u32),
    Const(bool),
    Not(PredId),
    And(PredId, PredId),
    Or(PredId, PredId),
    Xor(PredId, PredId),
    Implies(PredId, PredId),
    Iff(PredId, PredId),
    Cmp { op: BvCmp, lhs: BvId, rhs: BvId },
}

/// References must point to existing nodes. Construction errors, including
/// expressions deeper than 128 nodes, cause `prove_bv` to refuse the builder.
pub struct BvBuilder<'a> {
    alloc: Alloc<'a>,
    names: Guarded<'a, String>,
    bv_var_names: Guarded<'a, Vec<core::ops::Range<usize>>>,
    bv_var_widths: Guarded<'a, Vec<u8>>,
    bool_var_names: Guarded<'a, Vec<core::ops::Range<usize>>>,
    // Only backward edges are admitted. Store depth with each node so both
    // concrete evaluation and recursive bit-blasting have bounded stacks.
    terms: Guarded<'a, Vec<(BvTerm, u8)>>,
    preds: Guarded<'a, Vec<(BvPred, u8)>>,
    invalid: Option<&'static str>,
    assumes: Guarded<'a, Vec<PredId>>,
    goal: Option<PredId>,
}

impl<'a> BvBuilder<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            names: guard(String::new(), alloc),
            bv_var_names: guard(Vec::new(), alloc),
            bv_var_widths: guard(Vec::new(), alloc),
            bool_var_names: guard(Vec::new(), alloc),
            terms: guard(Vec::new(), alloc),
            preds: guard(Vec::new(), alloc),
            invalid: None,
            assumes: guard(Vec::new(), alloc),
            goal: None,
        }
    }

    pub fn add_bv_var(&mut self, name: &str, width: u8) -> BvId {
        if self.terms.len() >= idx(u32::MAX) {
            return self.invalid_term();
        }
        with alloc = self.alloc {
            let var_idx = count32(self.bv_var_names.len());
            let start = self.names.len();
            self.names.get_mut().push_str(name);
            self.bv_var_names.get_mut().push(start..self.names.len());
            self.bv_var_widths.get_mut().push(width);
            self.push_term(BvTerm::Var { idx: var_idx, width })
        }
    }

    pub fn add_bool_var(&mut self, name: &str) -> PredId {
        if self.preds.len() >= idx(u32::MAX) {
            self.invalid.get_or_insert("boolean variable ID limit exceeded");
            return self.invalid_pred();
        }
        with alloc = self.alloc {
            let var_idx = count32(self.bool_var_names.len());
            let start = self.names.len();
            self.names.get_mut().push_str(name);
            self.bool_var_names.get_mut().push(start..self.names.len());
            self.push_pred(BvPred::BoolVar(var_idx))
        }
    }

    pub fn bv_const(&mut self, val: u64, width: u8) -> BvId {
        let masked = val & width_mask(width);
        self.push_term(BvTerm::Const { val: masked, width })
    }

    pub fn bv_bin(&mut self, op: BvBinOp, lhs: BvId, rhs: BvId) -> BvId {
        let width = self.term_width(lhs);
        self.push_term(BvTerm::BinOp { op, lhs, rhs, width })
    }

    pub fn bv_un(&mut self, op: BvUnOp, inner: BvId) -> BvId {
        let width = self.term_width(inner);
        self.push_term(BvTerm::UnOp { op, inner, width })
    }

    pub fn bv_ite(&mut self, cond: PredId, then_v: BvId, else_v: BvId) -> BvId {
        let width = self.term_width(then_v);
        self.push_term(BvTerm::Ite { cond, then_v, else_v, width })
    }

    pub fn bv_zext(&mut self, inner: BvId, to_width: u8) -> BvId {
        self.push_term(BvTerm::ZExt { inner, to_width })
    }

    pub fn bv_sext(&mut self, inner: BvId, to_width: u8) -> BvId {
        self.push_term(BvTerm::SExt { inner, to_width })
    }

    pub fn bv_trunc(&mut self, inner: BvId, to_width: u8) -> BvId {
        self.push_term(BvTerm::Trunc { inner, to_width })
    }

    pub fn pred_const(&mut self, v: bool) -> PredId {
        self.push_pred(BvPred::Const(v))
    }

    pub fn pred_not(&mut self, p: PredId) -> PredId {
        self.push_pred(BvPred::Not(p))
    }

    pub fn pred_and(&mut self, a: PredId, b: PredId) -> PredId {
        self.push_pred(BvPred::And(a, b))
    }

    pub fn pred_or(&mut self, a: PredId, b: PredId) -> PredId {
        self.push_pred(BvPred::Or(a, b))
    }

    pub fn pred_xor(&mut self, a: PredId, b: PredId) -> PredId {
        self.push_pred(BvPred::Xor(a, b))
    }

    pub fn pred_implies(&mut self, a: PredId, b: PredId) -> PredId {
        self.push_pred(BvPred::Implies(a, b))
    }

    pub fn pred_iff(&mut self, a: PredId, b: PredId) -> PredId {
        self.push_pred(BvPred::Iff(a, b))
    }

    pub fn cmp(&mut self, op: BvCmp, lhs: BvId, rhs: BvId) -> PredId {
        self.push_pred(BvPred::Cmp { op, lhs, rhs })
    }

    pub fn add_assume(&mut self, p: PredId) {
        // A future predicate must never retroactively become an assumption.
        if idx(p.0) >= self.preds.len() {
            self.invalid.get_or_insert("invalid assumption predicate ID");
            return;
        }
        with alloc = self.alloc {
            self.assumes.get_mut().push(p);
        }
    }

    pub fn set_goal(&mut self, p: PredId) {
        self.goal = (idx(p.0) < self.preds.len()).then_some(p);
    }

    pub fn term_width(&self, id: BvId) -> u8 {
        let Some(&(term, _)) = self.terms.as_slice().get(idx(id.0)) else { return 0 };
        match term {
            BvTerm::Var { width, .. }
            | BvTerm::Const { width, .. }
            | BvTerm::BinOp { width, .. }
            | BvTerm::UnOp { width, .. }
            | BvTerm::Ite { width, .. } => width,
            BvTerm::ZExt { to_width, .. }
            | BvTerm::SExt { to_width, .. }
            | BvTerm::Trunc { to_width, .. } => to_width,
        }
    }

    pub fn num_bv_vars(&self) -> u32 {
        count32(self.bv_var_names.len())
    }

    pub fn num_bool_vars(&self) -> u32 {
        count32(self.bool_var_names.len())
    }

    pub fn eval_term(&self, id: BvId, bv_env: &[u64], bool_env: &[bool]) -> u64 {
        let Some(&(term, _)) = self.terms.as_slice().get(idx(id.0)) else { return 0 };
        match term {
            BvTerm::Var { idx: v, width } => bv_env.get(idx(v)).copied().unwrap_or(0) & width_mask(width),
            BvTerm::Const { val, width } => val & width_mask(width),
            BvTerm::BinOp { op, lhs, rhs, width } => eval_bin_bv::<true>(
                op, self.eval_term(lhs, bv_env, bool_env), self.eval_term(rhs, bv_env, bool_env), width,
            ),
            BvTerm::UnOp { op, inner, width } => {
                eval_un_bv(op, self.eval_term(inner, bv_env, bool_env), width)
            }
            BvTerm::Ite { cond, then_v, else_v, width } => {
                let mask = width_mask(width);
                if self.eval_pred(cond, bv_env, bool_env) {
                    self.eval_term(then_v, bv_env, bool_env) & mask
                } else {
                    self.eval_term(else_v, bv_env, bool_env) & mask
                }
            }
            BvTerm::ZExt { inner, to_width } => {
                let in_w = self.term_width(inner);
                let a = self.eval_term(inner, bv_env, bool_env) & width_mask(in_w);
                a & width_mask(to_width)
            }
            BvTerm::SExt { inner, to_width } => {
                let in_w = self.term_width(inner);
                let a = self.eval_term(inner, bv_env, bool_env) & width_mask(in_w);
                u64::from_ne_bytes(sign_extend_u64(a, in_w).to_ne_bytes()) & width_mask(to_width)
            }
            BvTerm::Trunc { inner, to_width } => {
                self.eval_term(inner, bv_env, bool_env) & width_mask(to_width)
            }
        }
    }

    pub fn eval_pred(&self, id: PredId, bv_env: &[u64], bool_env: &[bool]) -> bool {
        // A missing assignment must not become true under negation or equality.
        if self.invalid.is_some() || bv_env.len() < self.bv_var_names.len()
            || bool_env.len() < self.bool_var_names.len()
        {
            return false;
        }
        let Some(&(pred, _)) = self.preds.as_slice().get(idx(id.0)) else { return false };
        match pred {
            BvPred::BoolVar(v) => bool_env.get(idx(v)).copied().unwrap_or(false),
            BvPred::Const(c) => c,
            BvPred::Not(p) => !self.eval_pred(p, bv_env, bool_env),
            BvPred::And(a, b) => {
                self.eval_pred(a, bv_env, bool_env) && self.eval_pred(b, bv_env, bool_env)
            }
            BvPred::Or(a, b) => {
                self.eval_pred(a, bv_env, bool_env) || self.eval_pred(b, bv_env, bool_env)
            }
            BvPred::Xor(a, b) => {
                self.eval_pred(a, bv_env, bool_env) ^ self.eval_pred(b, bv_env, bool_env)
            }
            BvPred::Implies(a, b) => {
                !self.eval_pred(a, bv_env, bool_env) || self.eval_pred(b, bv_env, bool_env)
            }
            BvPred::Iff(a, b) => {
                self.eval_pred(a, bv_env, bool_env) == self.eval_pred(b, bv_env, bool_env)
            }
            BvPred::Cmp { op, lhs, rhs } => {
                let width = self.term_width(lhs);
                let a = self.eval_term(lhs, bv_env, bool_env);
                let b = self.eval_term(rhs, bv_env, bool_env);
                eval_cmp_bv(op, a, b, width)
            }
        }
    }

    pub(crate) fn invalid_term(&mut self) -> BvId {
        self.invalid.get_or_insert("invalid bitvector term");
        BvId(u32::MAX)
    }

    pub(crate) fn invalid_pred(&mut self) -> PredId {
        self.invalid.get_or_insert("invalid bitvector predicate");
        PredId(u32::MAX)
    }

    fn term_depth(&self, id: BvId) -> u8 {
        self.terms.as_slice().get(idx(id.0)).map_or(u8::MAX, |node| node.1)
    }

    fn pred_depth(&self, id: PredId) -> u8 {
        self.preds.as_slice().get(idx(id.0)).map_or(u8::MAX, |node| node.1)
    }

    fn push_term(&mut self, term: BvTerm) -> BvId {
        let depth = match term {
            BvTerm::Var { .. } | BvTerm::Const { .. } => 0,
            BvTerm::BinOp { lhs, rhs, .. } => self.term_depth(lhs).max(self.term_depth(rhs)),
            BvTerm::Ite { cond, then_v, else_v, .. } => {
                self.pred_depth(cond).max(self.term_depth(then_v)).max(self.term_depth(else_v))
            }
            BvTerm::UnOp { inner, .. } | BvTerm::ZExt { inner, .. }
            | BvTerm::SExt { inner, .. } | BvTerm::Trunc { inner, .. } => self.term_depth(inner),
        };
        if depth >= 128 || self.terms.len() >= idx(u32::MAX) {
            self.invalid.get_or_insert("invalid term reference or bitvector construction limit exceeded");
            return self.invalid_term();
        }
        with alloc = self.alloc {
            let id = count32(self.terms.len());
            self.terms.get_mut().push((term, depth + 1));
            BvId(id)
        }
    }

    fn push_pred(&mut self, pred: BvPred) -> PredId {
        let depth = match pred {
            BvPred::Const(_) | BvPred::BoolVar(_) => 0,
            BvPred::Not(p) => self.pred_depth(p),
            BvPred::And(a, b) | BvPred::Or(a, b) | BvPred::Xor(a, b)
            | BvPred::Implies(a, b) | BvPred::Iff(a, b) => self.pred_depth(a).max(self.pred_depth(b)),
            BvPred::Cmp { lhs, rhs, .. } => self.term_depth(lhs).max(self.term_depth(rhs)),
        };
        if depth >= 128 || self.preds.len() >= idx(u32::MAX) {
            self.invalid.get_or_insert("invalid predicate reference or bitvector construction limit exceeded");
            return self.invalid_pred();
        }
        with alloc = self.alloc {
            let id = count32(self.preds.len());
            self.preds.get_mut().push((pred, depth + 1));
            PredId(id)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BvOpts {
    pub max_conflicts: u32,
    pub max_vars: u32,
    /// Retained for callers constructing options. Proof replay is mandatory even when false.
    pub verify_fresh: bool,
}

impl BvOpts {
    #[must_use]
    pub const fn default_fast() -> Self {
        Self { max_conflicts: 20_000, max_vars: 250_000, verify_fresh: true }
    }
}

impl Default for BvOpts {
    fn default() -> Self {
        Self::default_fast()
    }
}

/// Telemetry from [`trim_lrat_proof`] (OOPSLA '25 `bv_decide`-style backward-mark LRAT trim).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct LratTrimStats {
    pub original_steps: u32,
    pub trimmed_steps: u32,
}

#[derive(Debug)]
pub struct LratCert<'a> {
    pub num_vars: u32,
    pub num_orig_clauses: u32,
    pub num_proof_steps: u32,
    pub trim_stats: LratTrimStats,
    pub cnf_text: Guarded<'a, String>,
    pub lrat_text: Guarded<'a, String>,
    pub fresh_verified: bool,
    pub conflicts: u32,
}

#[derive(Debug)]
pub struct BvCounterexample<'a> {
    pub bv_values: Guarded<'a, Vec<(Guarded<'a, String>, u8, u64)>>,
    pub bool_values: Guarded<'a, Vec<(Guarded<'a, String>, bool)>>,
}

#[derive(Debug)]
pub enum BvVerdict<'a> {
    Proved(LratCert<'a>),
    Refuted(BvCounterexample<'a>),
    BudgetExceeded { conflicts: u32 },
    Refused { reason: Guarded<'a, String> },
}

#[inline]
pub(super) const fn width_mask(width: u8) -> u64 {
    if width >= 64 {
        u64::MAX
    } else if width == 0 {
        0
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
pub(super) const fn sign_extend_u64(val: u64, from_width: u8) -> i64 {
    if from_width == 0 {
        return 0;
    }
    let mask = width_mask(from_width);
    let masked = val & mask;
    if from_width >= 64 {
        return i64::from_ne_bytes(masked.to_ne_bytes());
    }
    let sign_bit = 1u64 << (from_width - 1);
    if (masked & sign_bit) != 0 {
        i64::from_ne_bytes((masked | !mask).to_ne_bytes())
    } else {
        i64::from_ne_bytes(masked.to_ne_bytes())
    }
}

pub(super) fn eval_un_bv(op: BvUnOp, val: u64, width: u8) -> u64 {
    let mask = width_mask(width);
    let v = val & mask;
    match op {
        BvUnOp::Not => (!v) & mask,
        BvUnOp::Neg => v.wrapping_neg() & mask,
    }
}

// Malformed widths must never shift a machine word by 64 or more.
pub(super) fn eval_bin_bv<const BUILDER: bool>(op: BvBinOp, lhs: u64, rhs: u64, width: u8) -> u64 {
    let width = width.min(64);
    let mask = width_mask(width);
    let a = lhs & mask;
    let b = rhs & mask;
    let shift = b.truncate_to::<u32>();
    let oversized = b >= u64::from(width);
    let result = match op {
        BvBinOp::Add => a.wrapping_add(b),
        BvBinOp::Sub => a.wrapping_sub(b),
        BvBinOp::Mul => a.wrapping_mul(b),
        BvBinOp::UDiv => if b == 0 { 0 } else { a / b },
        BvBinOp::URem => if b == 0 { a } else { a % b },
        BvBinOp::BitAnd => a & b,
        BvBinOp::BitOr => a | b,
        BvBinOp::BitXor => a ^ b,
        BvBinOp::Shl | BvBinOp::LShr if oversized => 0,
        BvBinOp::Shl => if BUILDER { a.wrapping_shl(shift) } else { a << shift },
        BvBinOp::LShr => if BUILDER { a.wrapping_shr(shift) } else { a >> shift },
        BvBinOp::AShr => {
            let signed = sign_extend_u64(a, width);
            let negative = if BUILDER {
                width > 0 && ((a >> (width - 1)) & 1) != 0
            } else {
                signed < 0
            };
            if oversized {
                if negative { mask } else { 0 }
            } else {
                u64::from_ne_bytes((signed >> shift).to_ne_bytes())
            }
        }
    };
    result & mask
}

pub(super) fn eval_cmp_bv(cmp: BvCmp, lhs: u64, rhs: u64, width: u8) -> bool {
    let mask = width_mask(width);
    let a = lhs & mask;
    let b = rhs & mask;
    match cmp {
        BvCmp::Eq => a == b,
        BvCmp::Ne => a != b,
        BvCmp::Ult => a < b,
        BvCmp::Ule => a <= b,
        BvCmp::Ugt => a > b,
        BvCmp::Uge => a >= b,
        BvCmp::Slt => sign_extend_u64(a, width) < sign_extend_u64(b, width),
        BvCmp::Sle => sign_extend_u64(a, width) <= sign_extend_u64(b, width),
        BvCmp::Sgt => sign_extend_u64(a, width) > sign_extend_u64(b, width),
        BvCmp::Sge => sign_extend_u64(a, width) >= sign_extend_u64(b, width),
    }
}

// Arena insertion, solver budgets and LRAT pool checks bound these counts.
// Reserve MAX as the invalid ID instead of wrapping to an existing node.
#[inline]
fn count32(len: usize) -> u32 {
    len32(len).unwrap_or(u32::MAX)
}

// =================================================================================================
// === TCB START: Independent LRAT/RUP Checker (Zero Search, Zero Heuristics) ===
// =================================================================================================

// Absolute limits also bound dense allocations across many small ID gaps.
const MAX_LRAT_VARS: u32 = 4_000_000;
const MAX_LRAT_CLAUSES: u32 = 16_000_000;
const MAX_LRAT_MAX_ID: u32 = 16_000_000;

/// Maximum clause ID gap in a single LRAT step (guards against OOM on corrupt inputs).
const MAX_LRAT_ID_GAP: u32 = 1_048_576;

/// Independent trusted LRAT/RUP proof verifier over standard DIMACS CNF and LRAT proof text.
/// Returns `Ok(steps_verified)` iff every addition passes RUP and derives the empty clause `[]`.
pub fn verify_lrat_text<'a>(
    cnf_text: &str,
    lrat_text: &str,
) -> Result<u32, Guarded<'a, String>>
using alloc: Alloc<'a>
{
    let mut num_vars: Option<u32> = None;
    let mut declared_clauses: u32 = 0;
    let mut lit_pool: Guarded<'a, Vec<i32>> = guard(Vec::new(), alloc);
    let mut clauses: Guarded<'a, Vec<Option<(u32, u32)>>> = guard(Vec::new(), alloc);
    clauses.get_mut().push(None); // 1-indexed ClauseIds
    let mut cur_start: u32 = 0;
    let mut in_clause = false;

    for raw_line in cnf_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            if num_vars.is_some() {
                return Err(format_scratch(alloc, format_args!("duplicate DIMACS header")));
            }
            let (nv, nc) = parse_dimacs_header(line)?;
            if nv > MAX_LRAT_VARS || nc > MAX_LRAT_CLAUSES {
                return Err(format_scratch(
                    alloc,
                    format_args!("CNF exceeds checker limits ({nv} variables, {nc} clauses)"),
                ));
            }
            // Even empty clauses require a zero and a separator (except the last).
            let capacity = idx(nc);
            if capacity > cnf_text.len() / 2 + 1 {
                return Err(format_scratch(
                    alloc,
                    format_args!("CNF too short for {nc} clauses"),
                ));
            }
            num_vars = Some(nv);
            declared_clauses = nc;
            clauses.get_mut().reserve(capacity);
            continue;
        }
        let Some(nv) = num_vars else {
            return Err(format_scratch(
                alloc,
                format_args!("CNF literals appeared before `p cnf` header"),
            ));
        };
        for tok in line.split_ascii_whitespace() {
            let lit = parse_i32_tok(Some(tok))?;
            if lit == 0 {
                if clauses.len() > idx(declared_clauses) {
                    return Err(format_scratch(
                        alloc,
                        format_args!("CNF has more than {declared_clauses} clauses"),
                    ));
                }
                let end = len32(lit_pool.len()).map_err(|err| {
                    format_scratch(alloc, format_args!("CNF literal pool exceeds u32: {err}"))
                })?;
                clauses.get_mut().push(Some((cur_start, end - cur_start)));
                cur_start = end;
                in_clause = false;
            } else {
                let var = lit.unsigned_abs();
                if var == 0 || var > nv {
                    return Err(format_scratch(
                        alloc,
                        format_args!("CNF literal {lit} out of range 1..={nv}"),
                    ));
                }
                lit_pool.get_mut().push(lit);
                in_clause = true;
            }
        }
    }
    if in_clause {
        return Err(format_scratch(alloc, format_args!("unterminated clause at end of CNF")));
    }
    let Some(nv) = num_vars else {
        return Err(format_scratch(alloc, format_args!("missing `p cnf` header")));
    };
    let parsed_clauses = count32(clauses.len()) - 1;
    if parsed_clauses != declared_clauses {
        return Err(format_scratch(
            alloc,
            format_args!("CNF declared {declared_clauses} clauses, found {parsed_clauses}"),
        ));
    }
    verify_lrat_unsat(nv, parsed_clauses, lit_pool, clauses, lrat_text)
}

fn verify_lrat_unsat<'a>(
    num_vars: u32,
    num_orig_clauses: u32,
    mut lit_pool: Guarded<'a, Vec<i32>>,
    mut clauses: Guarded<'a, Vec<Option<(u32, u32)>>>,
    lrat_text: &str,
) -> Result<u32, Guarded<'a, String>>
using alloc: Alloc<'a>
{
    if num_vars > MAX_LRAT_VARS {
        return Err(format_scratch(alloc, format_args!("LRAT variable limit exceeded: {num_vars}")));
    }
    let mut vals: Guarded<'a, Vec<i8>> = guard(Vec::from_elem(0i8, idx(num_vars) + 1), alloc);
    let mut trail: Guarded<'a, Vec<u32>> = guard(Vec::new(), alloc);
    let mut step_lits: Guarded<'a, Vec<i32>> = guard(Vec::new(), alloc);
    let mut step_hints: Guarded<'a, Vec<u32>> = guard(Vec::new(), alloc);
    let mut max_id = num_orig_clauses;
    let mut steps_verified: u32 = 0;
    let mut derived_empty = false;

    for raw_line in lrat_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let mut it = line.split_ascii_whitespace();
        let id = parse_u32_tok(it.next())?;
        if id == 0 {
            return Err(format_scratch(alloc, format_args!("LRAT step ID must be positive")));
        }
        if id > MAX_LRAT_MAX_ID {
            return Err(format_scratch(alloc, format_args!("LRAT step ID {id} exceeds limit")));
        }
        let Some(second) = it.next() else {
            return Err(format_scratch(alloc, format_args!("truncated LRAT line for step {id}")));
        };
        if second == "d" {
            let mut saw_zero = false;
            for tok in it.by_ref() {
                let del_id = parse_u32_tok(Some(tok))?;
                if del_id == 0 {
                    saw_zero = true;
                    break;
                }
                if clauses.get_mut().get_mut_at(idx(del_id)).and_then(Option::take).is_none() {
                    return Err(format_scratch(
                        alloc,
                        format_args!("LRAT delete {id}: inactive clause {del_id}"),
                    ));
                }
            }
            if !saw_zero || it.next().is_some() {
                return Err(format_scratch(
                    alloc,
                    format_args!("LRAT delete {id}: malformed terminator"),
                ));
            }
            continue;
        }

        if id <= max_id || id - max_id > MAX_LRAT_ID_GAP {
            return Err(format_scratch(
                alloc,
                format_args!("LRAT clause ID {id} invalid (max {max_id})"),
            ));
        }

        step_lits.get_mut().clear();
        step_hints.get_mut().clear();
        let mut saw_clause_zero = false;
        for tok in core::iter::once(second).chain(it.by_ref()) {
            let lit = parse_i32_tok(Some(tok))?;
            if lit == 0 {
                saw_clause_zero = true;
                break;
            }
            let var = lit.unsigned_abs();
            if var == 0 || var > num_vars {
                return Err(format_scratch(alloc, format_args!("LRAT literal {lit} out of range")));
            }
            step_lits.get_mut().push(lit);
        }
        if !saw_clause_zero {
            return Err(format_scratch(
                alloc,
                format_args!("LRAT step {id} missing clause terminator 0"),
            ));
        }

        let mut saw_hint_zero = false;
        for tok in it.by_ref() {
            let h = parse_i32_tok(Some(tok))?;
            if h == 0 {
                saw_hint_zero = true;
                break;
            }
            if h < 0 {
                return Err(format_scratch(
                    alloc,
                    format_args!("LRAT step {id}: RAT hint {h} unsupported"),
                ));
            }
            step_hints.get_mut().push(h.unsigned_abs());
        }
        if !saw_hint_zero || it.next().is_some() {
            return Err(format_scratch(alloc, format_args!("LRAT step {id}: malformed hint list")));
        }

        // RUP check: assume every literal in `step_lits` is FALSE and verify conflict via hints.
        let bad_var = || format_scratch(alloc, format_args!("LRAT step {id}: invalid variable slot"));
        for &lit in step_lits.as_slice() {
            let v = tcb_lit_val(vals.as_slice(), lit).ok_or_else(bad_var)?;
            if v == 1 {
                return Err(format_scratch(
                    alloc,
                    format_args!("LRAT step {id}: tautological literal pair"),
                ));
            }
            if v == 0 {
                tcb_assign(vals.get_mut(), trail.get_mut(), -lit).ok_or_else(bad_var)?;
            }
        }

        let mut conflict = false;
        for &hint_id in step_hints.as_slice() {
            if conflict {
                return Err(format_scratch(
                    alloc,
                    format_args!("LRAT step {id}: extra hint after conflict"),
                ));
            }
            let Some(&Some((start, len))) = clauses.as_slice().get(idx(hint_id))
            else {
                return Err(format_scratch(
                    alloc,
                    format_args!("LRAT step {id}: missing hint clause {hint_id}"),
                ));
            };
            let mut unit_lit: i32 = 0;
            let mut unassigned: u32 = 0;
            let Some(hint) = start.checked_add(len)
                .and_then(|end| lit_pool.as_slice().get(idx(start)..idx(end)))
            else {
                return Err(format_scratch(
                    alloc,
                    format_args!("LRAT step {id}: invalid literal range for hint {hint_id}"),
                ));
            };
            for &hlit in hint {
                let v = tcb_lit_val(vals.as_slice(), hlit).ok_or_else(bad_var)?;
                if v == 1 {
                    return Err(format_scratch(
                        alloc,
                        format_args!("LRAT step {id}: satisfied hint {hint_id}"),
                    ));
                }
                if v == 0 {
                    if unassigned == 0 {
                        unit_lit = hlit;
                        unassigned = 1;
                    } else if hlit != unit_lit {
                        return Err(format_scratch(
                            alloc,
                            format_args!("LRAT step {id}: non-unit hint {hint_id}"),
                        ));
                    }
                }
            }
            if unassigned == 0 {
                conflict = true;
            } else {
                tcb_assign(vals.get_mut(), trail.get_mut(), unit_lit).ok_or_else(bad_var)?;
            }
        }
        tcb_undo(vals.get_mut(), trail.get_mut()).ok_or_else(bad_var)?;
        if !conflict {
            return Err(format_scratch(
                alloc,
                format_args!("LRAT step {id}: RUP did not reach conflict"),
            ));
        }

        let start = len32(lit_pool.len()).map_err(|err| {
            format_scratch(alloc, format_args!("LRAT step {id}: literal pool exceeds u32: {err}"))
        })?;
        let len = len32(step_lits.len()).map_err(|err| {
            format_scratch(alloc, format_args!("LRAT step {id}: clause length exceeds u32: {err}"))
        })?;
        if start.checked_add(len).is_none() {
            return Err(format_scratch(
                alloc,
                format_args!("LRAT step {id}: literal pool offset overflow"),
            ));
        }
        while clauses.len() <= idx(id) {
            clauses.get_mut().push(None);
        }
        for &lit in step_lits.as_slice() {
            lit_pool.get_mut().push(lit);
        }
        *clauses.get_mut().get_mut_at(idx(id)).ok_or_else(|| {
            format_scratch(alloc, format_args!("LRAT step {id}: invalid clause slot"))
        })? = Some((start, len));
        max_id = id;
        steps_verified += 1;
        if step_lits.is_empty() {
            derived_empty = true;
        }
    }

    if !derived_empty {
        return Err(format_scratch(
            alloc,
            format_args!("LRAT proof did not derive the empty clause"),
        ));
    }
    Ok(steps_verified)
}

#[inline]
fn tcb_lit_val(vals: &[i8], lit: i32) -> Option<i8> {
    let v = *vals.get(idx(lit.unsigned_abs()))?;
    Some(if lit > 0 { v } else { -v })
}

#[inline]
fn tcb_assign(vals: &mut [i8], trail: &mut Vec<u32>, lit: i32) -> Option<()> using alloc: Alloc<'_> {
    let var = lit.unsigned_abs();
    *vals.get_mut(idx(var))? = if lit > 0 { 1 } else { -1 };
    trail.push(var);
    Some(())
}

#[inline]
fn tcb_undo(vals: &mut [i8], trail: &mut Vec<u32>) -> Option<()> {
    for &var in trail.as_slice() {
        *vals.get_mut(idx(var))? = 0;
    }
    trail.clear();
    Some(())
}

fn parse_dimacs_header<'a>(line: &str) -> Result<(u32, u32), Guarded<'a, String>>
using alloc: Alloc<'a>
{
    let mut it = line.split_ascii_whitespace();
    let (p_tok, cnf_tok, v_tok, c_tok) = (it.next(), it.next(), it.next(), it.next());
    if p_tok != Some("p") || cnf_tok != Some("cnf") || it.next().is_some() {
        return Err(format_scratch(alloc, format_args!("malformed DIMACS header: {line}")));
    }
    let nv = parse_u32_tok(v_tok)?;
    let nc = parse_u32_tok(c_tok)?;
    Ok((nv, nc))
}

fn parse_u32_tok<'a>(tok: Option<&str>) -> Result<u32, Guarded<'a, String>>
using alloc: Alloc<'a>
{
    match tok {
        Some(s) => s.parse::<u32>().map_err(|err| format_scratch(alloc, format_args!("invalid u32 `{s}`: {err}"))),
        None => Err(format_scratch(alloc, format_args!("unexpected end of line expecting u32"))),
    }
}

fn parse_i32_tok<'a>(tok: Option<&str>) -> Result<i32, Guarded<'a, String>>
using alloc: Alloc<'a>
{
    match tok {
        Some(s) => s.parse::<i32>().map_err(|err| format_scratch(alloc, format_args!("invalid i32 `{s}`: {err}"))),
        None => Err(format_scratch(alloc, format_args!("unexpected end of line expecting i32"))),
    }
}

// =================================================================================================
// === TCB END ===
// =================================================================================================

// =================================================================================================
// Untrusted Backward-Mark LRAT Proof Trimming (OOPSLA '25 `bv_decide` / `lrat-trim`, Zero TCB)
// =================================================================================================

#[derive(Clone, Copy)]
struct ParsedLratStep {
    orig_id: u32,
    lit_start: u32,
    lit_len: u32,
    hint_start: u32,
    hint_len: u32,
}

/// Parses `num_orig_clauses` from a DIMACS CNF header (`p cnf <num_vars> <num_clauses>`).
fn parse_dimacs_clause_count<'a>(cnf_text: &str) -> Result<u32, Guarded<'a, String>>
using alloc: Alloc<'a>
{
    for raw_line in cnf_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            return parse_dimacs_header(line).map(|(_, clauses)| clauses);
        }
        return Err(format_scratch(alloc, format_args!("CNF literals appeared before `p cnf` header")));
    }
    Err(format_scratch(alloc, format_args!("missing `p cnf` header")))
}

/// Untrusted OOPSLA '25 (`bv_decide`-style) backward-mark LRAT proof trimmer.
///
/// Starting from the first empty-clause derivation step `[]`, walks LRAT hint dependencies
/// backward to mark the exact reachable clause DAG, drops all unused derived clauses, deletion
/// lines, and post-empty trailing steps, and compacts surviving clause IDs into a dense sequential
/// range `num_orig_clauses + 1 ..= num_orig_clauses + trimmed_steps` (remapping every derived hint
/// ID while preserving exact RUP propagation order).
///
/// Completely outside the TCB: the unmodified [`verify_lrat_text`] checker validates the trimmed
/// proof identically with zero TCB expansion.
/// The caller must discard any emitted prefix if trimming fails.
pub fn trim_lrat_proof<'a>(
    num_orig_clauses: u32,
    lrat_text: &str,
    mut push: impl FnMut(char),
) -> Result<LratTrimStats, Guarded<'a, String>>
using alloc: Alloc<'a>
{
    let mut lit_pool: Guarded<'a, Vec<i32>> = guard(Vec::new(), alloc);
    let mut hint_pool: Guarded<'a, Vec<u32>> = guard(Vec::new(), alloc);
    let mut steps: Guarded<'a, Vec<ParsedLratStep>> = guard(Vec::new(), alloc);
    let mut max_id = num_orig_clauses;
    let mut first_empty_step: Option<usize> = None;

    for raw_line in lrat_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let mut it = line.split_ascii_whitespace();
        let id = parse_u32_tok(it.next())?;
        if id == 0 {
            return Err(format_scratch(
                alloc,
                format_args!("trim_lrat_proof: LRAT step ID must be positive"),
            ));
        }
        let Some(second) = it.next() else {
            return Err(format_scratch(
                alloc,
                format_args!("trim_lrat_proof: truncated LRAT line for step {id}"),
            ));
        };
        if second == "d" {
            let mut saw_zero = false;
            for tok in it.by_ref() {
                let del_id = parse_u32_tok(Some(tok))?;
                if del_id == 0 {
                    saw_zero = true;
                    break;
                }
            }
            if !saw_zero || it.next().is_some() {
                return Err(format_scratch(
                    alloc,
                    format_args!("trim_lrat_proof: LRAT delete {id}: malformed terminator"),
                ));
            }
            continue;
        }

        if id > MAX_LRAT_MAX_ID || id <= max_id || id - max_id > MAX_LRAT_ID_GAP {
            return Err(format_scratch(
                alloc,
                format_args!("trim_lrat_proof: LRAT clause ID {id} invalid (max {max_id})"),
            ));
        }

        let lit_start = count32(lit_pool.len());
        let mut saw_clause_zero = false;
        for tok in core::iter::once(second).chain(it.by_ref()) {
            let lit = parse_i32_tok(Some(tok))?;
            if lit == 0 {
                saw_clause_zero = true;
                break;
            }
            lit_pool.get_mut().push(lit);
        }
        if !saw_clause_zero {
            return Err(format_scratch(
                alloc,
                format_args!("trim_lrat_proof: LRAT step {id} missing clause terminator 0"),
            ));
        }
        let lit_end = len32(lit_pool.len()).map_err(|err| {
            format_scratch(alloc, format_args!("trim_lrat_proof: LRAT step {id}: literal pool exceeds u32: {err}"))
        })?;
        let lit_len = lit_end - lit_start;

        let hint_start = count32(hint_pool.len());
        let mut saw_hint_zero = false;
        for tok in it.by_ref() {
            let h = parse_i32_tok(Some(tok))?;
            if h == 0 {
                saw_hint_zero = true;
                break;
            }
            if h < 0 {
                return Err(format_scratch(
                    alloc,
                    format_args!("trim_lrat_proof: LRAT step {id}: RAT hint {h} unsupported"),
                ));
            }
            hint_pool.get_mut().push(h.unsigned_abs());
        }
        if !saw_hint_zero || it.next().is_some() {
            return Err(format_scratch(
                alloc,
                format_args!("trim_lrat_proof: LRAT step {id}: malformed hint list"),
            ));
        }
        let hint_end = len32(hint_pool.len()).map_err(|err| {
            format_scratch(alloc, format_args!("trim_lrat_proof: LRAT step {id}: hint pool exceeds u32: {err}"))
        })?;
        let hint_len = hint_end - hint_start;

        let step_idx = steps.len();
        steps.get_mut().push(ParsedLratStep { orig_id: id, lit_start, lit_len, hint_start, hint_len });
        max_id = id;
        if lit_len == 0 && first_empty_step.is_none() {
            first_empty_step = Some(step_idx);
        }
    }

    let original_steps = count32(steps.len());
    let Some(empty_idx) = first_empty_step else {
        return Err(format_scratch(
            alloc,
            format_args!("trim_lrat_proof: LRAT proof did not derive the empty clause"),
        ));
    };

    // Backward-mark reachable derived clauses starting from the first empty-clause derivation.
    let mut used: Guarded<'a, Vec<bool>> = guard(Vec::from_elem(false, empty_idx + 1), alloc);
    let mut work: Guarded<'a, Vec<usize>> = guard(Vec::new(), alloc);
    if let Some(slot) = used.get_mut().get_mut_at(empty_idx) {
        *slot = true;
    }
    work.get_mut().push(empty_idx);

    while let Some(si) = work.get_mut().pop() {
        let Some(&step) = steps.as_slice().get(si) else {
            return Err(Guarded::from_str("trim_lrat_proof: step index out of bounds"));
        };
        let h_start = idx(step.hint_start);
        let h_end = h_start + idx(step.hint_len);
        let Some(hints) = hint_pool.as_slice().get(h_start..h_end) else {
            return Err(Guarded::from_str("trim_lrat_proof: hint slice out of bounds"));
        };
        let prefix = steps.as_slice().get(..si).unwrap_or(&[]);
        for &h in hints {
            if h <= num_orig_clauses {
                continue;
            }
            let Ok(dep_idx) = prefix.binary_search_by_key(&h, |s| s.orig_id) else {
                return Err(format_scratch(
                    alloc,
                    format_args!("trim_lrat_proof: step {} references missing or non-preceding hint clause {h}", step.orig_id),
                ));
            };
            if let Some(slot) = used.get_mut().get_mut_at(dep_idx) {
                if !*slot {
                    *slot = true;
                    work.get_mut().push(dep_idx);
                }
            }
        }
    }

    // Assign dense sequential clause IDs starting at `num_orig_clauses + 1`.
    let mut new_ids: Guarded<'a, Vec<u32>> = guard(Vec::from_elem(0u32, empty_idx + 1), alloc);
    let mut next_id = num_orig_clauses;
    let mut trimmed_steps: u32 = 0;
    for (&is_used, id_slot) in used.iter().zip(new_ids.get_mut().iter_mut()) {
        if is_used {
            let Some(assigned) = next_id.checked_add(1) else {
                return Err(format_scratch(
                    alloc,
                    format_args!("trim_lrat_proof: LRAT clause ID overflow"),
                ));
            };
            next_id = assigned;
            *id_slot = assigned;
            trimmed_steps += 1;
        }
    }

    for (si, ((&is_used, &new_id), &step)) in
        used.iter().zip(new_ids.iter()).zip(steps.iter()).enumerate()
    {
        if !is_used {
            continue;
        }
        push_u32(&mut push, new_id);
        push(' ');
        let l_start = idx(step.lit_start);
        let l_end = l_start + idx(step.lit_len);
        let Some(lits) = lit_pool.as_slice().get(l_start..l_end) else {
            return Err(Guarded::from_str("trim_lrat_proof: literal slice out of bounds"));
        };
        for &lit in lits {
            push_i32(&mut push, lit);
            push(' ');
        }
        push('0');
        push(' ');
        let h_start = idx(step.hint_start);
        let h_end = h_start + idx(step.hint_len);
        let Some(hints) = hint_pool.as_slice().get(h_start..h_end) else {
            return Err(Guarded::from_str("trim_lrat_proof: hint slice out of bounds"));
        };
        let prefix = steps.as_slice().get(..si).unwrap_or(&[]);
        for &h in hints {
            let mapped = if h <= num_orig_clauses {
                h
            } else {
                let Ok(dep_idx) = prefix.binary_search_by_key(&h, |s| s.orig_id) else {
                    return Err(Guarded::from_str("trim_lrat_proof: marked derived hint must precede step"));
                };
                let Some(&mapped_id) = new_ids.as_slice().get(dep_idx) else {
                    return Err(Guarded::from_str("trim_lrat_proof: mapped hint index out of bounds"));
                };
                mapped_id
            };
            push_u32(&mut push, mapped);
            push(' ');
        }
        push('0');
        push('\n');
    }

    Ok(LratTrimStats { original_steps, trimmed_steps })
}

/// Convenience wrapper around [`trim_lrat_proof`] that reads `num_orig_clauses` directly from
/// `cnf_text`'s DIMACS `p cnf` header.
pub fn trim_lrat_for_cnf<'a>(
    cnf_text: &str,
    lrat_text: &str,
    push: impl FnMut(char),
) -> Result<LratTrimStats, Guarded<'a, String>>
using alloc: Alloc<'a>
{
    let num_orig_clauses = parse_dimacs_clause_count(cnf_text)?;
    trim_lrat_proof(num_orig_clauses, lrat_text, push)
}

// =================================================================================================
// Internal Literals, Wires & Compact Formatting
// =================================================================================================

/// Internal SAT literal: `var = raw >> 1`, `is_neg = (raw & 1) != 0`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Lit(u32);

impl Lit {
    #[inline]
    const fn pos(var: u32) -> Self {
        Self(var << 1)
    }

    #[inline]
    const fn neg(var: u32) -> Self {
        Self((var << 1) | 1)
    }

    #[inline]
    const fn var(self) -> u32 {
        self.0 >> 1
    }

    #[inline]
    const fn is_neg(self) -> bool {
        (self.0 & 1) != 0
    }

    #[inline]
    const fn not(self) -> Self {
        Self(self.0 ^ 1)
    }

    #[inline]
    const fn to_dimacs(self) -> i32 {
        let v = i32::from_ne_bytes((self.var() + 1).to_ne_bytes());
        if self.is_neg() { -v } else { v }
    }
}

/// Bit-blaster wire: either constant `TRUE`/`FALSE` or an active SAT literal.
/// Encoding guarantees `Wire::not` is a branchless `^ 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Wire(u32);

impl Wire {
    const TRUE: Self = Self(u32::MAX - 1);
    const FALSE: Self = Self(u32::MAX);

    #[inline]
    const fn from_bool(b: bool) -> Self {
        if b { Self::TRUE } else { Self::FALSE }
    }

    #[inline]
    const fn from_lit(lit: Lit) -> Self {
        Self(lit.0)
    }

    #[inline]
    const fn as_const(self) -> Option<bool> {
        if self.0 == Self::TRUE.0 {
            Some(true)
        } else if self.0 == Self::FALSE.0 {
            Some(false)
        } else {
            None
        }
    }

    #[inline]
    fn model_value(self, model: &[bool]) -> Option<bool> {
        match self.as_const() {
            Some(value) => Some(value),
            None => {
                let lit = Lit(self.0);
                Some(*model.get(idx(lit.var()))? ^ lit.is_neg())
            }
        }
    }

    #[inline]
    const fn not(self) -> Self {
        Self(self.0 ^ 1)
    }
}

/// Stack-allocated fixed-width bitvector of up to 64 wires (zero heap allocation per term).
#[derive(Clone, Copy)]
struct BitVec {
    bits: [Wire; 64],
    width: u8,
}

impl BitVec {
    #[inline]
    const fn zero(width: u8) -> Self {
        Self { bits: [Wire::FALSE; 64], width }
    }

    #[inline]
    fn from_const(val: u64, width: u8) -> Self {
        let mut out = Self::zero(width);
        let w = usize::from(width);
        for (i, bit) in out.bits.iter_mut().take(w).enumerate() {
            *bit = Wire::from_bool(((val >> i) & 1) != 0);
        }
        out
    }

    #[inline]
    fn as_const(&self) -> Option<u64> {
        let mut val = 0u64;
        let w = usize::from(self.width);
        for (i, bit) in self.bits.iter().take(w).enumerate() {
            match bit.as_const() {
                Some(true) => val |= 1u64 << i,
                Some(false) => {}
                None => return None,
            }
        }
        Some(val)
    }
}

fn push_u32(mut push: impl FnMut(char), mut n: u32) {
    if n == 0 {
        push('0');
        return;
    }
    let mut buf = [0u8; 10];
    for digit in &mut buf {
        *digit = b'0' + (n % 10).truncate_to::<u8>();
        n /= 10;
        if n == 0 {
            break;
        }
    }
    for &digit in buf.iter().rev().skip_while(|&&d| d == 0) {
        push(char::from(digit));
    }
}

fn push_i32(mut push: impl FnMut(char), n: i32) {
    if n < 0 {
        push('-');
    }
    push_u32(push, n.unsigned_abs());
}

// =================================================================================================
// Structural Gate CSE Table (Open-Addressed Hash Table, Zero External Deps)
// =================================================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
struct GateKey {
    tag: u8,
    a: u32,
    b: u32,
    c: u32,
}

impl GateKey {
    const EMPTY: Self = Self { tag: 0, a: 0, b: 0, c: 0 };

    #[inline]
    fn hash(self) -> usize {
        let mut h = u64::from(self.tag).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h ^= u64::from(self.a).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        h = h.rotate_left(27).wrapping_mul(0x94D0_49BB_1331_11EB);
        h ^= u64::from(self.b).wrapping_mul(0xD6E8_FEB8_6659_FD93);
        h = h.rotate_left(31).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h ^= u64::from(self.c);
        h ^= h >> 33;
        h = h.wrapping_mul(0xFF51_AFD7_ED55_8CCD);
        h ^= h >> 33;
        idx(h.truncate_to::<u32>())
    }
}

struct GateTable<'a> {
    alloc: Alloc<'a>,
    entries: Guarded<'a, Vec<(GateKey, Lit)>>,
    len: usize,
}

impl<'a> GateTable<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        with alloc = alloc {
            let cap = 1024usize;
            Self {
                alloc,
                entries: guard(Vec::from_elem((GateKey::EMPTY, Lit(0)), cap), alloc),
                len: 0,
            }
        }
    }

    fn get(&self, key: GateKey) -> Option<Lit> {
        let mask = self.entries.len().checked_sub(1)?;
        let mut slot = key.hash() & mask;
        loop {
            let &(existing, val) = self.entries.as_slice().get(slot)?;
            if existing.tag == 0 {
                return None;
            }
            if existing == key {
                return Some(val);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, key: GateKey, val: Lit) -> Option<()> {
        if self.len >= idx(MAX_LRAT_VARS) {
            return None;
        }
        if (self.len + 1) * 10 >= self.entries.len() * 7 {
            self.grow()?;
        }
        let entry = Self::slot(self.entries.get_mut().as_mut_slice(), key)?;
        if entry.0.tag == 0 {
            self.len += 1;
        }
        *entry = (key, val);
        Some(())
    }

    fn slot(entries: &mut [(GateKey, Lit)], key: GateKey) -> Option<&mut (GateKey, Lit)> {
        let mask = entries.len().checked_sub(1)?;
        let mut slot = key.hash() & mask;
        loop {
            let existing = entries.get(slot)?.0;
            if existing.tag == 0 || existing == key {
                return entries.get_mut(slot);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow(&mut self) -> Option<()> {
        with alloc = self.alloc {
            let cap = self.entries.len().checked_mul(2)?;
            let mut entries = guard(Vec::from_elem((GateKey::EMPTY, Lit(0)), cap), self.alloc);
            for &(key, val) in self.entries.as_slice() {
                if key.tag != 0 {
                    *Self::slot(entries.get_mut().as_mut_slice(), key)? = (key, val);
                }
            }
            self.entries = entries;
            Some(())
        }
    }
}

// =================================================================================================
// Exact 2's-Complement Bit-Blaster (AIG / Tseitin CNF)
// =================================================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shift {
    Shl,
    LShr,
    AShr,
}

struct BitBlaster<'a> {
    alloc: Alloc<'a>,
    max_vars: u32,
    num_vars: u32,
    clause_lits: Guarded<'a, Vec<Lit>>,
    clause_spans: Guarded<'a, Vec<(u32, u32)>>,
    gates: GateTable<'a>,
    bv_var_bits: Guarded<'a, Vec<BitVec>>,
    bool_var_wires: Guarded<'a, Vec<Wire>>,
    term_memo: Guarded<'a, Vec<Option<BitVec>>>,
    pred_memo: Guarded<'a, Vec<Option<Wire>>>,
    divrem_cache: Guarded<'a, Vec<(BvId, BvId, BitVec, BitVec)>>,
    overflowed: bool,
}

impl<'a> BitBlaster<'a> {
    fn new_in(b: &BvBuilder<'_>, max_vars: u32, alloc: Alloc<'a>) -> Self {
        with alloc = alloc {
            let num_bv = b.bv_var_widths.len();
            let num_bool = b.bool_var_names.len();
            let mut bb = Self {
                alloc,
                max_vars,
                num_vars: 0,
                clause_lits: guard(Vec::new(), alloc),
                clause_spans: guard(Vec::new(), alloc),
                gates: GateTable::new_in(alloc),
                bv_var_bits: guard(Vec::with_capacity(num_bv.min(4096)), alloc),
                bool_var_wires: guard(Vec::with_capacity(num_bool.min(4096)), alloc),
                term_memo: guard(Vec::from_elem(None, b.terms.len()), alloc),
                pred_memo: guard(Vec::from_elem(None, b.preds.len()), alloc),
                divrem_cache: guard(Vec::new(), alloc),
                overflowed: false,
            };
            for &width in b.bv_var_widths.as_slice() {
                let mut bv = BitVec::zero(width);
                let w = usize::from(width);
                for bit in bv.bits.iter_mut().take(w) {
                    *bit = Wire::from_lit(bb.fresh_lit());
                }
                bb.bv_var_bits.get_mut().push(bv);
            }
            for _ in 0..num_bool {
                let lit = bb.fresh_lit();
                bb.bool_var_wires.get_mut().push(Wire::from_lit(lit));
            }
            bb
        }
    }

    fn fresh_lit(&mut self) -> Lit {
        if self.num_vars >= self.max_vars || self.num_vars >= MAX_LRAT_VARS {
            self.overflowed = true;
            return Lit::pos(0);
        }
        let v = self.num_vars;
        self.num_vars += 1;
        Lit::pos(v)
    }

    fn emit_clause(&mut self, lits: &[Lit]) {
        with alloc = self.alloc {
            if self.overflowed || self.clause_spans.len() >= idx(MAX_LRAT_CLAUSES)
                || lits.len() > idx(u32::MAX) - self.clause_lits.len()
            {
                self.overflowed = true;
                return;
            }
            let start = count32(self.clause_lits.len());
            let mut count: u32 = 0;
            for &l in lits {
                let mut dup = false;
                for k in 0..count {
                    let Some(&prev) = self.clause_lits.as_slice().get(idx(start + k)) else {
                        self.overflowed = true;
                        return;
                    };
                    if prev == l {
                        dup = true;
                        break;
                    }
                    if prev == l.not() {
                        // Tautological clause: discard completely.
                        self.clause_lits.get_mut().truncate(idx(start));
                        return;
                    }
                }
                if !dup {
                    self.clause_lits.get_mut().push(l);
                    count += 1;
                }
            }
            self.clause_spans.get_mut().push((start, count));
        }
    }

    fn assert_true(&mut self, w: Wire) {
        match w.as_const() {
            Some(true) => {}
            Some(false) => {
                // Emit an explicit 1-variable contradiction `x /\ ~x` so CNF & LRAT are uniform.
                let lit = if self.num_vars == 0 { self.fresh_lit() } else { Lit::pos(0) };
                self.emit_clause(&[lit]);
                self.emit_clause(&[lit.not()]);
            }
            None => self.emit_clause(&[Lit(w.0)]),
        }
    }

    fn mk_and(&mut self, a: Wire, b: Wire) -> Wire {
        if a == Wire::FALSE || b == Wire::FALSE || a == b.not() {
            return Wire::FALSE;
        }
        if a == Wire::TRUE {
            return b;
        }
        if b == Wire::TRUE || a == b {
            return a;
        }
        // Both constant encodings were eliminated above.
        let la = Lit(a.0);
        let lb = Lit(b.0);
        let (x, y) = if la.0 <= lb.0 { (la, lb) } else { (lb, la) };
        let key = GateKey { tag: 1, a: x.0, b: y.0, c: 0 };
        if let Some(z) = self.gates.get(key) {
            return Wire::from_lit(z);
        }
        let z = self.fresh_lit();
        self.overflowed |= self.gates.insert(key, z).is_none();
        self.emit_clause(&[z.not(), x]);
        self.emit_clause(&[z.not(), y]);
        self.emit_clause(&[z, x.not(), y.not()]);
        Wire::from_lit(z)
    }

    fn mk_or(&mut self, a: Wire, b: Wire) -> Wire {
        self.mk_and(a.not(), b.not()).not()
    }

    fn mk_xor(&mut self, a: Wire, b: Wire) -> Wire {
        if a == Wire::FALSE {
            return b;
        }
        if b == Wire::FALSE {
            return a;
        }
        if a == Wire::TRUE {
            return b.not();
        }
        if b == Wire::TRUE {
            return a.not();
        }
        if a == b {
            return Wire::FALSE;
        }
        if a == b.not() {
            return Wire::TRUE;
        }
        let la = Lit(a.0);
        let lb = Lit(b.0);
        let flip = la.is_neg() ^ lb.is_neg();
        let pa = Lit::pos(la.var());
        let pb = Lit::pos(lb.var());
        let (x, y) = if pa.0 <= pb.0 { (pa, pb) } else { (pb, pa) };
        let key = GateKey { tag: 2, a: x.0, b: y.0, c: 0 };
        let z = if let Some(cached) = self.gates.get(key) {
            cached
        } else {
            let fresh = self.fresh_lit();
            self.overflowed |= self.gates.insert(key, fresh).is_none();
            self.emit_clause(&[fresh.not(), x, y]);
            self.emit_clause(&[fresh.not(), x.not(), y.not()]);
            self.emit_clause(&[fresh, x.not(), y]);
            self.emit_clause(&[fresh, x, y.not()]);
            fresh
        };
        let out = Wire::from_lit(z);
        if flip { out.not() } else { out }
    }

    fn mk_ite(&mut self, c: Wire, t: Wire, e: Wire) -> Wire {
        if c == Wire::TRUE || t == e {
            return t;
        }
        if c == Wire::FALSE {
            return e;
        }
        if t == Wire::TRUE {
            return self.mk_or(c, e);
        }
        if t == Wire::FALSE {
            return self.mk_and(c.not(), e);
        }
        if e == Wire::TRUE {
            return self.mk_or(c.not(), t);
        }
        if e == Wire::FALSE {
            return self.mk_and(c, t);
        }
        if t == e.not() {
            return self.mk_xor(c, e);
        }
        let lc = Lit(c.0);
        let lt = Lit(t.0);
        let le = Lit(e.0);
        let (nc, nt, ne) = if lc.is_neg() { (lc.not(), le, lt) } else { (lc, lt, le) };
        let key = GateKey { tag: 3, a: nc.0, b: nt.0, c: ne.0 };
        if let Some(cached) = self.gates.get(key) {
            return Wire::from_lit(cached);
        }
        let z = self.fresh_lit();
        self.overflowed |= self.gates.insert(key, z).is_none();
        self.emit_clause(&[nc.not(), nt.not(), z]);
        self.emit_clause(&[nc.not(), nt, z.not()]);
        self.emit_clause(&[nc, ne.not(), z]);
        self.emit_clause(&[nc, ne, z.not()]);
        // Consensus clauses strengthen BCP when `nt == ne`.
        self.emit_clause(&[nt.not(), ne.not(), z]);
        self.emit_clause(&[nt, ne, z.not()]);
        Wire::from_lit(z)
    }

    fn mk_maj(&mut self, a: Wire, b: Wire, c: Wire) -> Wire {
        if a == b || a == c {
            return a;
        }
        if b == c {
            return b;
        }
        if a == b.not() {
            return c;
        }
        if a == c.not() {
            return b;
        }
        if b == c.not() {
            return a;
        }
        if a == Wire::TRUE {
            return self.mk_or(b, c);
        }
        if a == Wire::FALSE {
            return self.mk_and(b, c);
        }
        if b == Wire::TRUE {
            return self.mk_or(a, c);
        }
        if b == Wire::FALSE {
            return self.mk_and(a, c);
        }
        if c == Wire::TRUE {
            return self.mk_or(a, b);
        }
        if c == Wire::FALSE {
            return self.mk_and(a, b);
        }
        let (mut x, mut y, mut t) = (Lit(a.0), Lit(b.0), Lit(c.0));
        if x.0 > y.0 {
            core::mem::swap(&mut x, &mut y);
        }
        if y.0 > t.0 {
            core::mem::swap(&mut y, &mut t);
        }
        if x.0 > y.0 {
            core::mem::swap(&mut x, &mut y);
        }
        let key = GateKey { tag: 4, a: x.0, b: y.0, c: t.0 };
        if let Some(cached) = self.gates.get(key) {
            return Wire::from_lit(cached);
        }
        let z = self.fresh_lit();
        self.overflowed |= self.gates.insert(key, z).is_none();
        self.emit_clause(&[x.not(), y.not(), z]);
        self.emit_clause(&[x.not(), t.not(), z]);
        self.emit_clause(&[y.not(), t.not(), z]);
        self.emit_clause(&[x, y, z.not()]);
        self.emit_clause(&[x, t, z.not()]);
        self.emit_clause(&[y, t, z.not()]);
        Wire::from_lit(z)
    }

    fn mk_full_adder(&mut self, a: Wire, b: Wire, cin: Wire) -> (Wire, Wire) {
        if cin == Wire::FALSE {
            let sum = self.mk_xor(a, b);
            let cout = self.mk_and(a, b);
            return (sum, cout);
        }
        if a == Wire::FALSE {
            let sum = self.mk_xor(b, cin);
            let cout = self.mk_and(b, cin);
            return (sum, cout);
        }
        if b == Wire::FALSE {
            let sum = self.mk_xor(a, cin);
            let cout = self.mk_and(a, cin);
            return (sum, cout);
        }
        if a == b.not() {
            return (cin.not(), cin);
        }
        if cin == Wire::TRUE {
            let sum = self.mk_xor(a, b).not();
            let cout = self.mk_or(a, b);
            return (sum, cout);
        }
        let p = self.mk_xor(a, b);
        let sum = self.mk_xor(p, cin);
        let cout = self.mk_maj(a, b, cin);
        (sum, cout)
    }

    fn bv_add(&mut self, a: BitVec, b: BitVec, cin_init: Wire) -> (BitVec, Wire) {
        let mut out = BitVec::zero(a.width);
        let mut carry = cin_init;
        let w = usize::from(a.width);
        for (dst, (&x, &y)) in out.bits.iter_mut().zip(a.bits.iter().zip(&b.bits)).take(w) {
            let (s, c) = self.mk_full_adder(x, y, carry);
            *dst = s;
            carry = c;
        }
        (out, carry)
    }

    fn bv_not(&self, a: BitVec) -> BitVec {
        let mut out = BitVec::zero(a.width);
        let w = usize::from(a.width);
        for (dst, &bit) in out.bits.iter_mut().zip(&a.bits).take(w) {
            *dst = bit.not();
        }
        out
    }

    fn bv_sub(&mut self, a: BitVec, b: BitVec) -> (BitVec, Wire) {
        let nb = self.bv_not(b);
        self.bv_add(a, nb, Wire::TRUE)
    }

    fn bv_shl_const(&self, a: BitVec, shift: usize) -> BitVec {
        let mut out = BitVec::zero(a.width);
        let w = usize::from(a.width);
        for (dst, &bit) in out.bits.iter_mut().take(w).skip(shift).zip(&a.bits) {
            *dst = bit;
        }
        out
    }

    fn bv_lshr_const(&self, a: BitVec, shift: usize) -> BitVec {
        let mut out = BitVec::zero(a.width);
        let w = usize::from(a.width);
        for (dst, &bit) in out.bits.iter_mut().zip(a.bits.iter().take(w).skip(shift)) {
            *dst = bit;
        }
        out
    }

    fn bv_ashr_const(&self, a: BitVec, shift: usize) -> BitVec {
        let mut out = BitVec::zero(a.width);
        let w = usize::from(a.width);
        let sign = a.bits.iter().take(w).last().copied().unwrap_or(Wire::FALSE);
        let shifted = a.bits.iter().take(w).skip(shift).copied().chain(core::iter::repeat(sign));
        for (dst, bit) in out.bits.iter_mut().take(w).zip(shifted) {
            *dst = bit;
        }
        out
    }

    fn bv_shift(&mut self, op: Shift, a: BitVec, b: BitVec) -> BitVec {
        let w = usize::from(a.width);
        let w_u64 = u64::from(a.width);
        if let Some(k) = b.as_const() {
            let shift = if k >= w_u64 { w } else { idx(k.truncate_to::<u32>()) };
            return match op {
                Shift::Shl => self.bv_shl_const(a, shift),
                Shift::LShr => self.bv_lshr_const(a, shift),
                Shift::AShr => self.bv_ashr_const(a, shift),
            };
        }
        let mut s_bits: usize = 0;
        while (1usize << s_bits) < w {
            s_bits += 1;
        }
        let w_const = BitVec::from_const(w_u64, a.width);
        let in_range = self.bv_ult(b, w_const);
        let ovf = in_range.not();
        let sign = a.bits.iter().take(w).last().copied().unwrap_or(Wire::FALSE);
        let mut cur = a;
        for (stage, &sel) in b.bits.iter().take(s_bits).enumerate() {
            let step = 1usize << stage;
            let shifted = match op {
                Shift::Shl => self.bv_shl_const(cur, step),
                Shift::LShr => self.bv_lshr_const(cur, step),
                Shift::AShr => self.bv_ashr_const(cur, step),
            };
            for (bit, &other) in cur.bits.iter_mut().zip(&shifted.bits).take(w) {
                *bit = self.mk_ite(sel, other, *bit);
            }
        }
        let fill = if op == Shift::AShr { sign } else { Wire::FALSE };
        let mut out = BitVec::zero(a.width);
        for (dst, &bit) in out.bits.iter_mut().zip(&cur.bits).take(w) {
            *dst = self.mk_ite(ovf, fill, bit);
        }
        out
    }

    fn bv_mul_const(&mut self, a: BitVec, c: u64) -> BitVec {
        let masked = c & width_mask(a.width);
        if masked == 0 {
            return BitVec::zero(a.width);
        }
        if masked == 1 {
            return a;
        }
        if masked.is_power_of_two() {
            let shift = idx(masked.trailing_zeros());
            return self.bv_shl_const(a, shift);
        }
        let mut acc = BitVec::zero(a.width);
        let w = usize::from(a.width);
        for i in 0..w.min(a.bits.len()) {
            if ((masked >> i) & 1) != 0 {
                let shifted = self.bv_shl_const(a, i);
                let (sum, _) = self.bv_add(acc, shifted, Wire::FALSE);
                acc = sum;
            }
        }
        acc
    }

    fn bv_mul(&mut self, a: BitVec, b: BitVec) -> BitVec {
        if let Some(c) = b.as_const() {
            return self.bv_mul_const(a, c);
        }
        if let Some(c) = a.as_const() {
            return self.bv_mul_const(b, c);
        }
        let mut acc = BitVec::zero(a.width);
        let w = usize::from(a.width);
        for (i, &multiplier) in b.bits.iter().take(w).enumerate() {
            let mut partial = BitVec::zero(a.width);
            for (dst, &bit) in partial.bits.iter_mut().take(w).skip(i).zip(&a.bits) {
                *dst = self.mk_and(bit, multiplier);
            }
            let (sum, _) = self.bv_add(acc, partial, Wire::FALSE);
            acc = sum;
        }
        acc
    }

    fn bv_udiv_urem(&mut self, lhs: BvId, rhs: BvId, a: BitVec, b: BitVec) -> (BitVec, BitVec) {
        with alloc = self.alloc {
            for &(cl, cr, cq, crem) in self.divrem_cache.as_slice() {
                if cl == lhs && cr == rhs {
                    return (cq, crem);
                }
            }
            let w = usize::from(a.width);
            let (q_res, r_res) = if let Some(c) = b.as_const() {
                let masked = c & width_mask(a.width);
                if masked == 0 {
                    (BitVec::zero(a.width), a)
                } else if masked == 1 {
                    (a, BitVec::zero(a.width))
                } else if masked.is_power_of_two() {
                    let k = idx(masked.trailing_zeros());
                    let q = self.bv_lshr_const(a, k);
                    let mut r = BitVec::zero(a.width);
                    for (dst, &bit) in r.bits.iter_mut().zip(&a.bits).take(k.min(w)) {
                        *dst = bit;
                    }
                    (q, r)
                } else {
                    self.bv_restoring_divrem(a, b, false)
                }
            } else {
                self.bv_restoring_divrem(a, b, true)
            };
            self.divrem_cache.get_mut().push((lhs, rhs, q_res, r_res));
            (q_res, r_res)
        }
    }

    fn bv_restoring_divrem(&mut self, a: BitVec, b: BitVec, check_zero: bool) -> (BitVec, BitVec) {
        let w = usize::from(a.width);
        let mut q = BitVec::zero(a.width);
        let mut rem = BitVec::zero(a.width);
        // Perform `w` restoring division steps using a (w + 1)-bit subtractor (`cand - b_ext`).
        let mut b_not_ext = [Wire::TRUE; 65];
        for (dst, &bit) in b_not_ext.iter_mut().zip(&b.bits).take(w) {
            *dst = bit.not();
        }
        for (quotient, &dividend) in q.bits.iter_mut().zip(&a.bits).take(w).rev() {
            let mut cand = [Wire::FALSE; 65];
            let [low, rest @ ..] = &mut cand;
            *low = dividend;
            for (dst, &bit) in rest.iter_mut().zip(&rem.bits).take(w) {
                *dst = bit;
            }
            let mut diff = [Wire::FALSE; 65];
            let mut carry = Wire::TRUE;
            for (dst, (&x, &y)) in diff.iter_mut().zip(cand.iter().zip(&b_not_ext)).take(w + 1) {
                let (s, c) = self.mk_full_adder(x, y, carry);
                *dst = s;
                carry = c;
            }
            // `carry == TRUE` iff `cand >= zext(b, w + 1)`.
            *quotient = carry;
            for (dst, (&x, &y)) in rem.bits.iter_mut().zip(diff.iter().zip(&cand)).take(w) {
                *dst = self.mk_ite(carry, x, y);
            }
        }

        if !check_zero {
            return (q, rem);
        }
        // Handle `b == 0` -> `UDiv(a, 0) = 0`, `URem(a, 0) = a`.
        let mut any_b = Wire::FALSE;
        for &bit in b.bits.iter().take(w) {
            any_b = self.mk_or(any_b, bit);
        }
        let b_is_zero = any_b.not();
        for ((quotient, remainder), &bit) in q.bits.iter_mut().zip(&mut rem.bits).zip(&a.bits).take(w) {
            *quotient = self.mk_and(any_b, *quotient);
            *remainder = self.mk_ite(b_is_zero, bit, *remainder);
        }
        (q, rem)
    }

    fn bv_eq(&mut self, a: BitVec, b: BitVec) -> Wire {
        let w = usize::from(a.width);
        let mut acc = [Wire::TRUE; 64];
        for (dst, (&x, &y)) in acc.iter_mut().zip(a.bits.iter().zip(&b.bits)).take(w) {
            *dst = self.mk_xor(x, y).not();
        }
        // Balanced reduction tree keeps circuit depth O(log w).
        let mut count = w;
        while count > 1 {
            let previous = acc;
            let mut bits = previous.iter().take(count);
            count = 0;
            for dst in &mut acc {
                let Some(&x) = bits.next() else { break };
                *dst = match bits.next() {
                    Some(&y) => self.mk_and(x, y),
                    None => x,
                };
                count += 1;
            }
        }
        let [result, ..] = acc;
        result
    }

    fn bv_ult(&mut self, a: BitVec, b: BitVec) -> Wire {
        let w = usize::from(a.width);
        let mut borrow = Wire::FALSE;
        for (&x, &y) in a.bits.iter().zip(&b.bits).take(w) {
            borrow = self.mk_maj(x.not(), y, borrow);
        }
        borrow
    }

    fn bv_slt(&mut self, mut a: BitVec, mut b: BitVec) -> Wire {
        let w = usize::from(a.width);
        if let Some((x, y)) = a.bits.iter_mut().zip(&mut b.bits).take(w).last() {
            *x = x.not();
            *y = y.not();
        }
        self.bv_ult(a, b)
    }

    fn blast_term(&mut self, b: &BvBuilder<'_>, id: BvId) -> Option<BitVec> {
        if let Some(cached) = *self.term_memo.as_slice().get(idx(id.0))? {
            return Some(cached);
        }
        let res = match b.terms.as_slice().get(idx(id.0))?.0 {
            BvTerm::Var { idx: v, .. } => *self.bv_var_bits.as_slice().get(idx(v))?,
            BvTerm::Const { val, width } => BitVec::from_const(val, width),
            BvTerm::BinOp { op, lhs, rhs, width } => {
                let a = self.blast_term(b, lhs)?;
                let rhs_bv = self.blast_term(b, rhs)?;
                match op {
                    BvBinOp::Add => {
                        let (sum, _) = self.bv_add(a, rhs_bv, Wire::FALSE);
                        sum
                    }
                    BvBinOp::Sub => {
                        let (diff, _) = self.bv_sub(a, rhs_bv);
                        diff
                    }
                    BvBinOp::Mul => self.bv_mul(a, rhs_bv),
                    BvBinOp::UDiv => {
                        let (q, _) = self.bv_udiv_urem(lhs, rhs, a, rhs_bv);
                        q
                    }
                    BvBinOp::URem => {
                        let (_, r) = self.bv_udiv_urem(lhs, rhs, a, rhs_bv);
                        r
                    }
                    BvBinOp::BitAnd => {
                        let mut out = BitVec::zero(width);
                        for (i, dst) in out.bits.iter_mut().take(usize::from(width)).enumerate() {
                            *dst = self.mk_and(*a.bits.get(i)?, *rhs_bv.bits.get(i)?);
                        }
                        out
                    }
                    BvBinOp::BitOr => {
                        let mut out = BitVec::zero(width);
                        for (i, dst) in out.bits.iter_mut().take(usize::from(width)).enumerate() {
                            *dst = self.mk_or(*a.bits.get(i)?, *rhs_bv.bits.get(i)?);
                        }
                        out
                    }
                    BvBinOp::BitXor => {
                        let mut out = BitVec::zero(width);
                        for (i, dst) in out.bits.iter_mut().take(usize::from(width)).enumerate() {
                            *dst = self.mk_xor(*a.bits.get(i)?, *rhs_bv.bits.get(i)?);
                        }
                        out
                    }
                    BvBinOp::Shl => self.bv_shift(Shift::Shl, a, rhs_bv),
                    BvBinOp::LShr => self.bv_shift(Shift::LShr, a, rhs_bv),
                    BvBinOp::AShr => self.bv_shift(Shift::AShr, a, rhs_bv),
                }
            }
            BvTerm::UnOp { op, inner, width } => {
                let a = self.blast_term(b, inner)?;
                match op {
                    BvUnOp::Not => self.bv_not(a),
                    BvUnOp::Neg => {
                        let na = self.bv_not(a);
                        let (neg, _) = self.bv_add(BitVec::zero(width), na, Wire::TRUE);
                        neg
                    }
                }
            }
            BvTerm::Ite { cond, then_v, else_v, width } => {
                let c = self.blast_pred(b, cond)?;
                let tv = self.blast_term(b, then_v)?;
                let ev = self.blast_term(b, else_v)?;
                let mut out = BitVec::zero(width);
                for (i, dst) in out.bits.iter_mut().take(usize::from(width)).enumerate() {
                    *dst = self.mk_ite(c, *tv.bits.get(i)?, *ev.bits.get(i)?);
                }
                out
            }
            BvTerm::ZExt { inner, to_width } | BvTerm::Trunc { inner, to_width } => {
                let a = self.blast_term(b, inner)?;
                let mut out = BitVec::zero(to_width);
                let n = usize::from(a.width.min(to_width));
                for (dst, src) in out.bits.iter_mut().zip(a.bits.iter()).take(n) {
                    *dst = *src;
                }
                out
            }
            BvTerm::SExt { inner, to_width } => {
                let a = self.blast_term(b, inner)?;
                let mut out = BitVec::zero(to_width);
                let src = a.bits.get(..usize::from(a.width))?;
                let sign = *src.last()?;
                for (i, dst) in out.bits.iter_mut().take(usize::from(to_width)).enumerate() {
                    *dst = src.get(i).copied().unwrap_or(sign);
                }
                out
            }
        };
        *self.term_memo.get_mut().get_mut_at(idx(id.0))? = Some(res);
        Some(res)
    }

    fn blast_pred(&mut self, b: &BvBuilder<'_>, id: PredId) -> Option<Wire> {
        if let Some(cached) = *self.pred_memo.as_slice().get(idx(id.0))? {
            return Some(cached);
        }
        let res = match b.preds.as_slice().get(idx(id.0))?.0 {
            BvPred::BoolVar(v) => *self.bool_var_wires.as_slice().get(idx(v))?,
            BvPred::Const(c) => Wire::from_bool(c),
            BvPred::Not(p) => self.blast_pred(b, p)?.not(),
            BvPred::And(a, rhs) => {
                let wa = self.blast_pred(b, a)?;
                let wb = self.blast_pred(b, rhs)?;
                self.mk_and(wa, wb)
            }
            BvPred::Or(a, rhs) => {
                let wa = self.blast_pred(b, a)?;
                let wb = self.blast_pred(b, rhs)?;
                self.mk_or(wa, wb)
            }
            BvPred::Xor(a, rhs) => {
                let wa = self.blast_pred(b, a)?;
                let wb = self.blast_pred(b, rhs)?;
                self.mk_xor(wa, wb)
            }
            BvPred::Implies(a, rhs) => {
                let wa = self.blast_pred(b, a)?;
                let wb = self.blast_pred(b, rhs)?;
                self.mk_or(wa.not(), wb)
            }
            BvPred::Iff(a, rhs) => {
                let wa = self.blast_pred(b, a)?;
                let wb = self.blast_pred(b, rhs)?;
                self.mk_xor(wa, wb).not()
            }
            BvPred::Cmp { op, lhs, rhs } => {
                let a = self.blast_term(b, lhs)?;
                let rhs_bv = self.blast_term(b, rhs)?;
                match op {
                    BvCmp::Eq => self.bv_eq(a, rhs_bv),
                    BvCmp::Ne => self.bv_eq(a, rhs_bv).not(),
                    BvCmp::Ult => self.bv_ult(a, rhs_bv),
                    BvCmp::Ule => self.bv_ult(rhs_bv, a).not(),
                    BvCmp::Ugt => self.bv_ult(rhs_bv, a),
                    BvCmp::Uge => self.bv_ult(a, rhs_bv).not(),
                    BvCmp::Slt => self.bv_slt(a, rhs_bv),
                    BvCmp::Sle => self.bv_slt(rhs_bv, a).not(),
                    BvCmp::Sgt => self.bv_slt(rhs_bv, a),
                    BvCmp::Sge => self.bv_slt(a, rhs_bv).not(),
                }
            }
        };
        *self.pred_memo.get_mut().get_mut_at(idx(id.0))? = Some(res);
        Some(res)
    }

    fn write_dimacs(&self, mut push: impl FnMut(char)) -> Option<()> {
        let num_clauses = count32(self.clause_spans.len());
        for ch in "p cnf ".chars() {
            push(ch);
        }
        push_u32(&mut push, self.num_vars);
        push(' ');
        push_u32(&mut push, num_clauses);
        push('\n');
        for &(start, len) in self.clause_spans.as_slice() {
            let slice = self.clause_lits.as_slice().get(idx(start)..idx(start.checked_add(len)?))?;
            for &lit in slice {
                push_i32(&mut push, lit.to_dimacs());
                push(' ');
            }
            push('0');
            push('\n');
        }
        Some(())
    }
}

// =================================================================================================
// Proof-Producing CDCL SAT Solver (2-Watched Literals, 1-UIP, Minimization, Exact LRAT Hints)
// =================================================================================================

#[derive(Clone, Copy)]
struct Watch {
    clause: u32,
    blocker: Lit,
}

#[derive(Clone, Copy)]
struct ClauseMeta {
    start: u32,
    len: u32,
    lrat_id: u32,
}

/// Binary max-heap indexed by variable ID for O(log n) VSIDS bumps and pops.
struct VarHeap<'a> {
    heap: Guarded<'a, Vec<u32>>,
    pos: Guarded<'a, Vec<u32>>,
}

const NOT_IN_HEAP: u32 = u32::MAX;

impl<'a> VarHeap<'a> {
    fn new_in(num_vars: u32, alloc: Alloc<'a>) -> Self {
        with alloc = alloc {
            let n = idx(num_vars).min(4096);
            let mut heap = guard(Vec::with_capacity(n), alloc);
            let mut pos = guard(Vec::with_capacity(n), alloc);
            for v in 0..num_vars {
                heap.get_mut().push(v);
                pos.get_mut().push(v);
            }
            Self { heap, pos }
        }
    }

    fn insert(&mut self, v: u32, act: &[f64]) -> Option<()> using alloc: Alloc<'_> {
        let pos = self.pos.get_mut().get_mut_at(idx(v))?;
        if *pos != NOT_IN_HEAP {
            return Some(());
        }
        let slot = self.heap.len();
        self.heap.get_mut().push(v);
        *pos = count32(slot);
        self.sift_up(slot, act)
    }

    fn increase(&mut self, v: u32, act: &[f64]) -> Option<()> {
        let p = *self.pos.as_slice().get(idx(v))?;
        if p != NOT_IN_HEAP {
            self.sift_up(idx(p), act)?;
        }
        Some(())
    }

    fn pop_max(&mut self, act: &[f64]) -> Option<u32> {
        let top = *self.heap.as_slice().first()?;
        let last = self.heap.get_mut().pop()?;
        *self.pos.get_mut().get_mut_at(idx(top))? = NOT_IN_HEAP;
        if !self.heap.is_empty() {
            *self.heap.get_mut().get_mut_at(0)? = last;
            *self.pos.get_mut().get_mut_at(idx(last))? = 0;
            self.sift_down(0, act)?;
        }
        Some(top)
    }

    fn sift_up(&mut self, mut i: usize, act: &[f64]) -> Option<()> {
        let v = *self.heap.as_slice().get(i)?;
        let v_act = *act.get(idx(v))?;
        while i > 0 {
            let parent = (i - 1) >> 1;
            let pv = *self.heap.as_slice().get(parent)?;
            if v_act <= *act.get(idx(pv))? {
                break;
            }
            *self.heap.get_mut().get_mut_at(i)? = pv;
            *self.pos.get_mut().get_mut_at(idx(pv))? = count32(i);
            i = parent;
        }
        *self.heap.get_mut().get_mut_at(i)? = v;
        *self.pos.get_mut().get_mut_at(idx(v))? = count32(i);
        Some(())
    }

    fn sift_down(&mut self, mut i: usize, act: &[f64]) -> Option<()> {
        let v = *self.heap.as_slice().get(i)?;
        let v_act = *act.get(idx(v))?;
        let len = self.heap.len();
        loop {
            let left = i.checked_mul(2)?.checked_add(1)?;
            if left >= len {
                break;
            }
            let right = left.checked_add(1)?;
            let mut best = left;
            if let Some(&rv) = self.heap.as_slice().get(right) {
                let lv = *self.heap.as_slice().get(left)?;
                if *act.get(idx(rv))? > *act.get(idx(lv))? {
                    best = right;
                }
            }
            let bv = *self.heap.as_slice().get(best)?;
            if *act.get(idx(bv))? <= v_act {
                break;
            }
            *self.heap.get_mut().get_mut_at(i)? = bv;
            *self.pos.get_mut().get_mut_at(idx(bv))? = count32(i);
            i = best;
        }
        *self.heap.get_mut().get_mut_at(i)? = v;
        *self.pos.get_mut().get_mut_at(idx(v))? = count32(i);
        Some(())
    }
}

enum SolveOutcome<'a> {
    Invalid(&'static str),
    Sat(Guarded<'a, Vec<bool>>),
    Unsat { lrat_text: Guarded<'a, String>, conflicts: u32 },
    BudgetExceeded { conflicts: u32 },
}

struct CdclSolver<'a> {
    alloc: Alloc<'a>,
    num_vars: u32,
    clause_lits: Guarded<'a, Vec<Lit>>,
    clauses: Guarded<'a, Vec<ClauseMeta>>,
    watches: Guarded<'a, Vec<Guarded<'a, Vec<Watch>>>>,
    /// `0` = unassigned, `1` = positive literal TRUE, `-1` = positive literal FALSE.
    assigns: Guarded<'a, Vec<i8>>,
    saved_phase: Guarded<'a, Vec<bool>>,
    level: Guarded<'a, Vec<u32>>,
    reason: Guarded<'a, Vec<Option<u32>>>,
    trail: Guarded<'a, Vec<Lit>>,
    trail_pos: Guarded<'a, Vec<u32>>,
    trail_lim: Guarded<'a, Vec<u32>>,
    qhead: usize,
    activity: Guarded<'a, Vec<f64>>,
    var_inc: f64,
    order: VarHeap<'a>,
    // Analysis & LRAT hint scratch buffers (reused across conflicts, zero per-conflict allocs)
    seen: Guarded<'a, Vec<bool>>,
    seen_vars: Guarded<'a, Vec<u32>>,
    min_status: Guarded<'a, Vec<u8>>,
    min_touched: Guarded<'a, Vec<u32>>,
    kept_mark: Guarded<'a, Vec<bool>>,
    elim_mark: Guarded<'a, Vec<bool>>,
    elim_vars: Guarded<'a, Vec<u32>>,
    elim_work: Guarded<'a, Vec<u32>>,
    // LRAT output state
    next_lrat_id: u32,
    lrat_text: Guarded<'a, String>,
    conflicts: u32,
    init_conflict: Result<Option<u32>, &'static str>,
}

impl<'a> CdclSolver<'a> {
    fn new_in(
        num_vars: u32,
        orig_lits: &[Lit],
        orig_spans: &[(u32, u32)],
        alloc: Alloc<'a>,
    ) -> Self {
        with alloc = alloc {
            // Oversized inputs fail in load_clauses before any literal is read.
            let capacity = if num_vars <= MAX_LRAT_VARS { num_vars } else { 0 };
            let nv = idx(capacity);
            let num_lits = nv * 2;
            let mut watches = guard(Vec::with_capacity(num_lits.min(4096)), alloc);
            for _ in 0..num_lits {
                watches.get_mut().push(guard(Vec::new(), alloc));
            }
            let mut solver = Self {
                alloc,
                num_vars,
                clause_lits: guard(Vec::with_capacity(orig_lits.len().min(4096)), alloc),
                clauses: guard(Vec::with_capacity(orig_spans.len().min(4096)), alloc),
                watches,
                assigns: guard(Vec::from_elem(0i8, nv), alloc),
                saved_phase: guard(Vec::from_elem(false, nv), alloc),
                level: guard(Vec::from_elem(0u32, nv), alloc),
                reason: guard(Vec::from_elem(None, nv), alloc),
                trail: guard(Vec::with_capacity(nv.min(4096)), alloc),
                trail_pos: guard(Vec::from_elem(0u32, nv), alloc),
                trail_lim: guard(Vec::new(), alloc),
                qhead: 0,
                activity: guard(Vec::from_elem(0.0f64, nv), alloc),
                var_inc: 1.0,
                order: VarHeap::new_in(capacity, alloc),
                seen: guard(Vec::from_elem(false, nv), alloc),
                seen_vars: guard(Vec::new(), alloc),
                min_status: guard(Vec::from_elem(0u8, nv), alloc),
                min_touched: guard(Vec::new(), alloc),
                kept_mark: guard(Vec::from_elem(false, nv), alloc),
                elim_mark: guard(Vec::from_elem(false, nv), alloc),
                elim_vars: guard(Vec::new(), alloc),
                elim_work: guard(Vec::new(), alloc),
                next_lrat_id: 1,
                lrat_text: guard(String::with_capacity(4096), alloc),
                conflicts: 0,
                init_conflict: Ok(None),
            };
            solver.init_conflict = solver.load_clauses(orig_lits, orig_spans)
                .ok_or("invalid original clause, literal or solver limit");
            solver
        }
    }

    // All original clauses must have 1-based LRAT IDs before initial propagation.
    fn load_clauses(&mut self, orig_lits: &[Lit], orig_spans: &[(u32, u32)]) -> Option<Option<u32>> {
        if self.num_vars > MAX_LRAT_VARS || orig_spans.len() > idx(MAX_LRAT_CLAUSES) {
            return None;
        }
        with alloc = self.alloc {
            let mut conflict = None;
            for &(start, len) in orig_spans {
                let lrat_id = self.next_lrat_id;
                self.next_lrat_id = lrat_id.checked_add(1)?;
                let slice = orig_lits.get(idx(start)..idx(start.checked_add(len)?))?;
                let c_start = count32(self.clause_lits.len());
                c_start.checked_add(len)?;
                for &lit in slice {
                    if lit.var() >= self.num_vars {
                        return None;
                    }
                    self.clause_lits.get_mut().push(lit);
                }
                let c_idx = count32(self.clauses.len());
                self.clauses.get_mut().push(ClauseMeta { start: c_start, len, lrat_id });
                if conflict.is_some() {
                    continue;
                }
                match slice {
                    &[] => conflict = Some(c_idx),
                    &[unit] => {
                        let v = self.lit_val(unit)?;
                        if v < 0 {
                            conflict = Some(c_idx);
                        } else if v == 0 {
                            self.enqueue(unit, Some(c_idx))?;
                        }
                    }
                    &[l0, l1, ..] => self.watch_pair(c_idx, l0, l1)?,
                }
            }
            Some(conflict)
        }
    }

    fn watch_pair(&mut self, clause: u32, a: Lit, b: Lit) -> Option<()> {
        with alloc = self.alloc {
            self.watches.get_mut().get_mut_at(idx(a.0))?.get_mut().push(Watch { clause, blocker: b });
            self.watches.get_mut().get_mut_at(idx(b.0))?.get_mut().push(Watch { clause, blocker: a });
            Some(())
        }
    }

    #[inline]
    fn decision_level(&self) -> u32 {
        count32(self.trail_lim.len())
    }

    #[inline]
    fn lit_val(&self, lit: Lit) -> Option<i8> {
        let v = *self.assigns.as_slice().get(idx(lit.var()))?;
        Some(if lit.is_neg() { -v } else { v })
    }

    #[inline]
    fn enqueue(&mut self, lit: Lit, reason: Option<u32>) -> Option<()> {
        with alloc = self.alloc {
            let var = lit.var();
            let pos = count32(self.trail.len());
            let level = self.decision_level();
            *self.assigns.get_mut().get_mut_at(idx(var))? = if lit.is_neg() { -1 } else { 1 };
            *self.level.get_mut().get_mut_at(idx(var))? = level;
            *self.reason.get_mut().get_mut_at(idx(var))? = reason;
            *self.trail_pos.get_mut().get_mut_at(idx(var))? = pos;
            self.trail.get_mut().push(lit);
            Some(())
        }
    }

    fn backtrack(&mut self, target_level: u32) -> Option<()> {
        if self.decision_level() <= target_level {
            return Some(());
        }
        let cut = idx(*self.trail_lim.as_slice().get(idx(target_level))?);
        while self.trail.len() > cut {
            let lit = self.trail.get_mut().pop()?;
            let var = lit.var();
            *self.saved_phase.get_mut().get_mut_at(idx(var))? = !lit.is_neg();
            *self.assigns.get_mut().get_mut_at(idx(var))? = 0;
            *self.reason.get_mut().get_mut_at(idx(var))? = None;
            let act = self.activity.as_slice();
            with alloc = self.alloc {
                self.order.insert(var, act)?;
            }
        }
        self.qhead = cut;
        self.trail_lim.get_mut().truncate(idx(target_level));
        Some(())
    }

    fn bump_var_activity(&mut self, v: u32) -> Option<()> {
        let vi = idx(v);
        *self.activity.get_mut().get_mut_at(vi)? += self.var_inc;
        if *self.activity.as_slice().get(vi)? > 1e100 {
            for a in self.activity.get_mut().as_mut_slice() {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        let act = self.activity.as_slice();
        self.order.increase(v, act)
    }

    fn decay_var_activity(&mut self) {
        self.var_inc *= 1.0 / 0.95;
    }

    fn propagate(&mut self) -> Option<Option<u32>> {
        with alloc = self.alloc {
            while self.qhead < self.trail.len() {
                let p = *self.trail.as_slice().get(self.qhead)?;
                self.qhead += 1;
                let false_lit = p.not();
                let false_idx = idx(false_lit.0);
                let mut ws = core::mem::replace(self.watches.get_mut().get_mut_at(false_idx)?, guard(Vec::new(), self.alloc));
                let mut i = 0usize;
                let mut j = 0usize;
                let mut conflict: Option<u32> = None;

                while i < ws.len() {
                    let w = *ws.as_slice().get(i)?;
                    i += 1;
                    if self.lit_val(w.blocker)? > 0 {
                        *ws.get_mut().get_mut_at(j)? = w;
                        j += 1;
                        continue;
                    }
                    let meta = *self.clauses.as_slice().get(idx(w.clause))?;
                    let start = idx(meta.start);
                    let len = idx(meta.len);
                    if len < 2 || start.checked_add(len)? > self.clause_lits.len() {
                        return None;
                    }
                    if *self.clause_lits.as_slice().get(start)? == false_lit {
                        self.clause_lits.get_mut().swap(start, start + 1);
                    }
                    let first = *self.clause_lits.as_slice().get(start)?;
                    if self.lit_val(first)? > 0 {
                        *ws.get_mut().get_mut_at(j)? = Watch { clause: w.clause, blocker: first };
                        j += 1;
                        continue;
                    }
                    let mut moved = false;
                    for k in 2..len {
                        let cand = *self.clause_lits.as_slice().get(start + k)?;
                        if self.lit_val(cand)? >= 0 {
                            self.clause_lits.get_mut().swap(start + 1, start + k);
                            self.watches.get_mut().get_mut_at(idx(cand.0))?.get_mut().push(Watch { clause: w.clause, blocker: first });
                            moved = true;
                            break;
                        }
                    }
                    if moved {
                        continue;
                    }
                    *ws.get_mut().get_mut_at(j)? = Watch { clause: w.clause, blocker: first };
                    j += 1;
                    if self.lit_val(first)? < 0 {
                        conflict = Some(w.clause);
                        self.qhead = self.trail.len();
                        while i < ws.len() {
                            *ws.get_mut().get_mut_at(j)? = *ws.as_slice().get(i)?;
                            i += 1;
                            j += 1;
                        }
                        break;
                    }
                    self.enqueue(first, Some(w.clause))?;
                }
                ws.get_mut().truncate(j);
                *self.watches.get_mut().get_mut_at(false_idx)? = ws;
                if conflict.is_some() {
                    return Some(conflict);
                }
            }
            Some(None)
        }
    }

    fn lit_redundant(&mut self, root: u32) -> Option<bool> {
        with alloc = self.alloc {
            if self.reason.as_slice().get(idx(root))?.is_none() {
                return Some(false);
            }
            let mut stack = guard(Vec::new(), self.alloc);
            let mut added = guard(Vec::new(), self.alloc);
            stack.get_mut().push(root);
            while let Some(cur) = stack.get_mut().pop() {
                let Some(c_idx) = *self.reason.as_slice().get(idx(cur))? else {
                    for &u in added.as_slice() {
                        *self.min_status.get_mut().get_mut_at(idx(u))? = 0;
                    }
                    *self.min_status.get_mut().get_mut_at(idx(root))? = 2;
                    self.min_touched.get_mut().push(root);
                    return Some(false);
                };
                let meta = *self.clauses.as_slice().get(idx(c_idx))?;
                let start = idx(meta.start);
                let end = start.checked_add(idx(meta.len))?;
                for pos in start..end {
                    let q = *self.clause_lits.as_slice().get(pos)?;
                    let u = q.var();
                    if u == cur || *self.level.as_slice().get(idx(u))? == 0 || *self.seen.as_slice().get(idx(u))? {
                        continue;
                    }
                    let st = *self.min_status.as_slice().get(idx(u))?;
                    if st == 1 || st == 3 {
                        continue;
                    }
                    if st == 2 || self.reason.as_slice().get(idx(u))?.is_none() {
                        for &a in added.as_slice() {
                            *self.min_status.get_mut().get_mut_at(idx(a))? = 0;
                        }
                        *self.min_status.get_mut().get_mut_at(idx(root))? = 2;
                        self.min_touched.get_mut().push(root);
                        return Some(false);
                    }
                    *self.min_status.get_mut().get_mut_at(idx(u))? = 3;
                    added.get_mut().push(u);
                    stack.get_mut().push(u);
                }
            }
            for &u in added.as_slice() {
                *self.min_status.get_mut().get_mut_at(idx(u))? = 1;
                self.min_touched.get_mut().push(u);
            }
            *self.min_status.get_mut().get_mut_at(idx(root))? = 1;
            self.min_touched.get_mut().push(root);
            Some(true)
        }
    }

    fn emit_lrat_step(&mut self, learned: &[Lit], c_conf: u32, initial_elim: &[u32]) -> Option<u32> {
        with alloc = self.alloc {
            // Unified Topological Hint Theorem:
            // Collect transitive closure over `reason[v]` for all non-kept variables reachable from
            // `c_conf` and `initial_elim`, then sort ascending by `trail_pos[v]`.
            for &lit in learned {
                *self.kept_mark.get_mut().get_mut_at(idx(lit.var()))? = true;
            }
            self.elim_vars.get_mut().clear();
            self.elim_work.get_mut().clear();

            let conf_meta = *self.clauses.as_slice().get(idx(c_conf))?;
            let conf_start = idx(conf_meta.start);
            let conf_end = conf_start.checked_add(idx(conf_meta.len))?;
            for pos in conf_start..conf_end {
                let u = self.clause_lits.as_slice().get(pos)?.var();
                if !*self.kept_mark.as_slice().get(idx(u))? && !*self.elim_mark.as_slice().get(idx(u))? {
                    *self.elim_mark.get_mut().get_mut_at(idx(u))? = true;
                    self.elim_vars.get_mut().push(u);
                    self.elim_work.get_mut().push(u);
                }
            }
            for &v in initial_elim {
                if !*self.kept_mark.as_slice().get(idx(v))? && !*self.elim_mark.as_slice().get(idx(v))? {
                    *self.elim_mark.get_mut().get_mut_at(idx(v))? = true;
                    self.elim_vars.get_mut().push(v);
                    self.elim_work.get_mut().push(v);
                }
            }
            while let Some(v) = self.elim_work.get_mut().pop() {
                let c_idx = (*self.reason.as_slice().get(idx(v))?)?;
                let meta = *self.clauses.as_slice().get(idx(c_idx))?;
                let start = idx(meta.start);
                let end = start.checked_add(idx(meta.len))?;
                for pos in start..end {
                    let u = self.clause_lits.as_slice().get(pos)?.var();
                    if u != v && !*self.kept_mark.as_slice().get(idx(u))? && !*self.elim_mark.as_slice().get(idx(u))? {
                        *self.elim_mark.get_mut().get_mut_at(idx(u))? = true;
                        self.elim_vars.get_mut().push(u);
                        self.elim_work.get_mut().push(u);
                    }
                }
            }

            // Sort eliminated variables by ascending trail position so every reason clause is
            // strictly unit when verified in order by the TCB LRAT checker.
            let tpos = self.trail_pos.as_slice();
            if self.elim_vars.iter().any(|&v| idx(v) >= tpos.len()) {
                return None;
            }
            self.elim_vars.get_mut().as_mut_slice().sort_unstable_by_key(|&v| tpos.get(idx(v)).copied());

            let lrat_id = self.next_lrat_id;
            if lrat_id > MAX_LRAT_MAX_ID {
                return None;
            }
            self.next_lrat_id = lrat_id.checked_add(1)?;
            push_u32(|ch| self.lrat_text.get_mut().push(ch), lrat_id);
            self.lrat_text.get_mut().push(' ');
            for &lit in learned {
                push_i32(|ch| self.lrat_text.get_mut().push(ch), lit.to_dimacs());
                self.lrat_text.get_mut().push(' ');
            }
            self.lrat_text.get_mut().push_str("0 ");
            for &v in self.elim_vars.as_slice() {
                let rc = (*self.reason.as_slice().get(idx(v))?)?;
                let rid = self.clauses.as_slice().get(idx(rc))?.lrat_id;
                push_u32(|ch| self.lrat_text.get_mut().push(ch), rid);
                self.lrat_text.get_mut().push(' ');
            }
            let conf_lrat = self.clauses.as_slice().get(idx(c_conf))?.lrat_id;
            push_u32(|ch| self.lrat_text.get_mut().push(ch), conf_lrat);
            self.lrat_text.get_mut().push_str(" 0\n");

            for &lit in learned {
                *self.kept_mark.get_mut().get_mut_at(idx(lit.var()))? = false;
            }
            for &v in self.elim_vars.as_slice() {
                *self.elim_mark.get_mut().get_mut_at(idx(v))? = false;
            }
            Some(lrat_id)
        }
    }

    fn analyze_and_learn(&mut self, c_conf: u32) -> Option<(Guarded<'a, Vec<Lit>>, u32, u32)> {
        with alloc = self.alloc {
            let cur_level = self.decision_level();
            let mut learned = guard(Vec::new(), self.alloc);
            learned.get_mut().push(Lit(0)); // slot 0 reserved for 1-UIP literal
            let mut resolved_vars = guard(Vec::new(), self.alloc);
            self.seen_vars.get_mut().clear();

            let mut path_c: u32 = 0;
            let mut cur_clause = c_conf;
            let mut trail_idx = self.trail.len();

            loop {
                let meta = *self.clauses.as_slice().get(idx(cur_clause))?;
                let start = idx(meta.start);
                let end = start.checked_add(idx(meta.len))?;
                for pos in start..end {
                    let q = *self.clause_lits.as_slice().get(pos)?;
                    let v = q.var();
                    if !*self.seen.as_slice().get(idx(v))? {
                        *self.seen.get_mut().get_mut_at(idx(v))? = true;
                        self.seen_vars.get_mut().push(v);
                        self.bump_var_activity(v)?;
                        let lv = *self.level.as_slice().get(idx(v))?;
                        if lv == cur_level {
                            path_c += 1;
                        } else if lv > 0 {
                            learned.get_mut().push(q);
                        } else {
                            resolved_vars.get_mut().push(v);
                        }
                    }
                }
                let pivot = loop {
                    trail_idx = trail_idx.checked_sub(1)?;
                    let tlit = *self.trail.as_slice().get(trail_idx)?;
                    if *self.seen.as_slice().get(idx(tlit.var()))? {
                        break tlit;
                    }
                };
                path_c = path_c.checked_sub(1)?;
                if path_c == 0 {
                    *learned.get_mut().get_mut_at(0)? = pivot.not();
                    break;
                }
                let pv = pivot.var();
                resolved_vars.get_mut().push(pv);
                cur_clause = (*self.reason.as_slice().get(idx(pv))?)?;
            }

            // Iterative recursive clause minimization (1-UIP self-subsumption).
            self.min_touched.get_mut().clear();
            let mut write_idx = 1usize;
            for read_idx in 1..learned.len() {
                let lit = *learned.as_slice().get(read_idx)?;
                let v = lit.var();
                if self.lit_redundant(v)? {
                    resolved_vars.get_mut().push(v);
                } else {
                    *learned.get_mut().get_mut_at(write_idx)? = lit;
                    write_idx += 1;
                }
            }
            learned.get_mut().truncate(write_idx);

            for &u in self.min_touched.as_slice() {
                *self.min_status.get_mut().get_mut_at(idx(u))? = 0;
            }
            for &v in self.seen_vars.as_slice() {
                *self.seen.get_mut().get_mut_at(idx(v))? = false;
            }
            self.decay_var_activity();

            // Compute backjump level and place highest-level non-UIP literal at index 1.
            let bt_level = if learned.len() == 1 {
                0
            } else {
                let mut max_i = 1usize;
                let mut max_lv = *self.level.as_slice().get(idx(learned.as_slice().get(1)?.var()))?;
                for (i, lit) in learned.iter().enumerate().skip(2) {
                    let lv = *self.level.as_slice().get(idx(lit.var()))?;
                    if lv > max_lv {
                        max_lv = lv;
                        max_i = i;
                    }
                }
                learned.get_mut().swap(1, max_i);
                max_lv
            };

            let lrat_id = self.emit_lrat_step(learned.as_slice(), c_conf, resolved_vars.as_slice())?;
            Some((learned, bt_level, lrat_id))
        }
    }

    fn pick_branch_var(&mut self) -> Option<Option<u32>> {
        while !self.order.heap.is_empty() {
            let v = self.order.pop_max(self.activity.as_slice())?;
            if *self.assigns.as_slice().get(idx(v))? == 0 {
                return Some(Some(v));
            }
        }
        Some(None)
    }

    fn solve(mut self, max_conflicts: u32) -> SolveOutcome<'a> {
        with alloc = self.alloc {
            let initial = match self.init_conflict {
                Ok(conflict) => conflict,
                Err(reason) => return SolveOutcome::Invalid(reason),
            };
            if let Some(conf) = initial {
                if self.emit_lrat_step(&[], conf, &[]).is_none() {
                    return SolveOutcome::Invalid("invalid initial LRAT conflict");
                }
                return SolveOutcome::Unsat {
                    lrat_text: self.lrat_text,
                    conflicts: 0,
                };
            }

            let mut restart_idx: u32 = 1;
            let mut restart_limit: u32 = luby(restart_idx) * 100;
            let mut conflicts_since_restart: u32 = 0;

            loop {
                let Some(propagated) = self.propagate() else {
                    return SolveOutcome::Invalid("invalid watch, clause or literal during propagation");
                };
                if let Some(conf) = propagated {
                    if self.decision_level() == 0 {
                        if self.emit_lrat_step(&[], conf, &[]).is_none() {
                            return SolveOutcome::Invalid("invalid root LRAT conflict");
                        }
                        return SolveOutcome::Unsat {
                            lrat_text: self.lrat_text,
                            conflicts: self.conflicts,
                        };
                    }
                    self.conflicts += 1;
                    conflicts_since_restart += 1;
                    if self.conflicts >= max_conflicts {
                        return SolveOutcome::BudgetExceeded { conflicts: self.conflicts };
                    }

                    let Some((learned, bt_level, lrat_id)) = self.analyze_and_learn(conf) else {
                        return SolveOutcome::Invalid("invalid conflict trail, reason or LRAT ID");
                    };
                    if self.backtrack(bt_level).is_none() {
                        return SolveOutcome::Invalid("invalid backtrack level or trail");
                    }
                    if self.clause_lits.len() > idx(u32::MAX).saturating_sub(learned.len()) {
                        return SolveOutcome::Invalid("learned literal pool exceeds u32");
                    }

                    let c_start = count32(self.clause_lits.len());
                    let c_len = count32(learned.len());
                    for &lit in learned.as_slice() {
                        self.clause_lits.get_mut().push(lit);
                    }
                    let c_idx = count32(self.clauses.len());
                    self.clauses.get_mut().push(ClauseMeta { start: c_start, len: c_len, lrat_id });
                    let Some(&first) = learned.as_slice().first() else {
                        return SolveOutcome::Invalid("empty learned clause");
                    };
                    if let Some(&second) = learned.as_slice().get(1) {
                        if self.watch_pair(c_idx, first, second).is_none() {
                            return SolveOutcome::Invalid("invalid learned clause watches");
                        }
                    }
                    if self.enqueue(first, Some(c_idx)).is_none() {
                        return SolveOutcome::Invalid("invalid learned unit");
                    }
                } else {
                    if conflicts_since_restart >= restart_limit {
                        if self.backtrack(0).is_none() {
                            return SolveOutcome::Invalid("invalid trail during restart");
                        }
                        restart_idx += 1;
                        restart_limit = luby(restart_idx).saturating_mul(100);
                        conflicts_since_restart = 0;
                        continue;
                    }
                    match self.pick_branch_var() {
                        Some(Some(v)) => {
                            let trail_len = count32(self.trail.len());
                            self.trail_lim.get_mut().push(trail_len);
                            let Some(&phase) = self.saved_phase.as_slice().get(idx(v)) else {
                                return SolveOutcome::Invalid("invalid branch variable");
                            };
                            let lit = if phase {
                                Lit::pos(v)
                            } else {
                                Lit::neg(v)
                            };
                            if self.enqueue(lit, None).is_none() {
                                return SolveOutcome::Invalid("invalid branch literal");
                            }
                        }
                        None => return SolveOutcome::Invalid("invalid branch heap"),
                        Some(None) => {
                            let mut model = guard(Vec::with_capacity(self.assigns.len().min(4096)), self.alloc);
                            for &value in self.assigns.as_slice() {
                                if value == 0 {
                                    return SolveOutcome::Invalid("incomplete SAT model");
                                }
                                model.get_mut().push(value > 0);
                            }
                            return SolveOutcome::Sat(model);
                        }
                    }
                }
            }
        }
    }
}

/// Classic Luby restart sequence (`1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...`).
fn luby(index: u32) -> u32 {
    let mut i = u64::from(index);
    let mut size: u64 = 1;
    let mut seq: u32 = 0;
    while size < i + 1 {
        seq += 1;
        size = size.saturating_mul(2).saturating_add(1);
    }
    while size - 1 != i {
        size = (size - 1) >> 1;
        seq -= 1;
        if i >= size {
            i -= size;
        }
    }
    1u32.checked_shl(seq).unwrap_or(1 << 20)
}

// =================================================================================================
// Public Driver: `prove_bv`
// =================================================================================================

pub(super) fn validate_builder<E>(
    b: &BvBuilder<'_>,
    report: impl Fn(core::fmt::Arguments<'_>) -> E,
) -> Result<PredId, E> {
    if let Some(reason) = b.invalid {
        return Err(report(format_args!("{reason}")));
    }
    let goal = match b.goal {
        Some(g) => g,
        None => return Err(report(format_args!("no goal set on BvBuilder"))),
    };
    if idx(goal.0) >= b.preds.len() || b.assumes.iter().any(|p| idx(p.0) >= b.preds.len()) {
        return Err(report(format_args!("invalid goal or assumption predicate ID")));
    }
    for (i, &w) in b.bv_var_widths.iter().enumerate() {
        if w == 0 || w > 64 {
            return Err(report(format_args!("bitvector var {i} has invalid width {w} (must be 1..=64)")));
        }
    }
    for (i, &(term, _)) in b.terms.iter().enumerate() {
        let w = b.term_width(BvId(count32(i)));
        if w == 0 || w > 64 {
            return Err(report(format_args!("term {i} has invalid width {w} (must be 1..=64)")));
        }
        match term {
            BvTerm::BinOp { lhs, rhs, width, .. } => {
                if b.term_width(lhs) != width || b.term_width(rhs) != width {
                    return Err(report(format_args!("term {i} has mismatched binary operand widths")));
                }
            }
            BvTerm::Ite { then_v, else_v, width, .. } => {
                if b.term_width(then_v) != width || b.term_width(else_v) != width {
                    return Err(report(format_args!("term {i} has mismatched ite branch widths")));
                }
            }
            BvTerm::ZExt { inner, to_width } | BvTerm::SExt { inner, to_width } => {
                if to_width < b.term_width(inner) {
                    return Err(report(format_args!("term {i} narrows with an extension")));
                }
            }
            BvTerm::Trunc { inner, to_width } => {
                if to_width > b.term_width(inner) {
                    return Err(report(format_args!("term {i} widens with a truncation")));
                }
            }
            BvTerm::Var { .. } | BvTerm::Const { .. } | BvTerm::UnOp { .. } => {}
        }
    }
    for (i, &(pred, _)) in b.preds.iter().enumerate() {
        if let BvPred::Cmp { lhs, rhs, .. } = pred {
            if b.term_width(lhs) != b.term_width(rhs) {
                return Err(report(format_args!("pred {i} compares mismatched bitvector widths")));
            }
        }
    }
    Ok(goal)
}

pub fn prove_bv<'a>(b: &BvBuilder<'a>, opts: BvOpts, alloc: Alloc<'a>) -> BvVerdict<'a> {
    with alloc = alloc {
        let goal = match validate_builder(b, |args| format_scratch(alloc, args)) {
            Ok(g) => g,
            Err(reason) => return BvVerdict::Refused { reason },
        };

        let mut blaster = BitBlaster::new_in(b, opts.max_vars, alloc);
        for &assume in b.assumes.as_slice() {
            let Some(w) = blaster.blast_pred(b, assume) else {
                return BvVerdict::Refused { reason: Guarded::from_str("invalid bit-blaster reference") };
            };
            blaster.assert_true(w);
        }
        let Some(goal_wire) = blaster.blast_pred(b, goal) else {
            return BvVerdict::Refused { reason: Guarded::from_str("invalid bit-blaster goal reference") };
        };
        blaster.assert_true(goal_wire.not());

        if blaster.overflowed {
            return BvVerdict::Refused {
                reason: format_scratch(
                    alloc,
                    format_args!(
                        "bit-blaster exceeded max_vars ({}) or LRAT variable/clause limits",
                        opts.max_vars
                    ),
                ),
            };
        }

        let num_vars = blaster.num_vars;
        let num_orig_clauses = count32(blaster.clause_spans.len());

        let solver = CdclSolver::new_in(
            num_vars,
            blaster.clause_lits.as_slice(),
            blaster.clause_spans.as_slice(),
            alloc,
        );

        match solver.solve(opts.max_conflicts) {
            SolveOutcome::Invalid(reason) => BvVerdict::Refused {
                reason: Guarded::from_str(reason),
            },
            SolveOutcome::Unsat { lrat_text: raw_lrat_text, conflicts } => {
                let raw = raw_lrat_text.as_str();
                let mut lrat_text = guard(String::with_capacity(raw.len()), alloc);
                let trim_stats = match trim_lrat_proof(num_orig_clauses, raw, |ch| lrat_text.get_mut().push(ch)) {
                    Ok(stats) => stats,
                    Err(err) => {
                        return BvVerdict::Refused {
                            reason: format_scratch(
                                alloc,
                                format_args!(
                                    "internal error: backward-mark lrat-trim failed on emitted proof: {}",
                                    err.as_str()
                                ),
                            ),
                        };
                    }
                };
                // Emit directly into the certificate only when a proof is available.
                let cap = blaster.clause_lits.len().min(4096) * 6 + 32;
                let mut cnf_text = guard(String::with_capacity(cap), alloc);
                if blaster.write_dimacs(|ch| cnf_text.get_mut().push(ch)).is_none() {
                    return BvVerdict::Refused { reason: Guarded::from_str("invalid DIMACS clause span") };
                }
                // Neither the solver nor the backward trimmer is trusted.
                let num_proof_steps = match verify_lrat_text(cnf_text.as_str(), lrat_text.as_str()) {
                    Ok(steps) if steps == trim_stats.trimmed_steps => steps,
                    Ok(_) => return BvVerdict::Refused {
                        reason: Guarded::from_str("LRAT replay disagrees with trimmed step count"),
                    },
                    Err(err) => {
                        return BvVerdict::Refused {
                            reason: format_scratch(
                                alloc,
                                format_args!(
                                    "internal error: trimmed LRAT proof failed independent TCB check: {}",
                                    err.as_str()
                                ),
                            ),
                        };
                    }
                };
                BvVerdict::Proved(LratCert {
                    num_vars,
                    num_orig_clauses,
                    num_proof_steps,
                    trim_stats,
                    cnf_text,
                    lrat_text,
                    fresh_verified: true,
                    conflicts,
                })
            }
            SolveOutcome::Sat(model) => {
                let mut bv_env = guard(Vec::with_capacity(b.bv_var_widths.len().min(4096)), alloc);
                let mut bv_values = guard(Vec::with_capacity(b.bv_var_widths.len().min(4096)), alloc);
                for (i, &width) in b.bv_var_widths.iter().enumerate() {
                    let Some(bv) = blaster.bv_var_bits.as_slice().get(i) else {
                        return BvVerdict::Refused { reason: Guarded::from_str("missing bitvector wires") };
                    };
                    let mut val = 0u64;
                    for (bit, wire) in bv.bits.iter().take(usize::from(width)).enumerate() {
                        let Some(is_true) = wire.model_value(model.as_slice()) else {
                            return BvVerdict::Refused { reason: Guarded::from_str("missing model bit") };
                        };
                        if is_true {
                            val |= 1u64 << bit;
                        }
                    }
                    bv_env.get_mut().push(val);
                    let Some(name) = b.bv_var_names.as_slice().get(i)
                        .and_then(|range| b.names.as_str().get(range.clone()))
                    else {
                        return BvVerdict::Refused { reason: Guarded::from_str("invalid bitvector name") };
                    };
                    let name = Guarded::from_str(name);
                    bv_values.get_mut().push((name, width, val));
                }
                let mut bool_env = guard(Vec::with_capacity(b.bool_var_names.len().min(4096)), alloc);
                let mut bool_values = guard(Vec::with_capacity(b.bool_var_names.len().min(4096)), alloc);
                for (i, range) in b.bool_var_names.iter().enumerate() {
                    let Some(w) = blaster.bool_var_wires.as_slice().get(i) else {
                        return BvVerdict::Refused { reason: Guarded::from_str("missing boolean wire") };
                    };
                    let Some(val) = w.model_value(model.as_slice()) else {
                        return BvVerdict::Refused { reason: Guarded::from_str("missing boolean model value") };
                    };
                    bool_env.get_mut().push(val);
                    let Some(name) = b.names.as_str().get(range.clone()) else {
                        return BvVerdict::Refused { reason: Guarded::from_str("invalid boolean name") };
                    };
                    let name = Guarded::from_str(name);
                    bool_values.get_mut().push((name, val));
                }
                // Self-check the counterexample against the exact concrete evaluator.
                for &assume in b.assumes.as_slice() {
                    if !b.eval_pred(assume, bv_env.as_slice(), bool_env.as_slice()) {
                        return BvVerdict::Refused {
                            reason: format_scratch(
                                alloc,
                                format_args!(
                                    "internal error: SAT model violated assumption under concrete eval_pred"
                                ),
                            ),
                        };
                    }
                }
                if b.eval_pred(goal, bv_env.as_slice(), bool_env.as_slice()) {
                    return BvVerdict::Refused {
                        reason: format_scratch(
                            alloc,
                            format_args!(
                                "internal error: SAT model satisfied goal under concrete eval_pred"
                            ),
                        ),
                    };
                }
                BvVerdict::Refuted(BvCounterexample { bv_values, bool_values })
            }
            SolveOutcome::BudgetExceeded { conflicts } => BvVerdict::BudgetExceeded { conflicts },
        }
    }
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;
    use blaze_own::cap::String;

    use crate::guarded::guard;

    use super::{
        BvBinOp, BvBuilder, BvCmp, BvOpts, BvUnOp, BvVerdict, prove_bv, trim_lrat_for_cnf,
        trim_lrat_proof, verify_lrat_text,
    };

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn solve_with_watches(alloc: Alloc<'_>) {
        use super::{CdclSolver, Lit, SolveOutcome};

        // The unit clause forces propagation to move a watch while its old list is detached.
        let lits = [Lit::pos(0), Lit::pos(1), Lit::pos(2), Lit::neg(0)];
        let solver = CdclSolver::new_in(3, &lits, &[(0, 3), (3, 1)], alloc);
        assert!(matches!(solver.solve(16), SolveOutcome::Sat(_)));
    }

    #[test]
    fn watch_lists_are_released_on_success() {
        let counting = blaze_own::testing::Counting::new(alloc());
        let erased = blaze_own::Erased::new(&counting);
        solve_with_watches(erased.handle());
        counting.assert_empty();
        // Each event needs its own unwind boundary below. Detect changes to the allocation trace.
        assert_eq!(counting.allocations(), 22);
    }

    #[cfg(panic = "unwind")]
    mod watch_lists_are_released_on_each_allocation_failure {
        use blaze_own::testing::{Counting, FailAt};
        use super::{Alloc, alloc, solve_with_watches};

        struct CheckRelease {
            fail: FailAt<Counting<Alloc<'static>>>,
            at: usize,
        }

        impl Drop for CheckRelease {
            fn drop(&mut self) {
                self.fail.inner().assert_empty();
                assert_eq!(self.fail.seen(), self.at + 1);
            }
        }

        fn refuse(at: usize) {
            let check = CheckRelease { fail: FailAt::at(Counting::new(alloc()), at), at };
            let erased = blaze_own::Erased::new(&check.fail);
            solve_with_watches(erased.handle());
        }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn watches() { refuse(0); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn clause_lits() { refuse(1); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn clauses() { refuse(2); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn assigns() { refuse(3); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn saved_phase() { refuse(4); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn level() { refuse(5); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn reason() { refuse(6); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn trail() { refuse(7); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn trail_pos() { refuse(8); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn activity() { refuse(9); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn heap() { refuse(10); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn heap_positions() { refuse(11); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn seen() { refuse(12); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn min_status() { refuse(13); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn kept_mark() { refuse(14); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn elim_mark() { refuse(15); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn lrat_text() { refuse(16); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn first_watch() { refuse(17); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn second_watch() { refuse(18); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn detached_watch() { refuse(19); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn trail_limits() { refuse(20); }

        #[test]
        #[should_panic(expected = "the allocator refused")]
        fn model() { refuse(21); }
    }

    #[test]
    fn lrat_bounds_header_allocations_and_step_ids() {
        let a = alloc();
        with alloc = a {
            for (cnf, reason) in [
                ("p cnf 4000001 0", "CNF exceeds checker limits"),
                ("p cnf 1 16000001", "CNF exceeds checker limits"),
                ("p cnf 1 1000", "CNF too short"),
                ("p cnf 1 0\n0", "CNF has more than"),
            ] {
                let err = verify_lrat_text(cnf, "").expect_err("invalid CNF");
                assert!(err.as_str().starts_with(reason));
            }
            // Deletions bypass the per-addition gap check but still need an absolute cap.
            let cnf = "p cnf 1 2\n1 0\n-1 0\n";
            assert!(verify_lrat_text(cnf, "16000000 d 0\n3 0 1 2 0").is_ok());
            assert!(verify_lrat_text(cnf, "16000001 d 0\n3 0 1 2 0").is_err());
        }
    }

    #[test]
    fn lrat_rejects_overflowing_and_out_of_pool_hint_ranges() {
        let a = alloc();
        with alloc = a {
            for span in [(u32::MAX, 1), (0, 1)] {
                let mut clauses = guard(super::Vec::new(), a);
                clauses.get_mut().push(None);
                clauses.get_mut().push(Some(span));
                let pool = guard(super::Vec::new(), a);
                let err = super::verify_lrat_unsat(0, 1, pool, clauses, "2 0 1 0")
                    .expect_err("bad hint span");
                assert!(err.as_str().contains("invalid literal range"));
            }
        }
    }

    #[test]
    fn rejects_bad_edges_and_handles_incomplete_environments() {
        let a = alloc();
        let mut b = BvBuilder::new_in(a);
        let x = b.add_bv_var("x", 64);
        let p = b.add_bool_var("p");
        assert_eq!(b.eval_term(x, &[], &[]), 0);
        assert!(!b.eval_pred(p, &[], &[]));
        let negated = b.pred_not(p);
        assert!(!b.eval_pred(negated, &[0], &[]));
        assert_eq!(b.term_width(super::BvId(u32::MAX)), 0);
        b.set_goal(super::PredId(u32::MAX));
        assert!(matches!(prove_bv(&b, BvOpts::default_fast(), a), BvVerdict::Refused { .. }));
        b.set_goal(p);
        // Refuse a self-reference even when the invalid node is not the goal.
        let bad = b.pred_not(super::PredId(2));
        assert!(!b.eval_pred(bad, &[], &[]));
        assert!(matches!(prove_bv(&b, BvOpts::default_fast(), a), BvVerdict::Refused { .. }));
    }

    #[test]
    fn lrat_checker_accepts_valid_proof_and_rejects_planted_tampering() {
        let a = alloc();
        // Unsatisfiable 2-var CNF:
        // (1)  1  2 0
        // (2)  1 -2 0
        // (3) -1  2 0
        // (4) -1 -2 0
        let cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        let valid_lrat = "\
5 1 0 1 2 0
5 d 1 2 0
6 -1 0 3 4 0
7 0 5 6 0
";
        let verify = |proof: &str| with alloc = a { verify_lrat_text(cnf, proof) };
        let steps = verify(valid_lrat)
            .unwrap_or_else(|err| panic!("valid LRAT proof must pass: {}", err.as_str()));
        assert_eq!(steps, 3);

        // Tamper 1: flip a hint ID to a deleted clause.
        let bad_deleted_hint = "\
5 1 0 1 2 0
5 d 1 2 0
6 -1 0 3 4 0
7 0 1 6 0
";
        assert!(verify(bad_deleted_hint).is_err());

        // Tamper 2: drop a required hint.
        let dropped_hint = "\
5 1 0 1 0
6 -1 0 3 4 0
7 0 5 6 0
";
        assert!(verify(dropped_hint).is_err());

        // Tamper 3: corrupt a literal in a derived clause.
        let bad_lit = "\
5 2 0 1 2 0
6 -1 0 3 4 0
7 0 5 6 0
";
        assert!(verify(bad_lit).is_err());

        // Tamper 4: omit final empty clause.
        let no_empty = "\
5 1 0 1 2 0
6 -1 0 3 4 0
";
        assert!(verify(no_empty).is_err());

        // Tamper 5: tautological clause attempt.
        let tautology = "\
5 1 -1 0 1 0
6 0 5 0
";
        assert!(verify(tautology).is_err());
    }

    #[test]
    fn proves_64bit_wrapping_identities_with_lrat() {
        let a = alloc();
        let opts = BvOpts::default_fast();

        // 1. (x + y) - y == x
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 64);
            let y = b.add_bv_var("y", 64);
            let sum = b.bv_bin(BvBinOp::Add, x, y);
            let diff = b.bv_bin(BvBinOp::Sub, sum, y);
            let eq = b.cmp(BvCmp::Eq, diff, x);
            b.set_goal(eq);
            match prove_bv(&b, opts, a) {
                BvVerdict::Proved(cert) => {
                    assert!(cert.fresh_verified);
                    assert!(cert.num_proof_steps >= 1);
                }
                other => panic!("expected (x + y) - y == x proved, got {other:?}"),
            }
        }

        // 2. (x ^ y) ^ y == x
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 64);
            let y = b.add_bv_var("y", 64);
            let xy = b.bv_bin(BvBinOp::BitXor, x, y);
            let xyy = b.bv_bin(BvBinOp::BitXor, xy, y);
            let eq = b.cmp(BvCmp::Eq, xyy, x);
            b.set_goal(eq);
            match prove_bv(&b, opts, a) {
                BvVerdict::Proved(cert) => assert!(cert.fresh_verified),
                other => panic!("expected (x ^ y) ^ y == x proved, got {other:?}"),
            }
        }

        // 3. (x & y) | (x & !y) == x
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 64);
            let y = b.add_bv_var("y", 64);
            let ny = b.bv_un(BvUnOp::Not, y);
            let lhs = b.bv_bin(BvBinOp::BitAnd, x, y);
            let rhs = b.bv_bin(BvBinOp::BitAnd, x, ny);
            let combined = b.bv_bin(BvBinOp::BitOr, lhs, rhs);
            let eq = b.cmp(BvCmp::Eq, combined, x);
            b.set_goal(eq);
            match prove_bv(&b, opts, a) {
                BvVerdict::Proved(cert) => assert!(cert.fresh_verified),
                other => panic!("expected (x & y) | (x & !y) == x proved, got {other:?}"),
            }
        }

        // 4. x - x == 0
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 64);
            let zero = b.bv_const(0, 64);
            let diff = b.bv_bin(BvBinOp::Sub, x, x);
            let eq = b.cmp(BvCmp::Eq, diff, zero);
            b.set_goal(eq);
            match prove_bv(&b, opts, a) {
                BvVerdict::Proved(cert) => assert!(cert.fresh_verified),
                other => panic!("expected x - x == 0 proved, got {other:?}"),
            }
        }

        // 5. x * 2 == x + x
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 64);
            let two = b.bv_const(2, 64);
            let mul2 = b.bv_bin(BvBinOp::Mul, x, two);
            let add2 = b.bv_bin(BvBinOp::Add, x, x);
            let eq = b.cmp(BvCmp::Eq, mul2, add2);
            b.set_goal(eq);
            match prove_bv(&b, opts, a) {
                BvVerdict::Proved(cert) => assert!(cert.fresh_verified),
                other => panic!("expected x * 2 == x + x proved, got {other:?}"),
            }
        }

        // 6. x << 1 == x + x
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 64);
            let one = b.bv_const(1, 64);
            let shl1 = b.bv_bin(BvBinOp::Shl, x, one);
            let add2 = b.bv_bin(BvBinOp::Add, x, x);
            let eq = b.cmp(BvCmp::Eq, shl1, add2);
            b.set_goal(eq);
            match prove_bv(&b, opts, a) {
                BvVerdict::Proved(cert) => assert!(cert.fresh_verified),
                other => panic!("expected x << 1 == x + x proved, got {other:?}"),
            }
        }
    }

    #[test]
    fn catches_exact_u32_overflow_and_proves_guarded_next() {
        let a = alloc();
        let opts = BvOpts::default_fast();

        // Unguarded: x: u32 => x + 1 > x MUST be refuted with x == u32::MAX.
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 32);
            let one = b.bv_const(1, 32);
            let next = b.bv_bin(BvBinOp::Add, x, one);
            let gt = b.cmp(BvCmp::Ugt, next, x);
            b.set_goal(gt);
            match prove_bv(&b, opts, a) {
                BvVerdict::Refuted(ce) => {
                    let [(name, width, value)] = ce.bv_values.as_slice() else { panic!("expected one bitvector") };
                    assert_eq!(name.as_str(), "x");
                    assert_eq!(*width, 32);
                    assert_eq!(*value, u64::from(u32::MAX));
                }
                other => panic!("expected u32::MAX counterexample, got {other:?}"),
            }
        }

        // Guarded: x: u32, x < 10 => x + 1 > x MUST be proved with fresh LRAT verification.
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 32);
            let one = b.bv_const(1, 32);
            let ten = b.bv_const(10, 32);
            let lt10 = b.cmp(BvCmp::Ult, x, ten);
            b.add_assume(lt10);
            let next = b.bv_bin(BvBinOp::Add, x, one);
            let gt = b.cmp(BvCmp::Ugt, next, x);
            b.set_goal(gt);
            match prove_bv(&b, opts, a) {
                BvVerdict::Proved(cert) => assert!(cert.fresh_verified),
                other => panic!("expected guarded x < 10 => x + 1 > x proved, got {other:?}"),
            }
        }
    }

    #[test]
    fn proves_u32_half_contract_exact() {
        let a = alloc();
        let mut b = BvBuilder::new_in(a);
        let x = b.add_bv_var("x", 32);
        let zero = b.bv_const(0, 32);
        let two = b.bv_const(2, 32);
        let rem2 = b.bv_bin(BvBinOp::URem, x, two);
        let even = b.cmp(BvCmp::Eq, rem2, zero);
        b.add_assume(even);
        let half = b.bv_bin(BvBinOp::UDiv, x, two);
        let back = b.bv_bin(BvBinOp::Mul, half, two);
        let goal = b.cmp(BvCmp::Eq, back, x);
        b.set_goal(goal);

        match prove_bv(&b, BvOpts::default_fast(), a) {
            BvVerdict::Proved(cert) => {
                assert!(cert.fresh_verified);
                assert!(cert.num_proof_steps >= 1);
            }
            other => panic!("expected half contract proved, got {other:?}"),
        }
    }

    #[test]
    fn proves_signed_comparisons_and_catches_i32_min_negation() {
        let a = alloc();
        let opts = BvOpts::default_fast();

        // Unguarded: x: i32, x < 0 => -x > 0 MUST be refuted with x == i32::MIN (0x8000_0000).
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 32);
            let zero = b.bv_const(0, 32);
            let neg_cond = b.cmp(BvCmp::Slt, x, zero);
            b.add_assume(neg_cond);
            let neg_x = b.bv_un(BvUnOp::Neg, x);
            let pos_goal = b.cmp(BvCmp::Sgt, neg_x, zero);
            b.set_goal(pos_goal);
            match prove_bv(&b, opts, a) {
                BvVerdict::Refuted(ce) => {
                    let [(_, _, value)] = ce.bv_values.as_slice() else { panic!("expected one bitvector") };
                    assert_eq!(*value, 0x8000_0000);
                }
                other => panic!("expected i32::MIN counterexample, got {other:?}"),
            }
        }

        // Guarded: x: i32, x < 0 && x != i32::MIN => -x > 0 MUST be proved.
        {
            let mut b = BvBuilder::new_in(a);
            let x = b.add_bv_var("x", 32);
            let zero = b.bv_const(0, 32);
            let i32_min = b.bv_const(0x8000_0000, 32);
            let neg_cond = b.cmp(BvCmp::Slt, x, zero);
            let not_min = b.cmp(BvCmp::Ne, x, i32_min);
            let assume = b.pred_and(neg_cond, not_min);
            b.add_assume(assume);
            let neg_x = b.bv_un(BvUnOp::Neg, x);
            let pos_goal = b.cmp(BvCmp::Sgt, neg_x, zero);
            b.set_goal(pos_goal);
            match prove_bv(&b, opts, a) {
                BvVerdict::Proved(cert) => assert!(cert.fresh_verified),
                other => panic!("expected guarded signed negation proved, got {other:?}"),
            }
        }
    }

    #[test]
    fn proves_non_power_of_two_div_rem_identity() {
        let a = alloc();
        let mut b = BvBuilder::new_in(a);
        let x = b.add_bv_var("x", 8);
        let y = b.add_bv_var("y", 8);
        let zero = b.bv_const(0, 8);
        let y_nz = b.cmp(BvCmp::Ne, y, zero);
        b.add_assume(y_nz);
        let q = b.bv_bin(BvBinOp::UDiv, x, y);
        let r = b.bv_bin(BvBinOp::URem, x, y);
        let qy = b.bv_bin(BvBinOp::Mul, q, y);
        let recon = b.bv_bin(BvBinOp::Add, qy, r);
        let eq = b.cmp(BvCmp::Eq, recon, x);
        b.set_goal(eq);

        match prove_bv(&b, BvOpts::default_fast(), a) {
            BvVerdict::Proved(cert) => {
                assert!(cert.fresh_verified);
                assert!(cert.num_proof_steps >= 1);
                assert_eq!(cert.num_proof_steps, cert.trim_stats.trimmed_steps);
                assert!(cert.trim_stats.trimmed_steps <= cert.trim_stats.original_steps);
            }
            other => panic!("expected 8-bit div/rem identity proved, got {other:?}"),
        }
    }

    #[test]
    fn lrat_trim_shrinks_synthetic_redundant_proof_and_passes_zero_tcb_checker() {
        let a = alloc();
        let cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        // Valid 7-step LRAT proof containing 4 dead/redundant steps (5, 7, 8, 11) + a delete line.
        let redundant_lrat = "\
5 2 0 1 3 0
6 1 0 1 2 0
7 1 2 0 5 0
7 d 5 7 0
8 -2 0 2 4 0
9 -1 0 3 4 0
10 0 6 9 0
11 0 6 9 0
";
        with alloc = a {
            let orig_checked = verify_lrat_text(cnf, redundant_lrat)
                .unwrap_or_else(|err| panic!("untrimmed proof must pass TCB: {}", err.as_str()));
            assert_eq!(orig_checked, 7);

            let mut trimmed = guard(String::new(), a);
            let stats = trim_lrat_proof(4, redundant_lrat, |ch| trimmed.get_mut().push(ch))
                .unwrap_or_else(|err| panic!("lrat-trim must succeed: {}", err.as_str()));
            assert_eq!(stats.original_steps, 7);
            assert_eq!(stats.trimmed_steps, 3);
            assert!(
                stats.trimmed_steps < stats.original_steps,
                "trimmed steps ({}) must be strictly fewer than original ({})",
                stats.trimmed_steps,
                stats.original_steps
            );
            assert!(
                trimmed.len() < redundant_lrat.len(),
                "trimmed LRAT bytes ({}) must shrink below untrimmed ({})",
                trimmed.len(),
                redundant_lrat.len()
            );

            let trimmed_checked = verify_lrat_text(cnf, trimmed.as_str())
                .unwrap_or_else(|err| {
                    panic!("trimmed proof must pass unmodified zero-TCB LRAT checker: {}", err.as_str())
                });
            assert_eq!(trimmed_checked, stats.trimmed_steps);

            // `trim_lrat_for_cnf` must agree and be idempotent on an already-trimmed proof.
            let mut trimmed_via_cnf = guard(String::new(), a);
            let cnf_stats = trim_lrat_for_cnf(cnf, redundant_lrat, |ch| trimmed_via_cnf.get_mut().push(ch))
                .unwrap_or_else(|err| panic!("trim_lrat_for_cnf must succeed: {}", err.as_str()));
            assert_eq!(cnf_stats, stats);
            assert_eq!(trimmed_via_cnf.as_str(), trimmed.as_str());

            let mut retrimmed = guard(String::new(), a);
            let retrim_stats = trim_lrat_proof(4, trimmed.as_str(), |ch| retrimmed.get_mut().push(ch))
                .unwrap_or_else(|err| panic!("re-trimming must be idempotent: {}", err.as_str()));
            assert_eq!(retrim_stats.original_steps, 3);
            assert_eq!(retrim_stats.trimmed_steps, 3);
            assert_eq!(retrimmed.as_str(), trimmed.as_str());
        }
    }

    #[test]
    fn prove_bv_emits_trimmed_lrat_verified_by_zero_tcb_checker() {
        let a = alloc();
        let mut b = BvBuilder::new_in(a);
        // Nontrivial 16-bit wrapping identity exercising CDCL conflict learning + lrat-trim.
        let x = b.add_bv_var("x", 16);
        let y = b.add_bv_var("y", 16);
        let sum = b.bv_bin(BvBinOp::Add, x, y);
        let diff = b.bv_bin(BvBinOp::Sub, sum, y);
        let eq = b.cmp(BvCmp::Eq, diff, x);
        b.set_goal(eq);

        match prove_bv(&b, BvOpts::default_fast(), a) {
            BvVerdict::Proved(cert) => {
                assert!(cert.fresh_verified);
                assert!(cert.trim_stats.trimmed_steps >= 1);
                assert_eq!(cert.num_proof_steps, cert.trim_stats.trimmed_steps);
                assert!(cert.trim_stats.trimmed_steps <= cert.trim_stats.original_steps);
                let checked = with alloc = a {
                    verify_lrat_text(cert.cnf_text.as_str(), cert.lrat_text.as_str())
                }
                .unwrap_or_else(|err| {
                    panic!("trimmed prove_bv LRAT must pass unmodified TCB checker: {}", err.as_str())
                });
                assert_eq!(checked, cert.trim_stats.trimmed_steps);
            }
            other => panic!("expected 16-bit (x + y) - y == x proved, got {other:?}"),
        }
    }
}
