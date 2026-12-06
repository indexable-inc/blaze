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
//!    [`verify_lrat_text`] on the emitted CNF + LRAT text when `opts.verify_fresh` is set.

use blaze_int::{Int, idx, len32};
use blaze_own::{AString, AVec, Alloc, format_in};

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

pub struct BvBuilder<'a> {
    alloc: Alloc<'a>,
    bv_var_names: AVec<'a, AString<'a>>,
    bv_var_widths: AVec<'a, u8>,
    bool_var_names: AVec<'a, AString<'a>>,
    terms: AVec<'a, BvTerm>,
    preds: AVec<'a, BvPred>,
    assumes: AVec<'a, PredId>,
    goal: Option<PredId>,
}

impl<'a> BvBuilder<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            bv_var_names: AVec::new_in(alloc),
            bv_var_widths: AVec::new_in(alloc),
            bool_var_names: AVec::new_in(alloc),
            terms: AVec::new_in(alloc),
            preds: AVec::new_in(alloc),
            assumes: AVec::new_in(alloc),
            goal: None,
        }
    }

    pub fn add_bv_var(&mut self, name: &str, width: u8) -> BvId {
        let var_idx = count32(self.bv_var_names.len());
        let owned_name = AString::from_str_in(name, self.alloc);
        self.bv_var_names.push(owned_name);
        self.bv_var_widths.push(width);
        self.push_term(BvTerm::Var { idx: var_idx, width })
    }

    pub fn add_bool_var(&mut self, name: &str) -> PredId {
        let var_idx = count32(self.bool_var_names.len());
        let owned_name = AString::from_str_in(name, self.alloc);
        self.bool_var_names.push(owned_name);
        self.push_pred(BvPred::BoolVar(var_idx))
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
        self.assumes.push(p);
    }

    pub fn set_goal(&mut self, p: PredId) {
        self.goal = Some(p);
    }

    pub fn term_width(&self, id: BvId) -> u8 {
        match self.terms[idx(id.0)] {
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
        match self.terms[idx(id.0)] {
            BvTerm::Var { idx: v, width } => bv_env[idx(v)] & width_mask(width),
            BvTerm::Const { val, width } => val & width_mask(width),
            BvTerm::BinOp { op, lhs, rhs, width } => {
                let mask = width_mask(width);
                let a = self.eval_term(lhs, bv_env, bool_env) & mask;
                let b = self.eval_term(rhs, bv_env, bool_env) & mask;
                match op {
                    BvBinOp::Add => a.wrapping_add(b) & mask,
                    BvBinOp::Sub => a.wrapping_sub(b) & mask,
                    BvBinOp::Mul => a.wrapping_mul(b) & mask,
                    BvBinOp::UDiv => {
                        if b == 0 {
                            0
                        } else {
                            (a / b) & mask
                        }
                    }
                    BvBinOp::URem => {
                        if b == 0 {
                            a
                        } else {
                            (a % b) & mask
                        }
                    }
                    BvBinOp::BitAnd => (a & b) & mask,
                    BvBinOp::BitOr => (a | b) & mask,
                    BvBinOp::BitXor => (a ^ b) & mask,
                    BvBinOp::Shl => {
                        if b >= u64::from(width) {
                            0
                        } else {
                            let shift: u32 = b.truncate_to();
                            a.wrapping_shl(shift) & mask
                        }
                    }
                    BvBinOp::LShr => {
                        if b >= u64::from(width) {
                            0
                        } else {
                            let shift: u32 = b.truncate_to();
                            a.wrapping_shr(shift) & mask
                        }
                    }
                    BvBinOp::AShr => {
                        let sign_set = width > 0 && ((a >> (width - 1)) & 1) != 0;
                        if b >= u64::from(width) {
                            if sign_set { mask } else { 0 }
                        } else {
                            let shift: u32 = b.truncate_to();
                            let signed = sign_extend_u64(a, width);
                            (signed >> shift).cast_unsigned() & mask
                        }
                    }
                }
            }
            BvTerm::UnOp { op, inner, width } => {
                let mask = width_mask(width);
                let a = self.eval_term(inner, bv_env, bool_env) & mask;
                match op {
                    BvUnOp::Not => (!a) & mask,
                    BvUnOp::Neg => a.wrapping_neg() & mask,
                }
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
                sign_extend_u64(a, in_w).cast_unsigned() & width_mask(to_width)
            }
            BvTerm::Trunc { inner, to_width } => {
                self.eval_term(inner, bv_env, bool_env) & width_mask(to_width)
            }
        }
    }

    pub fn eval_pred(&self, id: PredId, bv_env: &[u64], bool_env: &[bool]) -> bool {
        match self.preds[idx(id.0)] {
            BvPred::BoolVar(v) => bool_env[idx(v)],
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
                let w = self.term_width(lhs);
                let mask = width_mask(w);
                let a = self.eval_term(lhs, bv_env, bool_env) & mask;
                let b = self.eval_term(rhs, bv_env, bool_env) & mask;
                match op {
                    BvCmp::Eq => a == b,
                    BvCmp::Ne => a != b,
                    BvCmp::Ult => a < b,
                    BvCmp::Ule => a <= b,
                    BvCmp::Ugt => a > b,
                    BvCmp::Uge => a >= b,
                    BvCmp::Slt => sign_extend_u64(a, w) < sign_extend_u64(b, w),
                    BvCmp::Sle => sign_extend_u64(a, w) <= sign_extend_u64(b, w),
                    BvCmp::Sgt => sign_extend_u64(a, w) > sign_extend_u64(b, w),
                    BvCmp::Sge => sign_extend_u64(a, w) >= sign_extend_u64(b, w),
                }
            }
        }
    }

    fn push_term(&mut self, term: BvTerm) -> BvId {
        let id = count32(self.terms.len());
        self.terms.push(term);
        BvId(id)
    }

    fn push_pred(&mut self, pred: BvPred) -> PredId {
        let id = count32(self.preds.len());
        self.preds.push(pred);
        PredId(id)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BvOpts {
    pub max_conflicts: u32,
    pub max_vars: u32,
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
    pub cnf_text: AString<'a>,
    pub lrat_text: AString<'a>,
    pub fresh_verified: bool,
    pub conflicts: u32,
}

#[derive(Debug)]
pub struct BvCounterexample<'a> {
    pub bv_values: AVec<'a, (AString<'a>, u8, u64)>,
    pub bool_values: AVec<'a, (AString<'a>, bool)>,
}

#[derive(Debug)]
pub enum BvVerdict<'a> {
    Proved(LratCert<'a>),
    Refuted(BvCounterexample<'a>),
    BudgetExceeded { conflicts: u32 },
    Refused { reason: AString<'a> },
}

#[inline]
const fn width_mask(width: u8) -> u64 {
    if width >= 64 {
        u64::MAX
    } else if width == 0 {
        0
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
const fn sign_extend_u64(val: u64, from_width: u8) -> i64 {
    if from_width == 0 {
        return 0;
    }
    let mask = width_mask(from_width);
    let masked = val & mask;
    if from_width >= 64 {
        return masked.cast_signed();
    }
    let sign_bit = 1u64 << (from_width - 1);
    if (masked & sign_bit) != 0 {
        (masked | !mask).cast_signed()
    } else {
        masked.cast_signed()
    }
}

#[inline]
fn count32(len: usize) -> u32 {
    match len32(len) {
        Ok(n) => n,
        Err(e) => e.stop(),
    }
}

// =================================================================================================
// === TCB START: Independent LRAT/RUP Checker (Zero Search, Zero Heuristics) ===
// =================================================================================================

/// Maximum clause ID gap in a single LRAT step (guards against OOM on corrupt inputs).
const MAX_LRAT_ID_GAP: u32 = 1_048_576;

/// Independent trusted LRAT/RUP proof verifier over standard DIMACS CNF and LRAT proof text.
/// Returns `Ok(steps_verified)` iff every addition passes RUP and derives the empty clause `[]`.
pub fn verify_lrat_text<'a>(
    cnf_text: &str,
    lrat_text: &str,
    alloc: Alloc<'a>,
) -> Result<u32, AString<'a>> {
    let mut num_vars: Option<u32> = None;
    let mut declared_clauses: u32 = 0;
    let mut lit_pool: AVec<'a, i32> = AVec::new_in(alloc);
    let mut clauses: AVec<'a, Option<(u32, u32)>> = AVec::new_in(alloc);
    clauses.push(None); // 1-indexed ClauseIds
    let mut cur_start: u32 = 0;
    let mut in_clause = false;

    for raw_line in cnf_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            if num_vars.is_some() {
                return Err(format_in!(alloc, "duplicate DIMACS header"));
            }
            let mut it = line.split_ascii_whitespace();
            let (p_tok, cnf_tok, v_tok, c_tok) = (it.next(), it.next(), it.next(), it.next());
            if p_tok != Some("p") || cnf_tok != Some("cnf") || it.next().is_some() {
                return Err(format_in!(alloc, "malformed DIMACS header: {line}"));
            }
            let nv = parse_u32_tok(v_tok, alloc)?;
            let nc = parse_u32_tok(c_tok, alloc)?;
            if nv > i32::MAX.cast_unsigned() {
                return Err(format_in!(alloc, "CNF num_vars {nv} exceeds i32::MAX"));
            }
            num_vars = Some(nv);
            declared_clauses = nc;
            clauses.reserve(idx(nc));
            continue;
        }
        let Some(nv) = num_vars else {
            return Err(format_in!(alloc, "CNF literals appeared before `p cnf` header"));
        };
        for tok in line.split_ascii_whitespace() {
            let lit = parse_i32_tok(Some(tok), alloc)?;
            if lit == 0 {
                let end = count32(lit_pool.len());
                clauses.push(Some((cur_start, end - cur_start)));
                cur_start = end;
                in_clause = false;
            } else {
                let var = lit.unsigned_abs();
                if var == 0 || var > nv {
                    return Err(format_in!(alloc, "CNF literal {lit} out of range 1..={nv}"));
                }
                lit_pool.push(lit);
                in_clause = true;
            }
        }
    }
    if in_clause {
        return Err(format_in!(alloc, "unterminated clause at end of CNF"));
    }
    let Some(nv) = num_vars else {
        return Err(format_in!(alloc, "missing `p cnf` header"));
    };
    let parsed_clauses = count32(clauses.len()) - 1;
    if parsed_clauses != declared_clauses {
        return Err(format_in!(alloc, "CNF declared {declared_clauses} clauses, found {parsed_clauses}"));
    }
    verify_lrat_unsat(nv, parsed_clauses, lit_pool, clauses, lrat_text, alloc)
}

fn verify_lrat_unsat<'a>(
    num_vars: u32,
    num_orig_clauses: u32,
    mut lit_pool: AVec<'a, i32>,
    mut clauses: AVec<'a, Option<(u32, u32)>>,
    lrat_text: &str,
    alloc: Alloc<'a>,
) -> Result<u32, AString<'a>> {
    let mut vals: AVec<'a, i8> = AVec::from_elem_in(0i8, idx(num_vars) + 1, alloc);
    let mut trail: AVec<'a, u32> = AVec::new_in(alloc);
    let mut step_lits: AVec<'a, i32> = AVec::new_in(alloc);
    let mut step_hints: AVec<'a, u32> = AVec::new_in(alloc);
    let mut max_id = num_orig_clauses;
    let mut steps_verified: u32 = 0;
    let mut derived_empty = false;

    for raw_line in lrat_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let mut it = line.split_ascii_whitespace();
        let id = parse_u32_tok(it.next(), alloc)?;
        if id == 0 {
            return Err(format_in!(alloc, "LRAT step ID must be positive"));
        }
        let Some(second) = it.next() else {
            return Err(format_in!(alloc, "truncated LRAT line for step {id}"));
        };
        if second == "d" {
            let mut saw_zero = false;
            for tok in it.by_ref() {
                let del_id = parse_u32_tok(Some(tok), alloc)?;
                if del_id == 0 {
                    saw_zero = true;
                    break;
                }
                if idx(del_id) >= clauses.len() || clauses[idx(del_id)].is_none() {
                    return Err(format_in!(alloc, "LRAT delete {id}: inactive clause {del_id}"));
                }
                clauses[idx(del_id)] = None;
            }
            if !saw_zero || it.next().is_some() {
                return Err(format_in!(alloc, "LRAT delete {id}: malformed terminator"));
            }
            continue;
        }

        if id <= max_id || id - max_id > MAX_LRAT_ID_GAP {
            return Err(format_in!(alloc, "LRAT clause ID {id} invalid (max {max_id})"));
        }

        step_lits.clear();
        step_hints.clear();
        let mut saw_clause_zero = false;
        for tok in core::iter::once(second).chain(it.by_ref()) {
            let lit = parse_i32_tok(Some(tok), alloc)?;
            if lit == 0 {
                saw_clause_zero = true;
                break;
            }
            let var = lit.unsigned_abs();
            if var == 0 || var > num_vars {
                return Err(format_in!(alloc, "LRAT literal {lit} out of range"));
            }
            step_lits.push(lit);
        }
        if !saw_clause_zero {
            return Err(format_in!(alloc, "LRAT step {id} missing clause terminator 0"));
        }

        let mut saw_hint_zero = false;
        for tok in it.by_ref() {
            let h = parse_i32_tok(Some(tok), alloc)?;
            if h == 0 {
                saw_hint_zero = true;
                break;
            }
            if h < 0 {
                return Err(format_in!(alloc, "LRAT step {id}: RAT hint {h} unsupported"));
            }
            step_hints.push(h.cast_unsigned());
        }
        if !saw_hint_zero || it.next().is_some() {
            return Err(format_in!(alloc, "LRAT step {id}: malformed hint list"));
        }

        // RUP check: assume every literal in `step_lits` is FALSE and verify conflict via hints.
        trail.clear();
        for &lit in step_lits.as_slice() {
            let v = tcb_lit_val(&vals, lit);
            if v == 1 {
                tcb_undo(&mut vals, &mut trail);
                return Err(format_in!(alloc, "LRAT step {id}: tautological literal pair"));
            }
            if v == 0 {
                tcb_assign(&mut vals, &mut trail, -lit);
            }
        }

        let mut conflict = false;
        for &hint_id in step_hints.as_slice() {
            if conflict {
                tcb_undo(&mut vals, &mut trail);
                return Err(format_in!(alloc, "LRAT step {id}: extra hint after conflict"));
            }
            let Some((start, len)) =
                (if idx(hint_id) < clauses.len() { clauses[idx(hint_id)] } else { None })
            else {
                tcb_undo(&mut vals, &mut trail);
                return Err(format_in!(alloc, "LRAT step {id}: missing hint clause {hint_id}"));
            };
            let mut unit_lit: i32 = 0;
            let mut unassigned: u32 = 0;
            for &hlit in &lit_pool.as_slice()[idx(start)..idx(start + len)] {
                let v = tcb_lit_val(&vals, hlit);
                if v == 1 {
                    tcb_undo(&mut vals, &mut trail);
                    return Err(format_in!(alloc, "LRAT step {id}: satisfied hint {hint_id}"));
                }
                if v == 0 {
                    if unassigned == 0 {
                        unit_lit = hlit;
                        unassigned = 1;
                    } else if hlit != unit_lit {
                        tcb_undo(&mut vals, &mut trail);
                        return Err(format_in!(alloc, "LRAT step {id}: non-unit hint {hint_id}"));
                    }
                }
            }
            if unassigned == 0 {
                conflict = true;
            } else {
                tcb_assign(&mut vals, &mut trail, unit_lit);
            }
        }
        tcb_undo(&mut vals, &mut trail);
        if !conflict {
            return Err(format_in!(alloc, "LRAT step {id}: RUP did not reach conflict"));
        }

        while clauses.len() <= idx(id) {
            clauses.push(None);
        }
        let start = count32(lit_pool.len());
        for &lit in step_lits.as_slice() {
            lit_pool.push(lit);
        }
        clauses[idx(id)] = Some((start, count32(step_lits.len())));
        max_id = id;
        steps_verified += 1;
        if step_lits.is_empty() {
            derived_empty = true;
        }
    }

    if !derived_empty {
        return Err(format_in!(alloc, "LRAT proof did not derive the empty clause"));
    }
    Ok(steps_verified)
}

#[inline]
fn tcb_lit_val(vals: &[i8], lit: i32) -> i8 {
    let v = vals[idx(lit.unsigned_abs())];
    if lit > 0 { v } else { -v }
}

#[inline]
fn tcb_assign(vals: &mut [i8], trail: &mut AVec<'_, u32>, lit: i32) {
    let var = lit.unsigned_abs();
    vals[idx(var)] = if lit > 0 { 1 } else { -1 };
    trail.push(var);
}

#[inline]
fn tcb_undo(vals: &mut [i8], trail: &mut AVec<'_, u32>) {
    for &var in trail.as_slice() {
        vals[idx(var)] = 0;
    }
    trail.clear();
}

fn parse_u32_tok<'a>(tok: Option<&str>, alloc: Alloc<'a>) -> Result<u32, AString<'a>> {
    match tok {
        Some(s) => s.parse::<u32>().map_err(|_| format_in!(alloc, "invalid u32 `{s}`")),
        None => Err(format_in!(alloc, "unexpected end of line expecting u32")),
    }
}

fn parse_i32_tok<'a>(tok: Option<&str>, alloc: Alloc<'a>) -> Result<i32, AString<'a>> {
    match tok {
        Some(s) => s.parse::<i32>().map_err(|_| format_in!(alloc, "invalid i32 `{s}`")),
        None => Err(format_in!(alloc, "unexpected end of line expecting i32")),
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
fn parse_dimacs_clause_count<'a>(cnf_text: &str, alloc: Alloc<'a>) -> Result<u32, AString<'a>> {
    for raw_line in cnf_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            let mut it = line.split_ascii_whitespace();
            let (p_tok, cnf_tok, v_tok, c_tok) = (it.next(), it.next(), it.next(), it.next());
            if p_tok != Some("p") || cnf_tok != Some("cnf") || it.next().is_some() {
                return Err(format_in!(alloc, "malformed DIMACS header: {line}"));
            }
            let _nv = parse_u32_tok(v_tok, alloc)?;
            return parse_u32_tok(c_tok, alloc);
        }
        return Err(format_in!(alloc, "CNF literals appeared before `p cnf` header"));
    }
    Err(format_in!(alloc, "missing `p cnf` header"))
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
pub fn trim_lrat_proof<'a>(
    num_orig_clauses: u32,
    lrat_text: &str,
    alloc: Alloc<'a>,
) -> Result<(AString<'a>, LratTrimStats), AString<'a>> {
    let mut lit_pool: AVec<'a, i32> = AVec::new_in(alloc);
    let mut hint_pool: AVec<'a, u32> = AVec::new_in(alloc);
    let mut steps: AVec<'a, ParsedLratStep> = AVec::new_in(alloc);
    let mut max_id = num_orig_clauses;
    let mut first_empty_step: Option<usize> = None;

    for raw_line in lrat_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let mut it = line.split_ascii_whitespace();
        let id = parse_u32_tok(it.next(), alloc)?;
        if id == 0 {
            return Err(format_in!(alloc, "trim_lrat_proof: LRAT step ID must be positive"));
        }
        let Some(second) = it.next() else {
            return Err(format_in!(alloc, "trim_lrat_proof: truncated LRAT line for step {id}"));
        };
        if second == "d" {
            let mut saw_zero = false;
            for tok in it.by_ref() {
                let del_id = parse_u32_tok(Some(tok), alloc)?;
                if del_id == 0 {
                    saw_zero = true;
                    break;
                }
            }
            if !saw_zero || it.next().is_some() {
                return Err(format_in!(
                    alloc,
                    "trim_lrat_proof: LRAT delete {id}: malformed terminator"
                ));
            }
            continue;
        }

        if id <= max_id || id - max_id > MAX_LRAT_ID_GAP {
            return Err(format_in!(
                alloc,
                "trim_lrat_proof: LRAT clause ID {id} invalid (max {max_id})"
            ));
        }

        let lit_start = count32(lit_pool.len());
        let mut saw_clause_zero = false;
        for tok in core::iter::once(second).chain(it.by_ref()) {
            let lit = parse_i32_tok(Some(tok), alloc)?;
            if lit == 0 {
                saw_clause_zero = true;
                break;
            }
            lit_pool.push(lit);
        }
        if !saw_clause_zero {
            return Err(format_in!(
                alloc,
                "trim_lrat_proof: LRAT step {id} missing clause terminator 0"
            ));
        }
        let lit_len = count32(lit_pool.len()) - lit_start;

        let hint_start = count32(hint_pool.len());
        let mut saw_hint_zero = false;
        for tok in it.by_ref() {
            let h = parse_i32_tok(Some(tok), alloc)?;
            if h == 0 {
                saw_hint_zero = true;
                break;
            }
            if h < 0 {
                return Err(format_in!(
                    alloc,
                    "trim_lrat_proof: LRAT step {id}: RAT hint {h} unsupported"
                ));
            }
            hint_pool.push(h.cast_unsigned());
        }
        if !saw_hint_zero || it.next().is_some() {
            return Err(format_in!(
                alloc,
                "trim_lrat_proof: LRAT step {id}: malformed hint list"
            ));
        }
        let hint_len = count32(hint_pool.len()) - hint_start;

        let step_idx = steps.len();
        steps.push(ParsedLratStep { orig_id: id, lit_start, lit_len, hint_start, hint_len });
        max_id = id;
        if lit_len == 0 && first_empty_step.is_none() {
            first_empty_step = Some(step_idx);
        }
    }

    let original_steps = count32(steps.len());
    let Some(empty_idx) = first_empty_step else {
        return Err(format_in!(
            alloc,
            "trim_lrat_proof: LRAT proof did not derive the empty clause"
        ));
    };

    // Backward-mark reachable derived clauses starting from the first empty-clause derivation.
    let mut used: AVec<'a, bool> = AVec::from_elem_in(false, empty_idx + 1, alloc);
    let mut work: AVec<'a, usize> = AVec::new_in(alloc);
    if let Some(slot) = used.get_mut(empty_idx) {
        *slot = true;
    }
    work.push(empty_idx);

    while let Some(si) = work.pop() {
        let Some(&step) = steps.get(si) else {
            return Err(AString::from_str_in("trim_lrat_proof: step index out of bounds", alloc));
        };
        let h_start = idx(step.hint_start);
        let h_end = h_start + idx(step.hint_len);
        let Some(hints) = hint_pool.as_slice().get(h_start..h_end) else {
            return Err(AString::from_str_in("trim_lrat_proof: hint slice out of bounds", alloc));
        };
        let prefix = steps.as_slice().get(..si).unwrap_or(&[]);
        for &h in hints {
            if h <= num_orig_clauses {
                continue;
            }
            let Ok(dep_idx) = prefix.binary_search_by_key(&h, |s| s.orig_id) else {
                return Err(format_in!(
                    alloc,
                    "trim_lrat_proof: step {} references missing or non-preceding hint clause {h}",
                    step.orig_id
                ));
            };
            if let Some(slot) = used.get_mut(dep_idx)
                && !*slot
            {
                *slot = true;
                work.push(dep_idx);
            }
        }
    }

    // Assign dense sequential clause IDs starting at `num_orig_clauses + 1`.
    let mut new_ids: AVec<'a, u32> = AVec::from_elem_in(0u32, empty_idx + 1, alloc);
    let mut next_id = num_orig_clauses;
    let mut trimmed_steps: u32 = 0;
    for (&is_used, id_slot) in used.iter().zip(new_ids.iter_mut()) {
        if is_used {
            let Some(assigned) = next_id.checked_add(1) else {
                return Err(format_in!(alloc, "trim_lrat_proof: LRAT clause ID overflow"));
            };
            next_id = assigned;
            *id_slot = assigned;
            trimmed_steps += 1;
        }
    }

    let mut out = AString::with_capacity_in(lrat_text.len(), alloc);
    for (si, ((&is_used, &new_id), &step)) in
        used.iter().zip(new_ids.iter()).zip(steps.iter()).enumerate()
    {
        if !is_used {
            continue;
        }
        push_u32(&mut out, new_id);
        out.push(' ');
        let l_start = idx(step.lit_start);
        let l_end = l_start + idx(step.lit_len);
        let Some(lits) = lit_pool.as_slice().get(l_start..l_end) else {
            return Err(AString::from_str_in("trim_lrat_proof: literal slice out of bounds", alloc));
        };
        for &lit in lits {
            push_i32(&mut out, lit);
            out.push(' ');
        }
        out.push_str("0 ");
        let h_start = idx(step.hint_start);
        let h_end = h_start + idx(step.hint_len);
        let Some(hints) = hint_pool.as_slice().get(h_start..h_end) else {
            return Err(AString::from_str_in("trim_lrat_proof: hint slice out of bounds", alloc));
        };
        let prefix = steps.as_slice().get(..si).unwrap_or(&[]);
        for &h in hints {
            let mapped = if h <= num_orig_clauses {
                h
            } else {
                let Ok(dep_idx) = prefix.binary_search_by_key(&h, |s| s.orig_id) else {
                    return Err(AString::from_str_in(
                        "trim_lrat_proof: marked derived hint must precede step",
                        alloc,
                    ));
                };
                let Some(&mapped_id) = new_ids.get(dep_idx) else {
                    return Err(AString::from_str_in(
                        "trim_lrat_proof: mapped hint index out of bounds",
                        alloc,
                    ));
                };
                mapped_id
            };
            push_u32(&mut out, mapped);
            out.push(' ');
        }
        out.push_str("0\n");
    }

    Ok((out, LratTrimStats { original_steps, trimmed_steps }))
}

/// Convenience wrapper around [`trim_lrat_proof`] that reads `num_orig_clauses` directly from
/// `cnf_text`'s DIMACS `p cnf` header.
pub fn trim_lrat_for_cnf<'a>(
    cnf_text: &str,
    lrat_text: &str,
    alloc: Alloc<'a>,
) -> Result<(AString<'a>, LratTrimStats), AString<'a>> {
    let num_orig_clauses = parse_dimacs_clause_count(cnf_text, alloc)?;
    trim_lrat_proof(num_orig_clauses, lrat_text, alloc)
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
        let v = (self.var() + 1).cast_signed();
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
    const fn as_lit(self) -> Option<Lit> {
        if self.0 >= Self::TRUE.0 { None } else { Some(Lit(self.0)) }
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
        for i in 0..w {
            if ((val >> i) & 1) != 0 {
                out.bits[i] = Wire::TRUE;
            }
        }
        out
    }

    #[inline]
    fn as_const(&self) -> Option<u64> {
        let mut val = 0u64;
        let w = usize::from(self.width);
        for i in 0..w {
            match self.bits[i].as_const() {
                Some(true) => val |= 1u64 << i,
                Some(false) => {}
                None => return None,
            }
        }
        Some(val)
    }
}

fn push_u32(out: &mut AString<'_>, mut n: u32) {
    if n == 0 {
        out.push('0');
        return;
    }
    let mut buf = [0u8; 10];
    let mut i = 0usize;
    while n > 0 {
        let digit = (n % 10).truncate_to::<u8>();
        buf[i] = b'0' + digit;
        n /= 10;
        i += 1;
    }
    while i > 0 {
        i -= 1;
        out.push(char::from(buf[i]));
    }
}

fn push_i32(out: &mut AString<'_>, n: i32) {
    if n < 0 {
        out.push('-');
    }
    push_u32(out, n.unsigned_abs());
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
    keys: AVec<'a, GateKey>,
    vals: AVec<'a, Lit>,
    len: usize,
}

impl<'a> GateTable<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        let cap = 1024usize;
        Self {
            alloc,
            keys: AVec::from_elem_in(GateKey::EMPTY, cap, alloc),
            vals: AVec::from_elem_in(Lit(0), cap, alloc),
            len: 0,
        }
    }

    fn get(&self, key: GateKey) -> Option<Lit> {
        let mask = self.keys.len() - 1;
        let mut slot = key.hash() & mask;
        loop {
            let existing = self.keys[slot];
            if existing.tag == 0 {
                return None;
            }
            if existing == key {
                return Some(self.vals[slot]);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, key: GateKey, val: Lit) {
        if (self.len + 1) * 10 >= self.keys.len() * 7 {
            self.grow();
        }
        let mask = self.keys.len() - 1;
        let mut slot = key.hash() & mask;
        loop {
            let existing = self.keys[slot];
            if existing.tag == 0 {
                self.keys[slot] = key;
                self.vals[slot] = val;
                self.len += 1;
                return;
            }
            if existing == key {
                self.vals[slot] = val;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow(&mut self) {
        let new_cap = self.keys.len() * 2;
        let mut new_keys = AVec::from_elem_in(GateKey::EMPTY, new_cap, self.alloc);
        let mut new_vals = AVec::from_elem_in(Lit(0), new_cap, self.alloc);
        let mask = new_cap - 1;
        for i in 0..self.keys.len() {
            let k = self.keys[i];
            if k.tag == 0 {
                continue;
            }
            let mut slot = k.hash() & mask;
            while new_keys[slot].tag != 0 {
                slot = (slot + 1) & mask;
            }
            new_keys[slot] = k;
            new_vals[slot] = self.vals[i];
        }
        self.keys = new_keys;
        self.vals = new_vals;
    }
}

// =================================================================================================
// Exact 2's-Complement Bit-Blaster (AIG / Tseitin CNF)
// =================================================================================================

struct BitBlaster<'a> {
    alloc: Alloc<'a>,
    max_vars: u32,
    num_vars: u32,
    clause_lits: AVec<'a, Lit>,
    clause_spans: AVec<'a, (u32, u32)>,
    gates: GateTable<'a>,
    bv_var_bits: AVec<'a, BitVec>,
    bool_var_wires: AVec<'a, Wire>,
    term_memo: AVec<'a, Option<BitVec>>,
    pred_memo: AVec<'a, Option<Wire>>,
    divrem_cache: AVec<'a, (BvId, BvId, BitVec, BitVec)>,
    overflow_error: Option<AString<'a>>,
}

impl<'a> BitBlaster<'a> {
    fn new_in(b: &BvBuilder<'_>, max_vars: u32, alloc: Alloc<'a>) -> Self {
        let num_bv = b.bv_var_widths.len();
        let num_bool = b.bool_var_names.len();
        let mut bb = Self {
            alloc,
            max_vars,
            num_vars: 0,
            clause_lits: AVec::new_in(alloc),
            clause_spans: AVec::new_in(alloc),
            gates: GateTable::new_in(alloc),
            bv_var_bits: AVec::with_capacity_in(num_bv, alloc),
            bool_var_wires: AVec::with_capacity_in(num_bool, alloc),
            term_memo: AVec::from_elem_in(None, b.terms.len(), alloc),
            pred_memo: AVec::from_elem_in(None, b.preds.len(), alloc),
            divrem_cache: AVec::new_in(alloc),
            overflow_error: None,
        };
        for i in 0..num_bv {
            let width = b.bv_var_widths[i];
            let mut bv = BitVec::zero(width);
            let w = usize::from(width);
            for bit in 0..w {
                let lit = bb.fresh_lit();
                bv.bits[bit] = Wire::from_lit(lit);
            }
            bb.bv_var_bits.push(bv);
        }
        for _ in 0..num_bool {
            let lit = bb.fresh_lit();
            bb.bool_var_wires.push(Wire::from_lit(lit));
        }
        bb
    }

    fn fresh_lit(&mut self) -> Lit {
        if self.num_vars >= self.max_vars {
            if self.overflow_error.is_none() {
                self.overflow_error = Some(format_in!(
                    self.alloc,
                    "bit-blaster exceeded max_vars limit ({})",
                    self.max_vars
                ));
            }
            return Lit::pos(0);
        }
        let v = self.num_vars;
        self.num_vars += 1;
        Lit::pos(v)
    }

    fn emit_clause(&mut self, lits: &[Lit]) {
        if self.overflow_error.is_some() {
            return;
        }
        let start = count32(self.clause_lits.len());
        let mut count: u32 = 0;
        for &l in lits {
            let mut dup = false;
            for k in 0..count {
                let prev = self.clause_lits[idx(start + k)];
                if prev == l {
                    dup = true;
                    break;
                }
                if prev == l.not() {
                    // Tautological clause: discard completely.
                    self.clause_lits.truncate(idx(start));
                    return;
                }
            }
            if !dup {
                self.clause_lits.push(l);
                count += 1;
            }
        }
        self.clause_spans.push((start, count));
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
            None => {
                if let Some(lit) = w.as_lit() {
                    self.emit_clause(&[lit]);
                }
            }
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
        let la = a.as_lit().expect("non-const wire");
        let lb = b.as_lit().expect("non-const wire");
        let (x, y) = if la.0 <= lb.0 { (la, lb) } else { (lb, la) };
        let key = GateKey { tag: 1, a: x.0, b: y.0, c: 0 };
        if let Some(z) = self.gates.get(key) {
            return Wire::from_lit(z);
        }
        let z = self.fresh_lit();
        self.gates.insert(key, z);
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
        let la = a.as_lit().expect("non-const wire");
        let lb = b.as_lit().expect("non-const wire");
        let flip = la.is_neg() ^ lb.is_neg();
        let pa = Lit::pos(la.var());
        let pb = Lit::pos(lb.var());
        let (x, y) = if pa.0 <= pb.0 { (pa, pb) } else { (pb, pa) };
        let key = GateKey { tag: 2, a: x.0, b: y.0, c: 0 };
        let z = if let Some(cached) = self.gates.get(key) {
            cached
        } else {
            let fresh = self.fresh_lit();
            self.gates.insert(key, fresh);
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
        let lc = c.as_lit().expect("non-const cond");
        let lt = t.as_lit().expect("non-const then");
        let le = e.as_lit().expect("non-const else");
        let (nc, nt, ne) = if lc.is_neg() { (lc.not(), le, lt) } else { (lc, lt, le) };
        let key = GateKey { tag: 3, a: nc.0, b: nt.0, c: ne.0 };
        if let Some(cached) = self.gates.get(key) {
            return Wire::from_lit(cached);
        }
        let z = self.fresh_lit();
        self.gates.insert(key, z);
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
        let mut arr = [
            a.as_lit().expect("non-const"),
            b.as_lit().expect("non-const"),
            c.as_lit().expect("non-const"),
        ];
        if arr[0].0 > arr[1].0 {
            arr.swap(0, 1);
        }
        if arr[1].0 > arr[2].0 {
            arr.swap(1, 2);
        }
        if arr[0].0 > arr[1].0 {
            arr.swap(0, 1);
        }
        let key = GateKey { tag: 4, a: arr[0].0, b: arr[1].0, c: arr[2].0 };
        if let Some(cached) = self.gates.get(key) {
            return Wire::from_lit(cached);
        }
        let z = self.fresh_lit();
        self.gates.insert(key, z);
        self.emit_clause(&[arr[0].not(), arr[1].not(), z]);
        self.emit_clause(&[arr[0].not(), arr[2].not(), z]);
        self.emit_clause(&[arr[1].not(), arr[2].not(), z]);
        self.emit_clause(&[arr[0], arr[1], z.not()]);
        self.emit_clause(&[arr[0], arr[2], z.not()]);
        self.emit_clause(&[arr[1], arr[2], z.not()]);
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
        for i in 0..w {
            let (s, c) = self.mk_full_adder(a.bits[i], b.bits[i], carry);
            out.bits[i] = s;
            carry = c;
        }
        (out, carry)
    }

    fn bv_not(&self, a: BitVec) -> BitVec {
        let mut out = BitVec::zero(a.width);
        let w = usize::from(a.width);
        for i in 0..w {
            out.bits[i] = a.bits[i].not();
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
        if shift < w {
            for j in shift..w {
                out.bits[j] = a.bits[j - shift];
            }
        }
        out
    }

    fn bv_lshr_const(&self, a: BitVec, shift: usize) -> BitVec {
        let mut out = BitVec::zero(a.width);
        let w = usize::from(a.width);
        if shift < w {
            for j in 0..(w - shift) {
                out.bits[j] = a.bits[j + shift];
            }
        }
        out
    }

    fn bv_ashr_const(&self, a: BitVec, shift: usize) -> BitVec {
        let mut out = BitVec::zero(a.width);
        let w = usize::from(a.width);
        let sign = a.bits[w - 1];
        for j in 0..w {
            out.bits[j] = if shift < w && j + shift < w { a.bits[j + shift] } else { sign };
        }
        out
    }

    fn bv_shift(&mut self, op: BvBinOp, a: BitVec, b: BitVec) -> BitVec {
        let w = usize::from(a.width);
        let w_u64 = u64::from(a.width);
        if let Some(k) = b.as_const() {
            let shift = if k >= w_u64 { w } else { idx(k.truncate_to::<u32>()) };
            return match op {
                BvBinOp::Shl => self.bv_shl_const(a, shift),
                BvBinOp::LShr => self.bv_lshr_const(a, shift),
                BvBinOp::AShr => self.bv_ashr_const(a, shift),
                BvBinOp::Add
                | BvBinOp::Sub
                | BvBinOp::Mul
                | BvBinOp::UDiv
                | BvBinOp::URem
                | BvBinOp::BitAnd
                | BvBinOp::BitOr
                | BvBinOp::BitXor => unreachable!("non-shift op in bv_shift"),
            };
        }
        let mut s_bits: usize = 0;
        while (1usize << s_bits) < w {
            s_bits += 1;
        }
        let w_const = BitVec::from_const(w_u64, a.width);
        let in_range = self.bv_ult(b, w_const);
        let ovf = in_range.not();
        let sign = a.bits[w - 1];
        let mut cur = a;
        for stage in 0..s_bits {
            let step = 1usize << stage;
            let sel = b.bits[stage];
            let mut next = BitVec::zero(a.width);
            for j in 0..w {
                let shifted = match op {
                    BvBinOp::Shl => {
                        if j >= step {
                            cur.bits[j - step]
                        } else {
                            Wire::FALSE
                        }
                    }
                    BvBinOp::LShr => {
                        if j + step < w {
                            cur.bits[j + step]
                        } else {
                            Wire::FALSE
                        }
                    }
                    BvBinOp::AShr => {
                        if j + step < w {
                            cur.bits[j + step]
                        } else {
                            sign
                        }
                    }
                    BvBinOp::Add
                    | BvBinOp::Sub
                    | BvBinOp::Mul
                    | BvBinOp::UDiv
                    | BvBinOp::URem
                    | BvBinOp::BitAnd
                    | BvBinOp::BitOr
                    | BvBinOp::BitXor => unreachable!("non-shift op in bv_shift"),
                };
                next.bits[j] = self.mk_ite(sel, shifted, cur.bits[j]);
            }
            cur = next;
        }
        let fill = if op == BvBinOp::AShr { sign } else { Wire::FALSE };
        let mut out = BitVec::zero(a.width);
        for j in 0..w {
            out.bits[j] = self.mk_ite(ovf, fill, cur.bits[j]);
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
        for i in 0..w {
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
        for i in 0..w {
            let mut partial = BitVec::zero(a.width);
            for j in i..w {
                partial.bits[j] = self.mk_and(a.bits[j - i], b.bits[i]);
            }
            let (sum, _) = self.bv_add(acc, partial, Wire::FALSE);
            acc = sum;
        }
        acc
    }

    fn bv_udiv_urem(&mut self, lhs: BvId, rhs: BvId, a: BitVec, b: BitVec) -> (BitVec, BitVec) {
        for i in 0..self.divrem_cache.len() {
            let (cl, cr, cq, crem) = self.divrem_cache[i];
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
                for j in 0..k.min(w) {
                    r.bits[j] = a.bits[j];
                }
                (q, r)
            } else {
                self.bv_restoring_divrem(a, b, false)
            }
        } else {
            self.bv_restoring_divrem(a, b, true)
        };
        self.divrem_cache.push((lhs, rhs, q_res, r_res));
        (q_res, r_res)
    }

    fn bv_restoring_divrem(&mut self, a: BitVec, b: BitVec, check_zero: bool) -> (BitVec, BitVec) {
        let w = usize::from(a.width);
        let mut q = BitVec::zero(a.width);
        let mut rem = BitVec::zero(a.width);
        // Perform `w` restoring division steps using a (w + 1)-bit subtractor (`cand - b_ext`).
        let mut b_not_ext = [Wire::TRUE; 65];
        for j in 0..w {
            b_not_ext[j] = b.bits[j].not();
        }
        for rev_i in 0..w {
            let bit_idx = w - 1 - rev_i;
            let mut cand = [Wire::FALSE; 65];
            cand[0] = a.bits[bit_idx];
            for j in 0..w {
                cand[j + 1] = rem.bits[j];
            }
            let mut diff = [Wire::FALSE; 65];
            let mut carry = Wire::TRUE;
            for j in 0..=w {
                let (s, c) = self.mk_full_adder(cand[j], b_not_ext[j], carry);
                diff[j] = s;
                carry = c;
            }
            // `carry == TRUE` iff `cand >= zext(b, w + 1)`.
            q.bits[bit_idx] = carry;
            let mut next_rem = BitVec::zero(a.width);
            for j in 0..w {
                next_rem.bits[j] = self.mk_ite(carry, diff[j], cand[j]);
            }
            rem = next_rem;
        }

        if !check_zero {
            return (q, rem);
        }
        // Handle `b == 0` -> `UDiv(a, 0) = 0`, `URem(a, 0) = a`.
        let mut any_b = Wire::FALSE;
        for j in 0..w {
            any_b = self.mk_or(any_b, b.bits[j]);
        }
        let b_is_zero = any_b.not();
        let mut q_final = BitVec::zero(a.width);
        let mut r_final = BitVec::zero(a.width);
        for j in 0..w {
            q_final.bits[j] = self.mk_and(any_b, q.bits[j]);
            r_final.bits[j] = self.mk_ite(b_is_zero, a.bits[j], rem.bits[j]);
        }
        (q_final, r_final)
    }

    fn bv_eq(&mut self, a: BitVec, b: BitVec) -> Wire {
        let w = usize::from(a.width);
        let mut acc = [Wire::TRUE; 64];
        for i in 0..w {
            acc[i] = self.mk_xor(a.bits[i], b.bits[i]).not();
        }
        // Balanced reduction tree keeps circuit depth O(log w).
        let mut count = w;
        while count > 1 {
            let mut next = 0usize;
            let mut i = 0usize;
            while i + 1 < count {
                acc[next] = self.mk_and(acc[i], acc[i + 1]);
                next += 1;
                i += 2;
            }
            if i < count {
                acc[next] = acc[i];
                next += 1;
            }
            count = next;
        }
        if w == 0 { Wire::TRUE } else { acc[0] }
    }

    fn bv_ult(&mut self, a: BitVec, b: BitVec) -> Wire {
        let w = usize::from(a.width);
        let mut borrow = Wire::FALSE;
        for i in 0..w {
            borrow = self.mk_maj(a.bits[i].not(), b.bits[i], borrow);
        }
        borrow
    }

    fn bv_slt(&mut self, mut a: BitVec, mut b: BitVec) -> Wire {
        let msb = usize::from(a.width) - 1;
        a.bits[msb] = a.bits[msb].not();
        b.bits[msb] = b.bits[msb].not();
        self.bv_ult(a, b)
    }

    fn blast_term(&mut self, b: &BvBuilder<'_>, id: BvId) -> BitVec {
        if let Some(cached) = self.term_memo[idx(id.0)] {
            return cached;
        }
        let res = match b.terms[idx(id.0)] {
            BvTerm::Var { idx: v, .. } => self.bv_var_bits[idx(v)],
            BvTerm::Const { val, width } => BitVec::from_const(val, width),
            BvTerm::BinOp { op, lhs, rhs, width } => {
                let a = self.blast_term(b, lhs);
                let rhs_bv = self.blast_term(b, rhs);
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
                        for i in 0..usize::from(width) {
                            out.bits[i] = self.mk_and(a.bits[i], rhs_bv.bits[i]);
                        }
                        out
                    }
                    BvBinOp::BitOr => {
                        let mut out = BitVec::zero(width);
                        for i in 0..usize::from(width) {
                            out.bits[i] = self.mk_or(a.bits[i], rhs_bv.bits[i]);
                        }
                        out
                    }
                    BvBinOp::BitXor => {
                        let mut out = BitVec::zero(width);
                        for i in 0..usize::from(width) {
                            out.bits[i] = self.mk_xor(a.bits[i], rhs_bv.bits[i]);
                        }
                        out
                    }
                    BvBinOp::Shl | BvBinOp::LShr | BvBinOp::AShr => {
                        self.bv_shift(op, a, rhs_bv)
                    }
                }
            }
            BvTerm::UnOp { op, inner, width } => {
                let a = self.blast_term(b, inner);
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
                let c = self.blast_pred(b, cond);
                let tv = self.blast_term(b, then_v);
                let ev = self.blast_term(b, else_v);
                let mut out = BitVec::zero(width);
                for i in 0..usize::from(width) {
                    out.bits[i] = self.mk_ite(c, tv.bits[i], ev.bits[i]);
                }
                out
            }
            BvTerm::ZExt { inner, to_width } => {
                let a = self.blast_term(b, inner);
                let mut out = BitVec::zero(to_width);
                let copy_n = usize::from(a.width.min(to_width));
                for i in 0..copy_n {
                    out.bits[i] = a.bits[i];
                }
                out
            }
            BvTerm::SExt { inner, to_width } => {
                let a = self.blast_term(b, inner);
                let mut out = BitVec::zero(to_width);
                let in_w = usize::from(a.width);
                let dst_w = usize::from(to_width);
                let sign = a.bits[in_w - 1];
                for i in 0..dst_w {
                    out.bits[i] = if i < in_w { a.bits[i] } else { sign };
                }
                out
            }
            BvTerm::Trunc { inner, to_width } => {
                let a = self.blast_term(b, inner);
                let mut out = BitVec::zero(to_width);
                let copy_n = usize::from(a.width.min(to_width));
                for i in 0..copy_n {
                    out.bits[i] = a.bits[i];
                }
                out
            }
        };
        self.term_memo[idx(id.0)] = Some(res);
        res
    }

    fn blast_pred(&mut self, b: &BvBuilder<'_>, id: PredId) -> Wire {
        if let Some(cached) = self.pred_memo[idx(id.0)] {
            return cached;
        }
        let res = match b.preds[idx(id.0)] {
            BvPred::BoolVar(v) => self.bool_var_wires[idx(v)],
            BvPred::Const(c) => Wire::from_bool(c),
            BvPred::Not(p) => self.blast_pred(b, p).not(),
            BvPred::And(a, rhs) => {
                let wa = self.blast_pred(b, a);
                let wb = self.blast_pred(b, rhs);
                self.mk_and(wa, wb)
            }
            BvPred::Or(a, rhs) => {
                let wa = self.blast_pred(b, a);
                let wb = self.blast_pred(b, rhs);
                self.mk_or(wa, wb)
            }
            BvPred::Xor(a, rhs) => {
                let wa = self.blast_pred(b, a);
                let wb = self.blast_pred(b, rhs);
                self.mk_xor(wa, wb)
            }
            BvPred::Implies(a, rhs) => {
                let wa = self.blast_pred(b, a);
                let wb = self.blast_pred(b, rhs);
                self.mk_or(wa.not(), wb)
            }
            BvPred::Iff(a, rhs) => {
                let wa = self.blast_pred(b, a);
                let wb = self.blast_pred(b, rhs);
                self.mk_xor(wa, wb).not()
            }
            BvPred::Cmp { op, lhs, rhs } => {
                let a = self.blast_term(b, lhs);
                let rhs_bv = self.blast_term(b, rhs);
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
        self.pred_memo[idx(id.0)] = Some(res);
        res
    }

    fn format_dimacs(&self) -> AString<'a> {
        let num_clauses = count32(self.clause_spans.len());
        let mut out = AString::with_capacity_in(self.clause_lits.len() * 6 + 32, self.alloc);
        out.push_str("p cnf ");
        push_u32(&mut out, self.num_vars);
        out.push(' ');
        push_u32(&mut out, num_clauses);
        out.push('\n');
        for &(start, len) in self.clause_spans.as_slice() {
            let slice = &self.clause_lits.as_slice()[idx(start)..idx(start + len)];
            for &lit in slice {
                push_i32(&mut out, lit.to_dimacs());
                out.push(' ');
            }
            out.push_str("0\n");
        }
        out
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
    heap: AVec<'a, u32>,
    pos: AVec<'a, u32>,
}

const NOT_IN_HEAP: u32 = u32::MAX;

impl<'a> VarHeap<'a> {
    fn new_in(num_vars: u32, alloc: Alloc<'a>) -> Self {
        let n = idx(num_vars);
        let mut heap = AVec::with_capacity_in(n, alloc);
        let mut pos = AVec::with_capacity_in(n, alloc);
        for v in 0..num_vars {
            heap.push(v);
            pos.push(v);
        }
        Self { heap, pos }
    }

    #[inline]
    fn in_heap(&self, v: u32) -> bool {
        self.pos[idx(v)] != NOT_IN_HEAP
    }

    fn insert(&mut self, v: u32, act: &[f64]) {
        if self.in_heap(v) {
            return;
        }
        let slot = count32(self.heap.len());
        self.heap.push(v);
        self.pos[idx(v)] = slot;
        self.sift_up(idx(slot), act);
    }

    fn increase(&mut self, v: u32, act: &[f64]) {
        let p = self.pos[idx(v)];
        if p != NOT_IN_HEAP {
            self.sift_up(idx(p), act);
        }
    }

    fn pop_max(&mut self, act: &[f64]) -> Option<u32> {
        if self.heap.is_empty() {
            return None;
        }
        let top = self.heap[0];
        let last = self.heap.pop().expect("non-empty heap");
        self.pos[idx(top)] = NOT_IN_HEAP;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[idx(last)] = 0;
            self.sift_down(0, act);
        }
        Some(top)
    }

    fn sift_up(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        let v_act = act[idx(v)];
        while i > 0 {
            let parent = (i - 1) >> 1;
            let pv = self.heap[parent];
            if v_act <= act[idx(pv)] {
                break;
            }
            self.heap[i] = pv;
            self.pos[idx(pv)] = count32(i);
            i = parent;
        }
        self.heap[i] = v;
        self.pos[idx(v)] = count32(i);
    }

    fn sift_down(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        let v_act = act[idx(v)];
        let len = self.heap.len();
        loop {
            let left = (i << 1) + 1;
            if left >= len {
                break;
            }
            let right = left + 1;
            let mut best = left;
            if right < len && act[idx(self.heap[right])] > act[idx(self.heap[left])] {
                best = right;
            }
            let bv = self.heap[best];
            if act[idx(bv)] <= v_act {
                break;
            }
            self.heap[i] = bv;
            self.pos[idx(bv)] = count32(i);
            i = best;
        }
        self.heap[i] = v;
        self.pos[idx(v)] = count32(i);
    }
}

enum SolveOutcome<'a> {
    Sat(AVec<'a, bool>),
    Unsat { lrat_text: AString<'a>, num_proof_steps: u32, conflicts: u32 },
    BudgetExceeded { conflicts: u32 },
}

struct CdclSolver<'a> {
    alloc: Alloc<'a>,
    num_vars: u32,
    clause_lits: AVec<'a, Lit>,
    clauses: AVec<'a, ClauseMeta>,
    watches: AVec<'a, AVec<'a, Watch>>,
    /// `0` = unassigned, `1` = positive literal TRUE, `-1` = positive literal FALSE.
    assigns: AVec<'a, i8>,
    saved_phase: AVec<'a, bool>,
    level: AVec<'a, u32>,
    reason: AVec<'a, Option<u32>>,
    trail: AVec<'a, Lit>,
    trail_pos: AVec<'a, u32>,
    trail_lim: AVec<'a, u32>,
    qhead: usize,
    activity: AVec<'a, f64>,
    var_inc: f64,
    order: VarHeap<'a>,
    // Analysis & LRAT hint scratch buffers (reused across conflicts, zero per-conflict allocs)
    seen: AVec<'a, bool>,
    seen_vars: AVec<'a, u32>,
    min_status: AVec<'a, u8>,
    min_touched: AVec<'a, u32>,
    kept_mark: AVec<'a, bool>,
    elim_mark: AVec<'a, bool>,
    elim_vars: AVec<'a, u32>,
    elim_work: AVec<'a, u32>,
    // LRAT output state
    next_lrat_id: u32,
    lrat_text: AString<'a>,
    num_proof_steps: u32,
    conflicts: u32,
    init_conflict: Option<u32>,
}

impl<'a> CdclSolver<'a> {
    fn new_in(
        num_vars: u32,
        orig_lits: &[Lit],
        orig_spans: &[(u32, u32)],
        alloc: Alloc<'a>,
    ) -> Self {
        let nv = idx(num_vars);
        let num_lits = nv * 2;
        let mut watches = AVec::with_capacity_in(num_lits, alloc);
        for _ in 0..num_lits {
            watches.push(AVec::new_in(alloc));
        }
        let mut solver = Self {
            alloc,
            num_vars,
            clause_lits: AVec::with_capacity_in(orig_lits.len() * 2 + 64, alloc),
            clauses: AVec::with_capacity_in(orig_spans.len() + 256, alloc),
            watches,
            assigns: AVec::from_elem_in(0i8, nv, alloc),
            saved_phase: AVec::from_elem_in(false, nv, alloc),
            level: AVec::from_elem_in(0u32, nv, alloc),
            reason: AVec::from_elem_in(None, nv, alloc),
            trail: AVec::with_capacity_in(nv, alloc),
            trail_pos: AVec::from_elem_in(0u32, nv, alloc),
            trail_lim: AVec::new_in(alloc),
            qhead: 0,
            activity: AVec::from_elem_in(0.0f64, nv, alloc),
            var_inc: 1.0,
            order: VarHeap::new_in(num_vars, alloc),
            seen: AVec::from_elem_in(false, nv, alloc),
            seen_vars: AVec::new_in(alloc),
            min_status: AVec::from_elem_in(0u8, nv, alloc),
            min_touched: AVec::new_in(alloc),
            kept_mark: AVec::from_elem_in(false, nv, alloc),
            elim_mark: AVec::from_elem_in(false, nv, alloc),
            elim_vars: AVec::new_in(alloc),
            elim_work: AVec::new_in(alloc),
            next_lrat_id: count32(orig_spans.len()) + 1,
            lrat_text: AString::with_capacity_in(4096, alloc),
            num_proof_steps: 0,
            conflicts: 0,
            init_conflict: None,
        };

        // Load all original clauses (1-based LRAT IDs) before running initial BCP.
        for (i, &(start, len)) in orig_spans.iter().enumerate() {
            let lrat_id = count32(i) + 1;
            let slice = &orig_lits[idx(start)..idx(start + len)];
            let c_start = count32(solver.clause_lits.len());
            for &lit in slice {
                solver.clause_lits.push(lit);
            }
            let c_idx = count32(solver.clauses.len());
            solver.clauses.push(ClauseMeta { start: c_start, len, lrat_id });
            if solver.init_conflict.is_some() {
                continue;
            }
            if len == 0 {
                solver.init_conflict = Some(c_idx);
            } else if len == 1 {
                let unit = slice[0];
                let v = solver.lit_val(unit);
                if v < 0 {
                    solver.init_conflict = Some(c_idx);
                } else if v == 0 {
                    solver.enqueue(unit, Some(c_idx));
                }
            } else {
                let l0 = slice[0];
                let l1 = slice[1];
                solver.watches[idx(l0.0)].push(Watch { clause: c_idx, blocker: l1 });
                solver.watches[idx(l1.0)].push(Watch { clause: c_idx, blocker: l0 });
            }
        }
        solver
    }

    #[inline]
    fn decision_level(&self) -> u32 {
        count32(self.trail_lim.len())
    }

    #[inline]
    fn lit_val(&self, lit: Lit) -> i8 {
        let v = self.assigns[idx(lit.var())];
        if lit.is_neg() { -v } else { v }
    }

    #[inline]
    fn enqueue(&mut self, lit: Lit, reason: Option<u32>) {
        let var = lit.var();
        let pos = count32(self.trail.len());
        self.assigns[idx(var)] = if lit.is_neg() { -1 } else { 1 };
        self.level[idx(var)] = self.decision_level();
        self.reason[idx(var)] = reason;
        self.trail_pos[idx(var)] = pos;
        self.trail.push(lit);
    }

    fn backtrack(&mut self, target_level: u32) {
        if self.decision_level() <= target_level {
            return;
        }
        let cut = idx(self.trail_lim[idx(target_level)]);
        while self.trail.len() > cut {
            let lit = self.trail.pop().expect("trail above cut");
            let var = lit.var();
            self.saved_phase[idx(var)] = !lit.is_neg();
            self.assigns[idx(var)] = 0;
            self.reason[idx(var)] = None;
            let act = self.activity.as_slice();
            self.order.insert(var, act);
        }
        self.qhead = cut;
        self.trail_lim.truncate(idx(target_level));
    }

    fn bump_var_activity(&mut self, v: u32) {
        let vi = idx(v);
        self.activity[vi] += self.var_inc;
        if self.activity[vi] > 1e100 {
            for a in self.activity.as_mut_slice() {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        let act = self.activity.as_slice();
        self.order.increase(v, act);
    }

    fn decay_var_activity(&mut self) {
        self.var_inc *= 1.0 / 0.95;
    }

    fn propagate(&mut self) -> Option<u32> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = p.not();
            let false_idx = idx(false_lit.0);
            let mut ws = core::mem::replace(&mut self.watches[false_idx], AVec::new_in(self.alloc));
            let mut i = 0usize;
            let mut j = 0usize;
            let mut conflict: Option<u32> = None;

            while i < ws.len() {
                let w = ws[i];
                i += 1;
                if self.lit_val(w.blocker) > 0 {
                    ws[j] = w;
                    j += 1;
                    continue;
                }
                let meta = self.clauses[idx(w.clause)];
                let start = idx(meta.start);
                let len = idx(meta.len);
                if self.clause_lits[start] == false_lit {
                    self.clause_lits.swap(start, start + 1);
                }
                let first = self.clause_lits[start];
                if self.lit_val(first) > 0 {
                    ws[j] = Watch { clause: w.clause, blocker: first };
                    j += 1;
                    continue;
                }
                let mut moved = false;
                for k in 2..len {
                    let cand = self.clause_lits[start + k];
                    if self.lit_val(cand) >= 0 {
                        self.clause_lits.swap(start + 1, start + k);
                        self.watches[idx(cand.0)].push(Watch { clause: w.clause, blocker: first });
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                ws[j] = Watch { clause: w.clause, blocker: first };
                j += 1;
                if self.lit_val(first) < 0 {
                    conflict = Some(w.clause);
                    self.qhead = self.trail.len();
                    while i < ws.len() {
                        ws[j] = ws[i];
                        i += 1;
                        j += 1;
                    }
                    break;
                }
                self.enqueue(first, Some(w.clause));
            }
            ws.truncate(j);
            self.watches[false_idx] = ws;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    fn lit_redundant(&mut self, root: u32) -> bool {
        if self.reason[idx(root)].is_none() {
            return false;
        }
        let mut stack = AVec::new_in(self.alloc);
        let mut added = AVec::new_in(self.alloc);
        stack.push(root);
        while let Some(cur) = stack.pop() {
            let Some(c_idx) = self.reason[idx(cur)] else {
                for &u in added.as_slice() {
                    self.min_status[idx(u)] = 0;
                }
                self.min_status[idx(root)] = 2;
                self.min_touched.push(root);
                return false;
            };
            let meta = self.clauses[idx(c_idx)];
            let start = idx(meta.start);
            let end = start + idx(meta.len);
            for pos in start..end {
                let q = self.clause_lits[pos];
                let u = q.var();
                if u == cur || self.level[idx(u)] == 0 || self.seen[idx(u)] {
                    continue;
                }
                let st = self.min_status[idx(u)];
                if st == 1 || st == 3 {
                    continue;
                }
                if st == 2 || self.reason[idx(u)].is_none() {
                    for &a in added.as_slice() {
                        self.min_status[idx(a)] = 0;
                    }
                    self.min_status[idx(root)] = 2;
                    self.min_touched.push(root);
                    return false;
                }
                self.min_status[idx(u)] = 3;
                added.push(u);
                stack.push(u);
            }
        }
        for &u in added.as_slice() {
            self.min_status[idx(u)] = 1;
            self.min_touched.push(u);
        }
        self.min_status[idx(root)] = 1;
        self.min_touched.push(root);
        true
    }

    fn emit_lrat_step(&mut self, learned: &[Lit], c_conf: u32, initial_elim: &[u32]) -> u32 {
        // Unified Topological Hint Theorem:
        // Collect transitive closure over `reason[v]` for all non-kept variables reachable from
        // `c_conf` and `initial_elim`, then sort ascending by `trail_pos[v]`.
        for &lit in learned {
            self.kept_mark[idx(lit.var())] = true;
        }
        self.elim_vars.clear();
        self.elim_work.clear();

        let conf_meta = self.clauses[idx(c_conf)];
        let conf_start = idx(conf_meta.start);
        let conf_end = conf_start + idx(conf_meta.len);
        for pos in conf_start..conf_end {
            let u = self.clause_lits[pos].var();
            if !self.kept_mark[idx(u)] && !self.elim_mark[idx(u)] {
                self.elim_mark[idx(u)] = true;
                self.elim_vars.push(u);
                self.elim_work.push(u);
            }
        }
        for &v in initial_elim {
            if !self.kept_mark[idx(v)] && !self.elim_mark[idx(v)] {
                self.elim_mark[idx(v)] = true;
                self.elim_vars.push(v);
                self.elim_work.push(v);
            }
        }
        while let Some(v) = self.elim_work.pop() {
            let c_idx = self.reason[idx(v)].expect("eliminated variable must have reason clause");
            let meta = self.clauses[idx(c_idx)];
            let start = idx(meta.start);
            let end = start + idx(meta.len);
            for pos in start..end {
                let u = self.clause_lits[pos].var();
                if u != v && !self.kept_mark[idx(u)] && !self.elim_mark[idx(u)] {
                    self.elim_mark[idx(u)] = true;
                    self.elim_vars.push(u);
                    self.elim_work.push(u);
                }
            }
        }

        // Sort eliminated variables by ascending trail position so every reason clause is
        // strictly unit when verified in order by the TCB LRAT checker.
        let tpos = self.trail_pos.as_slice();
        self.elim_vars.as_mut_slice().sort_unstable_by_key(|&v| tpos[idx(v)]);

        let lrat_id = self.next_lrat_id;
        self.next_lrat_id += 1;
        push_u32(&mut self.lrat_text, lrat_id);
        self.lrat_text.push(' ');
        for &lit in learned {
            push_i32(&mut self.lrat_text, lit.to_dimacs());
            self.lrat_text.push(' ');
        }
        self.lrat_text.push_str("0 ");
        for &v in self.elim_vars.as_slice() {
            let rc = self.reason[idx(v)].expect("eliminated variable has reason");
            let rid = self.clauses[idx(rc)].lrat_id;
            push_u32(&mut self.lrat_text, rid);
            self.lrat_text.push(' ');
        }
        let conf_lrat = self.clauses[idx(c_conf)].lrat_id;
        push_u32(&mut self.lrat_text, conf_lrat);
        self.lrat_text.push_str(" 0\n");
        self.num_proof_steps += 1;

        for &lit in learned {
            self.kept_mark[idx(lit.var())] = false;
        }
        for &v in self.elim_vars.as_slice() {
            self.elim_mark[idx(v)] = false;
        }
        lrat_id
    }

    fn analyze_and_learn(&mut self, c_conf: u32) -> (AVec<'a, Lit>, u32, u32) {
        let cur_level = self.decision_level();
        let mut learned = AVec::new_in(self.alloc);
        learned.push(Lit(0)); // slot 0 reserved for 1-UIP literal
        let mut resolved_vars = AVec::new_in(self.alloc);
        self.seen_vars.clear();

        let mut path_c: u32 = 0;
        let mut cur_clause = c_conf;
        let mut trail_idx = self.trail.len();

        loop {
            let meta = self.clauses[idx(cur_clause)];
            let start = idx(meta.start);
            let end = start + idx(meta.len);
            for pos in start..end {
                let q = self.clause_lits[pos];
                let v = q.var();
                if !self.seen[idx(v)] {
                    self.seen[idx(v)] = true;
                    self.seen_vars.push(v);
                    self.bump_var_activity(v);
                    let lv = self.level[idx(v)];
                    if lv == cur_level {
                        path_c += 1;
                    } else if lv > 0 {
                        learned.push(q);
                    } else {
                        resolved_vars.push(v);
                    }
                }
            }
            let pivot = loop {
                trail_idx -= 1;
                let tlit = self.trail[trail_idx];
                if self.seen[idx(tlit.var())] {
                    break tlit;
                }
            };
            path_c -= 1;
            if path_c == 0 {
                learned[0] = pivot.not();
                break;
            }
            let pv = pivot.var();
            resolved_vars.push(pv);
            cur_clause = self.reason[idx(pv)].expect("non-UIP at conflict level has reason");
        }

        // Iterative recursive clause minimization (1-UIP self-subsumption).
        self.min_touched.clear();
        let mut write_idx = 1usize;
        for read_idx in 1..learned.len() {
            let lit = learned[read_idx];
            let v = lit.var();
            if self.lit_redundant(v) {
                resolved_vars.push(v);
            } else {
                learned[write_idx] = lit;
                write_idx += 1;
            }
        }
        learned.truncate(write_idx);

        for &u in self.min_touched.as_slice() {
            self.min_status[idx(u)] = 0;
        }
        for &v in self.seen_vars.as_slice() {
            self.seen[idx(v)] = false;
        }
        self.decay_var_activity();

        // Compute backjump level and place highest-level non-UIP literal at index 1.
        let bt_level = if learned.len() == 1 {
            0
        } else {
            let mut max_i = 1usize;
            let mut max_lv = self.level[idx(learned[1].var())];
            for i in 2..learned.len() {
                let lv = self.level[idx(learned[i].var())];
                if lv > max_lv {
                    max_lv = lv;
                    max_i = i;
                }
            }
            learned.swap(1, max_i);
            max_lv
        };

        let lrat_id = self.emit_lrat_step(learned.as_slice(), c_conf, resolved_vars.as_slice());
        (learned, bt_level, lrat_id)
    }

    fn pick_branch_var(&mut self) -> Option<u32> {
        loop {
            let act = self.activity.as_slice();
            let Some(v) = self.order.pop_max(act) else {
                return None;
            };
            if self.assigns[idx(v)] == 0 {
                return Some(v);
            }
        }
    }

    fn solve(mut self, max_conflicts: u32) -> SolveOutcome<'a> {
        if let Some(conf) = self.init_conflict {
            let _ = self.emit_lrat_step(&[], conf, &[]);
            return SolveOutcome::Unsat {
                lrat_text: self.lrat_text,
                num_proof_steps: self.num_proof_steps,
                conflicts: 0,
            };
        }

        let mut restart_idx: u32 = 1;
        let mut restart_limit: u32 = luby(restart_idx) * 100;
        let mut conflicts_since_restart: u32 = 0;

        loop {
            if let Some(conf) = self.propagate() {
                if self.decision_level() == 0 {
                    let _ = self.emit_lrat_step(&[], conf, &[]);
                    return SolveOutcome::Unsat {
                        lrat_text: self.lrat_text,
                        num_proof_steps: self.num_proof_steps,
                        conflicts: self.conflicts,
                    };
                }
                self.conflicts += 1;
                conflicts_since_restart += 1;
                if self.conflicts >= max_conflicts {
                    return SolveOutcome::BudgetExceeded { conflicts: self.conflicts };
                }

                let (learned, bt_level, lrat_id) = self.analyze_and_learn(conf);
                self.backtrack(bt_level);

                let c_start = count32(self.clause_lits.len());
                let c_len = count32(learned.len());
                for &lit in learned.as_slice() {
                    self.clause_lits.push(lit);
                }
                let c_idx = count32(self.clauses.len());
                self.clauses.push(ClauseMeta { start: c_start, len: c_len, lrat_id });
                if c_len >= 2 {
                    let l0 = learned[0];
                    let l1 = learned[1];
                    self.watches[idx(l0.0)].push(Watch { clause: c_idx, blocker: l1 });
                    self.watches[idx(l1.0)].push(Watch { clause: c_idx, blocker: l0 });
                }
                self.enqueue(learned[0], Some(c_idx));
            } else {
                if conflicts_since_restart >= restart_limit {
                    self.backtrack(0);
                    restart_idx += 1;
                    restart_limit = luby(restart_idx).saturating_mul(100);
                    conflicts_since_restart = 0;
                    continue;
                }
                match self.pick_branch_var() {
                    Some(v) => {
                        let trail_len = count32(self.trail.len());
                        self.trail_lim.push(trail_len);
                        let lit = if self.saved_phase[idx(v)] {
                            Lit::pos(v)
                        } else {
                            Lit::neg(v)
                        };
                        self.enqueue(lit, None);
                    }
                    None => {
                        let mut model = AVec::with_capacity_in(idx(self.num_vars), self.alloc);
                        for v in 0..idx(self.num_vars) {
                            model.push(self.assigns[v] > 0);
                        }
                        return SolveOutcome::Sat(model);
                    }
                }
            }
        }
    }
}

/// Classic Luby restart sequence (`1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...`).
fn luby(mut i: u32) -> u32 {
    let mut size: u32 = 1;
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

fn validate_builder<'a>(b: &BvBuilder<'_>, alloc: Alloc<'a>) -> Result<PredId, AString<'a>> {
    let goal = match b.goal {
        Some(g) => g,
        None => return Err(format_in!(alloc, "no goal set on BvBuilder")),
    };
    for (i, &w) in b.bv_var_widths.as_slice().iter().enumerate() {
        if w == 0 || w > 64 {
            return Err(format_in!(alloc, "bitvector var {i} has invalid width {w} (must be 1..=64)"));
        }
    }
    for (i, &term) in b.terms.as_slice().iter().enumerate() {
        let w = b.term_width(BvId(count32(i)));
        if w == 0 || w > 64 {
            return Err(format_in!(alloc, "term {i} has invalid width {w} (must be 1..=64)"));
        }
        match term {
            BvTerm::BinOp { lhs, rhs, width, .. } => {
                if b.term_width(lhs) != width || b.term_width(rhs) != width {
                    return Err(format_in!(alloc, "term {i} has mismatched binary operand widths"));
                }
            }
            BvTerm::Ite { then_v, else_v, width, .. } => {
                if b.term_width(then_v) != width || b.term_width(else_v) != width {
                    return Err(format_in!(alloc, "term {i} has mismatched ite branch widths"));
                }
            }
            BvTerm::Var { .. }
            | BvTerm::Const { .. }
            | BvTerm::UnOp { .. }
            | BvTerm::ZExt { .. }
            | BvTerm::SExt { .. }
            | BvTerm::Trunc { .. } => {}
        }
    }
    for (i, &pred) in b.preds.as_slice().iter().enumerate() {
        if let BvPred::Cmp { lhs, rhs, .. } = pred
            && b.term_width(lhs) != b.term_width(rhs)
        {
            return Err(format_in!(alloc, "pred {i} compares mismatched bitvector widths"));
        }
    }
    Ok(goal)
}

pub fn prove_bv<'a>(b: &BvBuilder<'a>, opts: BvOpts, alloc: Alloc<'a>) -> BvVerdict<'a> {
    let goal = match validate_builder(b, alloc) {
        Ok(g) => g,
        Err(reason) => return BvVerdict::Refused { reason },
    };

    let mut blaster = BitBlaster::new_in(b, opts.max_vars, alloc);
    for &assume in b.assumes.as_slice() {
        let w = blaster.blast_pred(b, assume);
        blaster.assert_true(w);
    }
    let goal_wire = blaster.blast_pred(b, goal);
    blaster.assert_true(goal_wire.not());

    if let Some(reason) = blaster.overflow_error {
        return BvVerdict::Refused { reason };
    }

    let num_vars = blaster.num_vars;
    let num_orig_clauses = count32(blaster.clause_spans.len());
    let cnf_text = blaster.format_dimacs();

    let solver = CdclSolver::new_in(
        num_vars,
        blaster.clause_lits.as_slice(),
        blaster.clause_spans.as_slice(),
        alloc,
    );

    match solver.solve(opts.max_conflicts) {
        SolveOutcome::Unsat { lrat_text: raw_lrat_text, num_proof_steps: _raw_steps, conflicts } => {
            let (lrat_text, trim_stats) =
                match trim_lrat_proof(num_orig_clauses, raw_lrat_text.as_str(), alloc) {
                    Ok(trimmed) => trimmed,
                    Err(err) => {
                        return BvVerdict::Refused {
                            reason: format_in!(
                                alloc,
                                "internal error: backward-mark lrat-trim failed on emitted proof: {err}"
                            ),
                        };
                    }
                };
            let num_proof_steps = trim_stats.trimmed_steps;
            let fresh_verified = if opts.verify_fresh {
                match verify_lrat_text(cnf_text.as_str(), lrat_text.as_str(), alloc) {
                    Ok(_) => true,
                    Err(err) => {
                        return BvVerdict::Refused {
                            reason: format_in!(
                                alloc,
                                "internal error: trimmed LRAT proof failed independent TCB check: {err}"
                            ),
                        };
                    }
                }
            } else {
                false
            };
            BvVerdict::Proved(LratCert {
                num_vars,
                num_orig_clauses,
                num_proof_steps,
                trim_stats,
                cnf_text,
                lrat_text,
                fresh_verified,
                conflicts,
            })
        }
        SolveOutcome::Sat(model) => {
            let mut bv_env = AVec::with_capacity_in(b.bv_var_widths.len(), alloc);
            let mut bv_values = AVec::with_capacity_in(b.bv_var_widths.len(), alloc);
            for i in 0..b.bv_var_widths.len() {
                let width = b.bv_var_widths[i];
                let bv = blaster.bv_var_bits[i];
                let mut val = 0u64;
                for bit in 0..usize::from(width) {
                    let is_true = match bv.bits[bit].as_const() {
                        Some(c) => c,
                        None => {
                            let lit = bv.bits[bit].as_lit().expect("var bit lit");
                            let v = model[idx(lit.var())];
                            if lit.is_neg() { !v } else { v }
                        }
                    };
                    if is_true {
                        val |= 1u64 << bit;
                    }
                }
                bv_env.push(val);
                let name = b.bv_var_names[i].clone_in(alloc);
                bv_values.push((name, width, val));
            }
            let mut bool_env = AVec::with_capacity_in(b.bool_var_names.len(), alloc);
            let mut bool_values = AVec::with_capacity_in(b.bool_var_names.len(), alloc);
            for i in 0..b.bool_var_names.len() {
                let w = blaster.bool_var_wires[i];
                let val = match w.as_const() {
                    Some(c) => c,
                    None => {
                        let lit = w.as_lit().expect("bool var lit");
                        let v = model[idx(lit.var())];
                        if lit.is_neg() { !v } else { v }
                    }
                };
                bool_env.push(val);
                let name = b.bool_var_names[i].clone_in(alloc);
                bool_values.push((name, val));
            }
            // Self-check the counterexample against the exact concrete evaluator.
            for &assume in b.assumes.as_slice() {
                if !b.eval_pred(assume, bv_env.as_slice(), bool_env.as_slice()) {
                    return BvVerdict::Refused {
                        reason: format_in!(
                            alloc,
                            "internal error: SAT model violated assumption under concrete eval_pred"
                        ),
                    };
                }
            }
            if b.eval_pred(goal, bv_env.as_slice(), bool_env.as_slice()) {
                return BvVerdict::Refused {
                    reason: format_in!(
                        alloc,
                        "internal error: SAT model satisfied goal under concrete eval_pred"
                    ),
                };
            }
            BvVerdict::Refuted(BvCounterexample { bv_values, bool_values })
        }
        SolveOutcome::BudgetExceeded { conflicts } => BvVerdict::BudgetExceeded { conflicts },
    }
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use super::{
        BvBinOp, BvBuilder, BvCmp, BvOpts, BvUnOp, BvVerdict, prove_bv, trim_lrat_for_cnf,
        trim_lrat_proof, verify_lrat_text,
    };

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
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
        let steps = verify_lrat_text(cnf, valid_lrat, a).expect("valid LRAT proof must pass");
        assert_eq!(steps, 3);

        // Tamper 1: flip a hint ID to a deleted clause.
        let bad_deleted_hint = "\
5 1 0 1 2 0
5 d 1 2 0
6 -1 0 3 4 0
7 0 1 6 0
";
        assert!(verify_lrat_text(cnf, bad_deleted_hint, a).is_err());

        // Tamper 2: drop a required hint.
        let dropped_hint = "\
5 1 0 1 0
6 -1 0 3 4 0
7 0 5 6 0
";
        assert!(verify_lrat_text(cnf, dropped_hint, a).is_err());

        // Tamper 3: corrupt a literal in a derived clause.
        let bad_lit = "\
5 2 0 1 2 0
6 -1 0 3 4 0
7 0 5 6 0
";
        assert!(verify_lrat_text(cnf, bad_lit, a).is_err());

        // Tamper 4: omit final empty clause.
        let no_empty = "\
5 1 0 1 2 0
6 -1 0 3 4 0
";
        assert!(verify_lrat_text(cnf, no_empty, a).is_err());

        // Tamper 5: tautological clause attempt.
        let tautology = "\
5 1 -1 0 1 0
6 0 5 0
";
        assert!(verify_lrat_text(cnf, tautology, a).is_err());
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
                    assert_eq!(ce.bv_values.len(), 1);
                    assert_eq!(ce.bv_values[0].0.as_str(), "x");
                    assert_eq!(ce.bv_values[0].1, 32);
                    assert_eq!(ce.bv_values[0].2, u64::from(u32::MAX));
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
                    assert_eq!(ce.bv_values.len(), 1);
                    assert_eq!(ce.bv_values[0].2, 0x8000_0000);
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
        let orig_checked =
            verify_lrat_text(cnf, redundant_lrat, a).expect("untrimmed proof must pass TCB");
        assert_eq!(orig_checked, 7);

        let (trimmed, stats) =
            trim_lrat_proof(4, redundant_lrat, a).expect("lrat-trim must succeed");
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

        let trimmed_checked = verify_lrat_text(cnf, trimmed.as_str(), a)
            .expect("trimmed proof must pass unmodified zero-TCB LRAT checker");
        assert_eq!(trimmed_checked, stats.trimmed_steps);

        // `trim_lrat_for_cnf` must agree and be idempotent on an already-trimmed proof.
        let (trimmed_via_cnf, cnf_stats) =
            trim_lrat_for_cnf(cnf, redundant_lrat, a).expect("trim_lrat_for_cnf must succeed");
        assert_eq!(cnf_stats, stats);
        assert_eq!(trimmed_via_cnf.as_str(), trimmed.as_str());

        let (retrimmed, retrim_stats) =
            trim_lrat_proof(4, trimmed.as_str(), a).expect("re-trimming must be idempotent");
        assert_eq!(retrim_stats.original_steps, 3);
        assert_eq!(retrim_stats.trimmed_steps, 3);
        assert_eq!(retrimmed.as_str(), trimmed.as_str());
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
                let checked =
                    verify_lrat_text(cert.cnf_text.as_str(), cert.lrat_text.as_str(), a)
                        .expect("trimmed prove_bv LRAT must pass unmodified TCB checker");
                assert_eq!(checked, cert.trim_stats.trimmed_steps);
            }
            other => panic!("expected 16-bit (x + y) - y == x proved, got {other:?}"),
        }
    }
}
