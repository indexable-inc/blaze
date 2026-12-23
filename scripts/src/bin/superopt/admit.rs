//! Module 5 — E-Graph Redundancy Pruner + Auto-Rule Writer + Lean 4 Emitter +
//! LLM Structural Escalation Brief (`admit.rs`).
//!
//! 100% deterministic: bounded E-Graph saturation (fixed round & e-node fuel, ZERO wall-clock),
//! deterministic rule sorting (`delta * hits` desc, `name` asc), zero-TCB Lean 4 obligation
//! emission, and structured JSON + Markdown `StructuralPassProposal` briefs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use blaze_script::{Put, Value, json};

use super::extract::StructuralCandidate;
use super::ir::{ConstFoldOp, PatExpr, ProofTag, RuleEntry, SliceOp, format_blzrules};

/// Maximum e-nodes allowed during one redundancy check (strict deterministic fuel).
pub(crate) const EGRAPH_PRUNE_NODE_FUEL: usize = 512;
pub(crate) const EGRAPH_PRUNE_ROUNDS: usize = 4;

// ---------------------------------------------------------------------------
// Bounded Deterministic E-Graph Redundancy Pruner
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ENode {
    Var(u8),
    ConstSlot(u8),
    Lit(u64),
    AllOnes,
    ConstFold(ConstFoldOp, u8, u8),
    Op(SliceOp, Vec<usize>),
}

struct MiniEGraph {
    parent: Vec<usize>,
    classes: Vec<Vec<ENode>>,
    hashcons: BTreeMap<ENode, usize>,
    node_count: usize,
    max_nodes: usize,
}

impl MiniEGraph {
    fn new(max_nodes: usize) -> Self {
        Self {
            parent: Vec::new(),
            classes: Vec::new(),
            hashcons: BTreeMap::new(),
            node_count: 0,
            max_nodes,
        }
    }

    fn find(&mut self, mut x: usize) -> Option<usize> {
        loop {
            let p = *self.parent.get(x)?;
            if p == x {
                return Some(x);
            }
            let grandparent = *self.parent.get(p)?;
            *self.parent.get_mut(x)? = grandparent;
            x = grandparent;
        }
    }

    fn canonicalize_node(&mut self, node: ENode) -> Option<ENode> {
        match node {
            ENode::Op(op, args) => {
                let mut cargs: Vec<usize> = args.into_iter().map(|a| self.find(a)).collect::<Option<_>>()?;
                if op.is_commutative() && cargs.len() == 2 {
                    cargs.sort_unstable();
                }
                Some(ENode::Op(op, cargs))
            }
            ENode::Var(_) | ENode::ConstSlot(_) | ENode::Lit(_) | ENode::AllOnes
            | ENode::ConstFold(..) => Some(node),
        }
    }

    fn add(&mut self, node: ENode) -> Option<usize> {
        let canon = self.canonicalize_node(node)?;
        if let Some(&id) = self.hashcons.get(&canon) {
            return self.find(id);
        }
        if self.node_count >= self.max_nodes {
            return None;
        }
        let id = self.parent.len();
        self.parent.push(id);
        self.classes.push(vec![canon.clone()]);
        self.hashcons.insert(canon, id);
        self.node_count += 1;
        Some(id)
    }

    fn union(&mut self, a: usize, b: usize) -> Option<bool> {
        let ra = self.find(a)?;
        let rb = self.find(b)?;
        if ra == rb {
            return Some(false);
        }
        let (keep, merge) = if ra < rb { (ra, rb) } else { (rb, ra) };
        *self.parent.get_mut(merge)? = keep;
        let moved = std::mem::take(self.classes.get_mut(merge)?);
        let kept = self.classes.get_mut(keep)?;
        for n in moved {
            if !kept.contains(&n) {
                kept.push(n);
            }
        }
        Some(true)
    }

    fn rebuild(&mut self) -> Option<()> {
        let mut pairs = Vec::new();
        let mut new_hc = BTreeMap::new();
        for c_idx in 0..self.classes.len() {
            if self.find(c_idx)? != c_idx {
                continue;
            }
            let nodes = std::mem::take(self.classes.get_mut(c_idx)?);
            let mut deduped = Vec::new();
            for n in nodes {
                let cn = self.canonicalize_node(n)?;
                if let Some(&prev) = new_hc.get(&cn) {
                    pairs.push((prev, c_idx));
                } else {
                    new_hc.insert(cn.clone(), c_idx);
                }
                if !deduped.contains(&cn) {
                    deduped.push(cn);
                }
            }
            *self.classes.get_mut(c_idx)? = deduped;
        }
        self.hashcons = new_hc;
        for (a, b) in pairs {
            self.union(a, b)?;
        }
        Some(())
    }

    fn add_pat(&mut self, pat: &PatExpr) -> Option<usize> {
        match pat {
            PatExpr::Var(v) => self.add(ENode::Var(*v)),
            PatExpr::Const { slot, .. } => self.add(ENode::ConstSlot(*slot)),
            PatExpr::Lit(v) => self.add(ENode::Lit(*v)),
            PatExpr::LitAllOnes => self.add(ENode::AllOnes),
            PatExpr::ConstFold { op, lhs_slot, rhs_slot } => {
                self.add(ENode::ConstFold(*op, *lhs_slot, *rhs_slot))
            }
            PatExpr::Op { op, args } => {
                let mut ids = Vec::new();
                for a in args {
                    ids.push(self.add_pat(a)?);
                }
                self.add(ENode::Op(*op, ids))
            }
        }
    }

    /// Matches `pat` against e-class `class_id`, yielding concrete class bindings for vars & consts.
    fn match_pat(
        &mut self,
        pat: &PatExpr,
        class_id: usize,
        var_binds: &mut [Option<usize>; 8],
        const_binds: &mut [Option<usize>; 8],
        out: &mut Vec<([Option<usize>; 8], [Option<usize>; 8])>,
    ) {
        if out.len() >= 16 {
            return;
        }
        let Some(cid) = self.find(class_id) else { return };
        let Some(class) = self.classes.get(cid) else { return };
        match pat {
            PatExpr::Var(v) => {
                let slot = usize::from(*v);
                let mut vb = *var_binds;
                let Some(binding) = vb.get_mut(slot) else { return };
                if let Some(prev) = *binding {
                    if self.find(prev) == Some(cid) {
                        out.push((*var_binds, *const_binds));
                    }
                } else {
                    *binding = Some(cid);
                    out.push((vb, *const_binds));
                }
            }
            PatExpr::Const { slot, .. } => {
                let s = usize::from(*slot);
                let is_const_class = class.iter().any(|n| {
                    matches!(n, ENode::ConstSlot(_) | ENode::Lit(_) | ENode::AllOnes | ENode::ConstFold(..))
                });
                if !is_const_class {
                    return;
                }
                let mut cb = *const_binds;
                let Some(binding) = cb.get_mut(s) else { return };
                if let Some(prev) = *binding {
                    if self.find(prev) == Some(cid) {
                        out.push((*var_binds, *const_binds));
                    }
                } else {
                    *binding = Some(cid);
                    out.push((*var_binds, cb));
                }
            }
            PatExpr::Lit(v) => {
                if class.iter().any(|n| n == &ENode::Lit(*v)) {
                    out.push((*var_binds, *const_binds));
                }
            }
            PatExpr::LitAllOnes => {
                if class.iter().any(|n| n == &ENode::AllOnes) {
                    out.push((*var_binds, *const_binds));
                }
            }
            PatExpr::ConstFold { .. } => {}
            PatExpr::Op { op, args } => {
                let nodes = class.clone();
                for node in nodes {
                    if let ENode::Op(nop, nargs) = node {
                        if nop != *op || nargs.len() != args.len() {
                            continue;
                        }
                        let mut orders = vec![nargs.clone()];
                        if op.is_commutative() {
                            if let [a, b] = nargs.as_slice() {
                                if a != b {
                                    orders.push(vec![*b, *a]);
                                }
                            }
                        }
                        for ord in orders {
                            let mut states = vec![(*var_binds, *const_binds)];
                            for (p_arg, c_arg) in args.iter().zip(ord.iter()) {
                                let mut next_states = Vec::new();
                                for (mut vb, mut cb) in states {
                                    self.match_pat(p_arg, *c_arg, &mut vb, &mut cb, &mut next_states);
                                }
                                states = next_states;
                                if states.is_empty() {
                                    break;
                                }
                            }
                            for st in states {
                                if out.len() < 16 {
                                    out.push(st);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn instantiate_pat(
        &mut self,
        pat: &PatExpr,
        vb: &[Option<usize>; 8],
        cb: &[Option<usize>; 8],
    ) -> Option<usize> {
        match pat {
            PatExpr::Var(v) => self.find((*vb.get(usize::from(*v))?)?),
            PatExpr::Const { slot, .. } => self.find((*cb.get(usize::from(*slot))?)?),
            PatExpr::Lit(v) => self.add(ENode::Lit(*v)),
            PatExpr::LitAllOnes => self.add(ENode::AllOnes),
            PatExpr::ConstFold { op, lhs_slot, rhs_slot } => {
                // Resolve actual bound e-classes (never leak the rule's local slot index!).
                let la = self.find((*cb.get(usize::from(*lhs_slot))?)?)?;
                let lit_a = self.classes.get(la)?.iter().find_map(|n| {
                    if let ENode::Lit(v) = *n { Some(u128::from(v)) } else { None }
                });
                if op.is_unary() {
                    if let Some(va) = lit_a {
                        let folded = op.eval(va, 0, 64);
                        let Ok(literal) = u64::try_from(folded) else { return None };
                        return self.add(ENode::Lit(literal));
                    }
                    let slot_a = self.classes.get(la)?.iter().find_map(|n| {
                        if let ENode::ConstSlot(s) = *n { Some(s) } else { None }
                    })?;
                    return self.add(ENode::ConstFold(*op, slot_a, 0));
                }
                let lb = self.find((*cb.get(usize::from(*rhs_slot))?)?)?;
                let lit_b = self.classes.get(lb)?.iter().find_map(|n| {
                    if let ENode::Lit(v) = *n { Some(u128::from(v)) } else { None }
                });
                if let (Some(va), Some(vb_val)) = (lit_a, lit_b) {
                    let folded = op.eval(va, vb_val, 64);
                    let Ok(literal) = u64::try_from(folded) else { return None };
                    return self.add(ENode::Lit(literal));
                }
                let slot_a = self.classes.get(la)?.iter().find_map(|n| {
                    if let ENode::ConstSlot(s) = *n { Some(s) } else { None }
                })?;
                let slot_b = self.classes.get(lb)?.iter().find_map(|n| {
                    if let ENode::ConstSlot(s) = *n { Some(s) } else { None }
                })?;
                self.add(ENode::ConstFold(*op, slot_a, slot_b))
            }
            PatExpr::Op { op, args } => {
                let mut ids = Vec::new();
                for a in args {
                    ids.push(self.instantiate_pat(a, vb, cb)?);
                }
                self.add(ENode::Op(*op, ids))
            }
        }
    }

    /// Applies Blaze's built-in LIR algebraic rules (so we never duplicate built-ins
    /// in `rules.blzrules`!).
    fn apply_builtin_lir_rules(&mut self) -> Option<bool> {
        let mut changed = false;
        let n_classes = self.classes.len();
        let mut unions: Vec<(usize, usize)> = Vec::new();
        for c in 0..n_classes {
            if self.find(c)? != c {
                continue;
            }
            let nodes = self.classes.get(c)?.clone();
            for node in nodes {
                if let ENode::Op(op, args) = node {
                    if let &[left, right] = args.as_slice() {
                        let a = self.find(left)?;
                        let b = self.find(right)?;
                        let is_lit = |eg: &MiniEGraph, id: usize, v: u64| {
                            eg.classes.get(id).is_some_and(|nodes| nodes.contains(&ENode::Lit(v)))
                        };
                        let is_allones = |eg: &MiniEGraph, id: usize| {
                            eg.classes.get(id).is_some_and(|nodes| nodes.contains(&ENode::AllOnes))
                        };
                        // `x op 0` / `x op 1` / `x op -1`
                        if is_lit(self, b, 0) {
                            match op {
                                SliceOp::Add
                                | SliceOp::Sub
                                | SliceOp::Or
                                | SliceOp::Xor
                                | SliceOp::Shl
                                | SliceOp::Lshr
                                | SliceOp::Ashr => unions.push((c, a)),
                                SliceOp::Mul | SliceOp::And => {
                                    if let Some(z) = self.add(ENode::Lit(0)) {
                                        unions.push((c, z));
                                    }
                                }
                                SliceOp::Udiv | SliceOp::Sdiv | SliceOp::Urem | SliceOp::Srem
                                | SliceOp::Rotl | SliceOp::Rotr | SliceOp::Umin | SliceOp::Umax
                                | SliceOp::Smin | SliceOp::Smax | SliceOp::Neg | SliceOp::Not
                                | SliceOp::Clz | SliceOp::Ctz | SliceOp::Popcnt | SliceOp::Bswap
                                | SliceOp::Bitrev | SliceOp::Select => {}
                            }
                        }
                        if is_lit(self, b, 1) {
                            if matches!(op, SliceOp::Mul | SliceOp::Udiv) {
                                unions.push((c, a));
                            } else if op == SliceOp::Urem {
                                if let Some(z) = self.add(ENode::Lit(0)) {
                                    unions.push((c, z));
                                }
                            }
                        }
                        if is_allones(self, b) {
                            if op == SliceOp::And {
                                unions.push((c, a));
                            } else if op == SliceOp::Or {
                                if let Some(ao) = self.add(ENode::AllOnes) {
                                    unions.push((c, ao));
                                }
                            }
                        }
                        // Self-operand identities: `x - x -> 0`, `x ^ x -> 0`, `x & x -> x`, etc.
                        if a == b {
                            match op {
                                SliceOp::Sub | SliceOp::Xor => {
                                    if let Some(z) = self.add(ENode::Lit(0)) {
                                        unions.push((c, z));
                                    }
                                }
                                SliceOp::And
                                | SliceOp::Or
                                | SliceOp::Umin
                                | SliceOp::Umax
                                | SliceOp::Smin
                                | SliceOp::Smax => unions.push((c, a)),
                                SliceOp::Add | SliceOp::Mul | SliceOp::Udiv | SliceOp::Sdiv
                                | SliceOp::Urem | SliceOp::Srem | SliceOp::Shl | SliceOp::Lshr
                                | SliceOp::Ashr | SliceOp::Rotl | SliceOp::Rotr | SliceOp::Neg
                                | SliceOp::Not | SliceOp::Clz | SliceOp::Ctz | SliceOp::Popcnt
                                | SliceOp::Bswap | SliceOp::Bitrev | SliceOp::Select => {}
                            }
                        }
                        // Associative constant reassociation `(x op c1) op c2 -> x op (c1 op c2)`
                        // (built-in in `blaze_lir::simplify::aegraph`).
                        let fold = match op {
                            SliceOp::Add => Some(ConstFoldOp::Add),
                            SliceOp::Mul => Some(ConstFoldOp::Mul),
                            SliceOp::And => Some(ConstFoldOp::And),
                            SliceOp::Or => Some(ConstFoldOp::Or),
                            SliceOp::Xor => Some(ConstFoldOp::Xor),
                            SliceOp::Sub | SliceOp::Udiv | SliceOp::Sdiv | SliceOp::Urem
                            | SliceOp::Srem | SliceOp::Shl | SliceOp::Lshr | SliceOp::Ashr
                            | SliceOp::Rotl | SliceOp::Rotr | SliceOp::Umin | SliceOp::Umax
                            | SliceOp::Smin | SliceOp::Smax | SliceOp::Neg | SliceOp::Not
                            | SliceOp::Clz | SliceOp::Ctz | SliceOp::Popcnt | SliceOp::Bswap
                            | SliceOp::Bitrev | SliceOp::Select => None,
                        };
                        if let Some(fop) = fold {
                            let c2_slot = self.classes.get(b)?.iter().find_map(|n| {
                                if let ENode::ConstSlot(s) = *n { Some(s) } else { None }
                            });
                            if let Some(s2) = c2_slot {
                                let inner_nodes = self.classes.get(a)?.clone();
                                for inner in inner_nodes {
                                    if let ENode::Op(iop, iargs) = inner {
                                        if iop != op {
                                            continue;
                                        }
                                        if let &[x, constant] = iargs.as_slice() {
                                            let ix = self.find(x)?;
                                            let ic = self.find(constant)?;
                                            let c1_slot = self.classes.get(ic)?.iter().find_map(|n| {
                                                if let ENode::ConstSlot(s) = *n { Some(s) } else { None }
                                            });
                                            if let Some(s1) = c1_slot {
                                                if let Some(cf) = self.add(ENode::ConstFold(fop, s1, s2)) {
                                                    if let Some(rewritten) = self.add(ENode::Op(op, vec![ix, cf])) {
                                                        unions.push((c, rewritten));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    } else if let &[_, then_id, else_id] = args.as_slice() {
                        let t = self.find(then_id)?;
                        let f = self.find(else_id)?;
                        if op == SliceOp::Select && t == f {
                            unions.push((c, t));
                        }
                    }
                }
            }
        }
        for (a, b) in unions {
            changed |= self.union(a, b)?;
        }
        Some(changed)
    }
}

/// Returns `true` if `candidate_rhs` is ALREADY derivable from `candidate_lhs` inside Blaze's
/// E-Graph (built-in LIR rules + all `existing_rules`), so the rule can be pruned!
pub(crate) fn is_redundant_under_egraph(
    candidate_lhs: &PatExpr,
    candidate_rhs: &PatExpr,
    existing_rules: &[RuleEntry],
) -> bool {
    let mut eg = MiniEGraph::new(EGRAPH_PRUNE_NODE_FUEL);
    let Some(lhs_id) = eg.add_pat(candidate_lhs) else {
        return false;
    };
    let Some(rhs_id) = eg.add_pat(candidate_rhs) else {
        return false;
    };
    if eg.find(lhs_id).is_some_and(|lhs| eg.find(rhs_id) == Some(lhs)) {
        return true;
    }

    for _round in 0..EGRAPH_PRUNE_ROUNDS {
        let Some(mut changed) = eg.apply_builtin_lir_rules() else { return false };
        let n_classes = eg.classes.len();
        let mut pending: Vec<(usize, usize)> = Vec::new();

        for rule in existing_rules {
            // Soundness: never let a side-condition-guarded or const-predicate-guarded rule
            // prune an unconditional candidate during symbolic E-Graph saturation!
            if !rule.conds.is_empty() || !rule_has_unconstrained_consts(&rule.lhs) {
                continue;
            }
            for cid in 0..n_classes {
                if eg.find(cid) != Some(cid) {
                    continue;
                }
                let mut vb = [None; 8];
                let mut cb = [None; 8];
                let mut matches = Vec::new();
                eg.match_pat(&rule.lhs, cid, &mut vb, &mut cb, &mut matches);
                for (m_vb, m_cb) in matches {
                    if let Some(new_id) = eg.instantiate_pat(&rule.rhs, &m_vb, &m_cb) {
                        pending.push((cid, new_id));
                    }
                }
            }
        }
        for (a, b) in pending {
            let Some(merged) = eg.union(a, b) else { return false };
            changed |= merged;
        }
        if eg.rebuild().is_none() {
            return false;
        }
        if eg.find(lhs_id).is_some_and(|lhs| eg.find(rhs_id) == Some(lhs)) {
            return true;
        }
        if !changed {
            break;
        }
    }

    eg.find(lhs_id).is_some_and(|lhs| eg.find(rhs_id) == Some(lhs))
}

fn rule_has_unconstrained_consts(pat: &PatExpr) -> bool {
    match pat {
        PatExpr::Const { pred, .. } => matches!(pred, super::ir::ConstPred::Any),
        PatExpr::Op { args, .. } => args.iter().all(rule_has_unconstrained_consts),
        PatExpr::Var(_) | PatExpr::Lit(_) | PatExpr::LitAllOnes | PatExpr::ConstFold { .. } => true,
    }
}

// ---------------------------------------------------------------------------
// Rule Table Admission + Lean 4 Proof-Obligation Module + Regression Test Emitter
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(crate) struct AdmissionReport {
    pub(crate) merged_rules: Vec<RuleEntry>,
    pub(crate) newly_admitted_zero_tcb: Vec<RuleEntry>,
    pub(crate) pending_lean_certification: Vec<(RuleEntry, String)>,
    pub(crate) pruned_redundant: Vec<String>,
    pub(crate) rejected_unsound: Vec<(String, String)>,
    pub(crate) unproven_candidates: Vec<(String, String)>,
    pub(crate) generated_regression_tests: String,
    pub(crate) generated_lean_module: String,
}

/// Deterministically merges verified candidates into `existing_rules`:
/// - Prunes any candidate already derivable by Blaze's E-Graph (`is_redundant_under_egraph`),
/// - Admits zero-TCB certified rules (`LeanVerified` / `ExhaustiveWidth(w <= 8)`) directly into
///   `merged_rules`,
/// - Emits Lean 4 `bv_decide` + `∀ w` proof obligations for SMT/CDCL-verified candidates awaiting
///   zero-TCB `lake build` certification,
/// - Sorts `merged_rules` deterministically by `(cost_delta_milli * corpus_hits)` desc, `name` asc.
pub(crate) fn admit_candidates(
    existing_rules: &[RuleEntry],
    verified_candidates: &[(RuleEntry, bool, String)], // (rule, zero_tcb_ready, lean_obligation)
    rejected: Vec<(String, String)>,
    unproven: Vec<(String, String)>,
    lean_max_heartbeats: u64,
) -> AdmissionReport {
    let mut merged = existing_rules.to_vec();
    let mut existing_names: BTreeSet<String> = merged.iter().map(|r| r.name.clone()).collect();
    let mut newly_admitted_zero_tcb = Vec::new();
    let mut pending_lean_certification = Vec::new();
    let mut pruned_redundant = Vec::new();

    for (cand, zero_tcb_ready, lean_ob) in verified_candidates {
        if cand.cost_delta_milli <= 0 {
            pruned_redundant.push(format!("{} (non-positive delta)", cand.name));
            continue;
        }
        if existing_names.contains(&cand.name)
            || is_redundant_under_egraph(&cand.lhs, &cand.rhs, &merged)
        {
            pruned_redundant.push(cand.name.clone());
            continue;
        }

        if *zero_tcb_ready && cand.proof.is_zero_tcb_certified() {
            existing_names.insert(cand.name.clone());
            merged.push(cand.clone());
            newly_admitted_zero_tcb.push(cand.clone());
        } else {
            // Keep zero-SMT-TCB invariant strict: emit Lean 4 obligation instead of writing an
            // uncertified SMT rule to production `rules.blzrules`.
            pending_lean_certification.push((cand.clone(), lean_ob.clone()));
        }
    }

    // Canonical deterministic sort: highest corpus impact first, tie-break by name asc.
    merged.sort_by(|a, b| {
        b.impact_rank()
            .cmp(&a.impact_rank())
            .then_with(|| a.name.cmp(&b.name))
    });

    let generated_lean_module =
        render_lean_obligations_module(&pending_lean_certification, lean_max_heartbeats);
    let generated_regression_tests =
        render_regression_tests(&newly_admitted_zero_tcb, &pending_lean_certification);

    AdmissionReport {
        merged_rules: merged,
        newly_admitted_zero_tcb,
        pending_lean_certification,
        pruned_redundant,
        rejected_unsound: rejected,
        unproven_candidates: unproven,
        generated_regression_tests,
        generated_lean_module,
    }
}

pub(crate) fn render_blzrules_file(report: &AdmissionReport) -> String {
    format_blzrules(&report.merged_rules)
}

fn render_lean_obligations_module(
    pending: &[(RuleEntry, String)],
    max_heartbeats: u64,
) -> String {
    let mut out = String::new();
    out.push_str("import BlazeLir.Semantics\n\n");
    out.push_str("/-!\n");
    out.push_str("# Auto-Generated Zero-TCB Lean 4 Proof Obligations (`superopt`)\n\n");
    out.push_str("Isolated bitvector proof leaf aligned with `tools/lean/BlazeLir/BlazeAirRules.lean`.\n");
    out.push_str("Once `lake build` verifies each `bv_decide` (or LLM-proved `∀ w, BitVec w`) theorem,\n");
    out.push_str("promote the rule's proof tag to `proof=lean:BlazeLir.BlazeAirRules.<name>` in\n");
    out.push_str("`crates/blaze-lir/src/simplify/rules/rules.blzrules` (zero SMT TCB).\n");
    out.push_str("-/\n\n");
    super::check_format(writeln!(out, "set_option maxHeartbeats {max_heartbeats}\n"));
    out.push_str("namespace BlazeLir.BlazeAirRules.Candidates\n\n");
    if pending.is_empty() {
        out.push_str("-- No new proof obligations pending.\n");
    } else {
        for (_, block) in pending {
            out.push_str(block);
            out.push('\n');
        }
    }
    out.push_str("end BlazeLir.BlazeAirRules.Candidates\n");
    out
}

fn render_regression_tests(
    admitted: &[RuleEntry],
    pending: &[(RuleEntry, String)],
) -> String {
    let mut out = String::new();
    out.push_str("// Auto-generated superopt regression test stubs\n");
    for r in admitted.iter().chain(pending.iter().map(|(r, _)| r)) {
        super::check_format(writeln!(
            out,
            "// rule `{}`: {} => {} (delta={}mcyc, hits={}, proof={})",
            r.name,
            r.lhs.format_sexpr(),
            r.rhs.format_sexpr(),
            r.cost_delta_milli,
            r.corpus_hits,
            r.proof.format()
        ));
    }
    out
}

// ---------------------------------------------------------------------------
// LLM Escalation Brief: `StructuralPassProposal` (JSON + Markdown)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StructuralPassProposal {
    pub(crate) id: String,
    pub(crate) category: String,
    pub(crate) summary: String,
    pub(crate) example_snippet: String,
    pub(crate) corpus_hits: u32,
    pub(crate) pgo_weight: u64,
    pub(crate) impact_score: u128,
    pub(crate) suggested_ir_layer: String,
    pub(crate) verification_plan: String,
}

pub(crate) fn build_structural_proposals(
    candidates: &[StructuralCandidate],
) -> Vec<StructuralPassProposal> {
    let mut proposals: Vec<StructuralPassProposal> = candidates
        .iter()
        .map(|c| StructuralPassProposal {
            id: c.id.clone(),
            category: c.category.clone(),
            summary: c.summary.clone(),
            example_snippet: c.example_snippet.clone(),
            corpus_hits: c.corpus_hits,
            pgo_weight: c.pgo_weight,
            impact_score: c.impact_score(),
            suggested_ir_layer: c.suggested_ir_layer.clone(),
            verification_plan:
                "Add sans-IO pass + blaze-sim DST with planted unsound control + Lean 4 Refines lemma"
                    .to_owned(),
        })
        .collect();
    proposals.sort_by(|a, b| b.impact_score.cmp(&a.impact_score).then_with(|| a.id.cmp(&b.id)));
    proposals
}

pub(crate) fn proposals_to_json(proposals: &[StructuralPassProposal]) -> Value {
    let mut items = Vec::new();
    for p in proposals {
        let mut obj = json::map();
        obj.put("id", json::text(&p.id));
        obj.put("category", json::text(&p.category));
        obj.put("summary", json::text(&p.summary));
        obj.put("example_snippet", json::text(&p.example_snippet));
        obj.put("corpus_hits", json::of(&i64::from(p.corpus_hits)));
        obj.put("pgo_weight", json::of(&p.pgo_weight));
        obj.put("impact_score", json::text(&p.impact_score.to_string()));
        obj.put("suggested_ir_layer", json::text(&p.suggested_ir_layer));
        obj.put("verification_plan", json::text(&p.verification_plan));
        items.push(Value::Map(obj));
    }
    json::list(items)
}

pub(crate) fn render_markdown_report(
    report: &AdmissionReport,
    proposals: &[StructuralPassProposal],
    target_isa: &str,
    fuel: u64,
    seed: u64,
) -> String {
    let mut md = String::new();
    md.push_str("# Blaze Superopt Closed-Loop Report\n\n");
    super::check_format(writeln!(
        md,
        "- **Target ISA:** `{target_isa}`\n- **Deterministic Budget:** `fuel={fuel}`, `seed={seed}`\n- **Shipped Zero-TCB Rules:** {}\n- **Newly Admitted (Zero-TCB):** {}\n- **Pending Lean 4 Certification (`bv_decide` / `∀ w`):** {}\n- **Pruned as Redundant by E-Graph:** {}\n- **Rejected Unsound:** {}\n- **Unproven (Not Admitted):** {}\n",
        report.merged_rules.len(),
        report.newly_admitted_zero_tcb.len(),
        report.pending_lean_certification.len(),
        report.pruned_redundant.len(),
        report.rejected_unsound.len(),
        report.unproven_candidates.len(),
    ));

    if !report.pending_lean_certification.is_empty() {
        md.push_str("\n## Candidates Verified by Search Filter (Pending Zero-TCB Lean 4 Certification)\n\n");
        md.push_str("| Rule | Rewrite | Delta (mcyc) | Hits | Proof Status |\n");
        md.push_str("|---|---|---:|---:|---|\n");
        for (r, _) in &report.pending_lean_certification {
            super::check_format(writeln!(
                md,
                "| `{}` | `{} => {}` | {} | {} | `{}` |",
                r.name,
                r.lhs.format_sexpr(),
                r.rhs.format_sexpr(),
                r.cost_delta_milli,
                r.corpus_hits,
                r.proof.format()
            ));
        }
    }

    if !proposals.is_empty() {
        md.push_str("\n## Structural Pass Proposals (Non-Local Idioms for LLM/Compiler Pass Design)\n\n");
        md.push_str("| Rank | ID | Category | Impact | Suggested IR Layer |\n");
        md.push_str("|---:|---|---|---:|---|\n");
        for (idx, p) in proposals.iter().enumerate() {
            super::check_format(writeln!(
                md,
                "| {} | `{}` | `{}` | {} | {} |",
                idx + 1,
                p.id,
                p.category,
                p.impact_score,
                p.suggested_ir_layer
            ));
        }
    }

    md
}

/// Helper to check whether a theorem name exists in `tools/lean/BlazeLir/BlazeAirRules.lean`.
pub(crate) fn verify_lean_theorems_present(
    rules: &[RuleEntry],
    lean_source: &str,
) -> Result<usize, Vec<String>> {
    // Index the public declarations once. A private helper such as
    // `add_sub_cancel_eq` must never satisfy a reference to `add_sub_cancel`.
    let theorems: BTreeSet<&str> = lean_source
        .lines()
        .map(str::trim)
        .skip_while(|line| *line != "namespace BlazeLir.BlazeAirRules")
        .take_while(|line| *line != "end BlazeLir.BlazeAirRules")
        .filter_map(|line| line.strip_prefix("theorem "))
        .filter_map(|decl| decl.split_whitespace().next())
        .map(|name| name.trim_end_matches(':'))
        .collect();
    let mut missing = Vec::new();
    let mut checked = 0usize;
    for rule in rules {
        if let ProofTag::LeanVerified { theorem } = &rule.proof {
            checked += 1;
            let short = theorem.strip_prefix("BlazeLir.BlazeAirRules.");
            if !short.is_some_and(|name| theorems.contains(name)) {
                missing.push(format!("rule `{}` references missing Lean theorem `{theorem}`", rule.name));
            }
        }
    }
    if missing.is_empty() { Ok(checked) } else { Err(missing) }
}
