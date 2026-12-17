//! Module 3 — Hybrid Enumerative + STOKE/MCTS Synthesizer + Ruler Anti-Unification (`synth.rs`).
//!
//! 100% deterministic: driven strictly by [`SynthBudget`] (`enum_fuel`, `stoke_fuel`, `mcts_fuel`,
//! `seed`) with ZERO wall-clock cutoffs and `BTreeMap` canonical ordering.

use std::collections::BTreeMap;

use super::cost::CostModel;
use super::ir::{
    AirSlice, ConstFoldOp, ConstPred, EvalOutcome, FLAG_DISJOINT, FLAG_EXACT, FLAG_IN_RANGE,
    FLAG_NSW, FLAG_NUW, PatExpr, SideCond, SliceNode, SliceOp, SplitMix64, TargetIsa, eval_slice,
    width_mask,
};

/// Strict deterministic search budget (ZERO wall-clock time!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SynthBudget {
    pub(crate) enum_fuel: u64,
    pub(crate) stoke_fuel: u64,
    pub(crate) mcts_fuel: u64,
    pub(crate) seed: u64,
}

impl SynthBudget {
    pub(crate) fn from_total_fuel(total_fuel: u64, seed: u64) -> Self {
        let tenth = total_fuel / 10;
        let enum_fuel = tenth.saturating_mul(6);
        let stoke_fuel = tenth.saturating_mul(2);
        let mcts_fuel = total_fuel - enum_fuel - stoke_fuel;
        Self { enum_fuel, stoke_fuel, mcts_fuel, seed }
    }
}

/// Which synthesis engine discovered a candidate rewrite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SynthMethod {
    RulerEnumerative,
    StokeMcmc,
    UctMcts,
}

/// Raw synthesized candidate before formal verification and E-Graph redundancy pruning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SynthCandidate {
    pub(crate) name: String,
    pub(crate) target: AirSlice,
    pub(crate) replacement: AirSlice,
    pub(crate) lhs_pat: PatExpr,
    pub(crate) rhs_pat: PatExpr,
    pub(crate) conds: Vec<SideCond>,
    pub(crate) target_cost_milli: u32,
    pub(crate) replacement_cost_milli: u32,
    pub(crate) cost_delta_milli: i32,
    pub(crate) method: SynthMethod,
    pub(crate) steps_used: u64,
}

/// Generates 64 deterministic test input rows (edge cases + SplitMix64 random vectors).
pub(crate) fn build_obs_vectors_64(num_vars: usize, width: u32, seed: u64) -> Vec<Vec<u128>> {
    let m = width_mask(width);
    let sign_bit = m ^ (m >> 1);
    let smax = sign_bit.saturating_sub(1);
    let edges: [u128; 16] = [
        0,
        1,
        2,
        3,
        4,
        7,
        8,
        15,
        m,
        m.wrapping_sub(1) & m,
        sign_bit & m,
        smax & m,
        (0x5555_5555_5555_5555u128) & m,
        (0xAAAA_AAAA_AAAA_AAAAu128) & m,
        (0x0F0F_0F0F_0F0F_0F0Fu128) & m,
        (u128::from(width.saturating_sub(1))) & m,
    ];
    let mut rng = SplitMix64::new(seed ^ 0x51A7_E0F1_C39A_2B4Du64);
    let n = num_vars.max(1);
    let mut rows = Vec::with_capacity(64);
    for i in 0usize..64 {
        let mut row = Vec::with_capacity(n.min(super::ir::MAX_SLICE_VARS));
        let (start, stride) = if i < 16 { (i, 5) } else { (i * 3, 7) };
        for &edge in edges.iter().cycle().skip(start % edges.len()).step_by(stride).take(n) {
            let val = if i < 16 {
                edge
            } else if i < 32 {
                edge ^ (u128::from(rng.next_u64()) & 0xF)
            } else {
                (u128::from(rng.next_u64()) | (u128::from(rng.next_u64()) << 64)) & m
            };
            row.push(val & m);
        }
        rows.push(row);
    }
    rows
}

fn eval_sig_64(slice: &AirSlice, vecs: &[Vec<u128>]) -> [EvalOutcome; 64] {
    let mut out = [EvalOutcome::Ok(0); 64];
    for (slot, row) in out.iter_mut().zip(vecs) {
        *slot = eval_slice(slice, row, u32::from(slice.width));
    }
    out
}

fn sig_key(sig: &[EvalOutcome; 64]) -> Option<[u128; 64]> {
    let mut k = [0u128; 64];
    for (slot, &outcome) in k.iter_mut().zip(sig) {
        match outcome {
            EvalOutcome::Ok(v) => *slot = v,
            EvalOutcome::Trap | EvalOutcome::Ub => return None,
        }
    }
    Some(k)
}

fn refines_64(src: &[EvalOutcome; 64], tgt: &[EvalOutcome; 64]) -> bool {
    src.iter().zip(tgt).all(|(&a, &b)| EvalOutcome::refines(a, b))
}

/// Bitwise Hamming + refinement mismatch distance over 64 vectors (for STOKE/MCTS guidance).
fn mismatch_penalty_64(src: &[EvalOutcome; 64], tgt: &[EvalOutcome; 64]) -> u32 {
    let mut pen = 0u32;
    for (&a, &b) in src.iter().zip(tgt) {
        match (a, b) {
            (EvalOutcome::Ub, EvalOutcome::Ok(_) | EvalOutcome::Trap | EvalOutcome::Ub) => {}
            (EvalOutcome::Trap, EvalOutcome::Trap) => {}
            (EvalOutcome::Ok(a), EvalOutcome::Ok(b)) => {
                if a != b {
                    pen = pen.saturating_add(500 + (a ^ b).count_ones() * 20);
                }
            }
            (EvalOutcome::Trap, EvalOutcome::Ok(_) | EvalOutcome::Ub)
            | (EvalOutcome::Ok(_), EvalOutcome::Trap | EvalOutcome::Ub) => {
                pen = pen.saturating_add(4000);
            }
        }
    }
    pen
}

/// Runs hybrid Ruler Enumerative + STOKE MCMC + UCT-MCTS synthesis for `target`, returning the
/// cheapest generalized candidate strictly beating `target` under `cost_model`.
pub(crate) fn synthesize_for_slice<C: CostModel>(
    target: &AirSlice,
    isa: TargetIsa,
    cost_model: &C,
    budget: SynthBudget,
) -> Option<SynthCandidate> {
    let target_cost = cost_model.score_dag(target, isa);
    if target_cost == 0 || target_cost == u32::MAX {
        return None;
    }
    let vecs = build_obs_vectors_64(usize::from(target.num_vars), u32::from(target.width), budget.seed);
    let target_sig = eval_sig_64(target, &vecs);
    let mut best: Option<(AirSlice, u32, SynthMethod, u64)> = None;

    // Collect constants appearing in `target` plus folded pairs so constant reassociation works.
    let mut seed_consts = collect_seed_consts(target);

    // --- Phase 1: Ruler-style Observational-Equivalence Bottom-Up Enumeration ---
    let (enum_best, enum_steps, pool) = run_ruler_enumerative(
        target,
        &target_sig,
        target_cost,
        &vecs,
        &mut seed_consts,
        isa,
        cost_model,
        budget.enum_fuel,
    );
    if let Some((cand, c_cost)) = enum_best {
        best = Some((cand, c_cost, SynthMethod::RulerEnumerative, enum_steps));
    }

    // --- Phase 2: STOKE MCMC Metropolis-Hastings (guided by CostModel + Hamming distance) ---
    let current_best_cost = best.as_ref().map_or(target_cost, |b| b.1);
    if budget.stoke_fuel > 0 && current_best_cost > 0 {
        if let Some((cand, c_cost, steps)) = run_stoke_mcmc(
            target,
            &target_sig,
            current_best_cost,
            &vecs,
            &seed_consts,
            isa,
            cost_model,
            budget.stoke_fuel,
            budget.seed ^ 0xA11C_E001,
        ) {
            if c_cost < current_best_cost {
                best = Some((cand, c_cost, SynthMethod::StokeMcmc, enum_steps + steps));
            }
        }
    }

    // --- Phase 3: AlphaDev-style UCT-MCTS over DAG contractions & op substitutions ---
    let current_best_cost = best.as_ref().map_or(target_cost, |b| b.1);
    if budget.mcts_fuel > 0 && current_best_cost > 0 {
        if let Some((cand, c_cost, steps)) = run_uct_mcts(
            target,
            &target_sig,
            current_best_cost,
            &vecs,
            &pool,
            isa,
            cost_model,
            budget.mcts_fuel,
            budget.seed ^ 0xB0B0_C0DE,
        ) {
            if c_cost < current_best_cost {
                best = Some((cand, c_cost, SynthMethod::UctMcts, enum_steps + steps));
            }
        }
    }

    let (replacement, replacement_cost_milli, method, steps_used) = best?;
    if replacement_cost_milli >= target_cost {
        return None;
    }

    // --- Phase 4: Ruler Anti-Unification (generalize concrete slice pair into DataRule pattern) ---
    let (lhs_pat, rhs_pat, conds) = anti_unify_rule(target, &replacement, &vecs)?;
    let Ok(cost_delta_milli) = i32::try_from(target_cost - replacement_cost_milli) else {
        return None;
    };
    let name = derive_rule_name(&lhs_pat, &rhs_pat);

    Some(SynthCandidate {
        name,
        target: target.clone(),
        replacement,
        lhs_pat,
        rhs_pat,
        conds,
        target_cost_milli: target_cost,
        replacement_cost_milli,
        cost_delta_milli,
        method,
        steps_used,
    })
}

fn collect_seed_consts(target: &AirSlice) -> Vec<u128> {
    let m = width_mask(u32::from(target.width));
    let mut raw = Vec::new();
    for node in &target.nodes {
        match node {
            SliceNode::Const(c) => raw.push(*c & m),
            SliceNode::AllOnes => raw.push(m),
            SliceNode::Var(_) | SliceNode::Op { .. } => {}
        }
    }
    let mut out = vec![0u128, 1u128, m];
    for &c in &raw {
        out.push(c);
        if c > 0 && c.is_power_of_two() {
            out.push(u128::from(c.trailing_zeros()));
            out.push(c - 1);
        }
    }
    for (i, &a) in raw.iter().enumerate() {
        for &b in raw.iter().skip(i + 1) {
            out.push(a.wrapping_add(b) & m);
            out.push(a.wrapping_sub(b) & m);
            out.push(b.wrapping_sub(a) & m);
            out.push(a & b);
            out.push(a | b);
            out.push(a ^ b);
            out.push(a.wrapping_mul(b) & m);
        }
    }
    out.sort_unstable();
    out.dedup();
    out.truncate(12);
    out
}

fn run_ruler_enumerative<C: CostModel>(
    target: &AirSlice,
    target_sig: &[EvalOutcome; 64],
    target_cost: u32,
    vecs: &[Vec<u128>],
    seed_consts: &mut [u128],
    isa: TargetIsa,
    cost_model: &C,
    fuel: u64,
) -> (Option<(AirSlice, u32)>, u64, Vec<AirSlice>) {
    let mut steps = 0u64;
    let mut best: Option<(AirSlice, u32)> = None;
    let width = target.width;
    let m = width_mask(u32::from(width));

    // Map observational 64-vector signature -> cheapest canonical slice representative.
    let mut classes: BTreeMap<[u128; 64], (AirSlice, u32)> = BTreeMap::new();
    let mut frontier: Vec<AirSlice> = Vec::new();

    let consider = |cand: AirSlice,
                        steps: &mut u64,
                        best: &mut Option<(AirSlice, u32)>,
                        classes: &mut BTreeMap<[u128; 64], (AirSlice, u32)>,
                        next_layer: &mut Vec<AirSlice>| {
        *steps += 1;
        let c_cost = cost_model.score_dag(&cand, isa);
        if c_cost >= target_cost {
            return;
        }
        let sig = eval_sig_64(&cand, vecs);
        if refines_64(target_sig, &sig) {
            let better = match best.as_ref() {
                None => true,
                Some((_, old_cost)) => c_cost < *old_cost,
            };
            if better {
                *best = Some((cand.clone(), c_cost));
            }
        }
        if let Some(key) = sig_key(&sig) {
            let insert = match classes.get(&key) {
                None => true,
                Some((_, old_cost)) => c_cost < *old_cost,
            };
            if insert {
                classes.insert(key, (cand.clone(), c_cost));
                next_layer.push(cand);
            }
        }
    };

    // Depth 0: variables and seed constants (preserving exact input slots `?0..?n`).
    let mut layer0 = Vec::new();
    for v in 0..target.num_vars {
        if steps >= fuel {
            break;
        }
        let s = AirSlice::from_nodes_preserving_vars(
            vec![SliceNode::Var(v)],
            0,
            width,
            target.num_vars,
            "enum::var",
        );
        consider(s, &mut steps, &mut best, &mut classes, &mut layer0);
    }
    for &c in seed_consts.iter() {
        if steps >= fuel {
            break;
        }
        let node = if c == m { SliceNode::AllOnes } else { SliceNode::Const(c) };
        let s = AirSlice::from_nodes_preserving_vars(
            vec![node],
            0,
            width,
            target.num_vars,
            "enum::const",
        );
        consider(s, &mut steps, &mut best, &mut classes, &mut layer0);
    }
    frontier.extend(layer0);

    // If depth 0 already found a 0-cost variable/const identity, stop early!
    if best.as_ref().is_some_and(|(_, c)| *c <= 350) {
        return (best, steps, frontier);
    }

    let unary_ops = [SliceOp::Not, SliceOp::Neg];
    let mut binary_ops = vec![
        SliceOp::And,
        SliceOp::Or,
        SliceOp::Xor,
        SliceOp::Add,
        SliceOp::Sub,
        SliceOp::Shl,
        SliceOp::Lshr,
        SliceOp::Ashr,
    ];
    // Include min/max ops when target uses them so branchless idioms synthesize cleanly.
    for node in &target.nodes {
        if let SliceNode::Op { op, .. } = node {
            if matches!(op, SliceOp::Umin | SliceOp::Umax | SliceOp::Smin | SliceOp::Smax)
                && !binary_ops.contains(op)
            {
                binary_ops.push(*op);
            }
        }
    }

    // Depth 1 and Depth 2 bottom-up synthesis with Ruler observational pruning.
    for depth in 0..2 {
        if steps >= fuel {
            break;
        }
        let snapshot: Vec<AirSlice> = frontier.iter().take(if depth == 0 { 16 } else { 20 }).cloned().collect();
        let mut next_layer = Vec::new();

        // Unary ops
        for a in &snapshot {
            for &op in &unary_ops {
                if steps >= fuel {
                    break;
                }
                if let Some(comb) = combine_unary(op, a, width) {
                    consider(comb, &mut steps, &mut best, &mut classes, &mut next_layer);
                }
            }
        }

        // Binary ops
        'outer: for (i, a) in snapshot.iter().enumerate() {
            for (j, b) in snapshot.iter().enumerate() {
                for &op in &binary_ops {
                    if steps >= fuel {
                        break 'outer;
                    }
                    if op.is_commutative() && j < i {
                        continue;
                    }
                    if let Some(comb) = combine_binary(op, a, b, width) {
                        consider(comb, &mut steps, &mut best, &mut classes, &mut next_layer);
                    }
                }
            }
        }

        // Keep cheapest frontier representatives for the next depth level.
        next_layer.sort_by_key(|s| (cost_model.score_dag(s, isa), s.hash));
        next_layer.truncate(24);
        frontier.extend(next_layer);
        frontier.sort_by_key(|s| (cost_model.score_dag(s, isa), s.hash));
        frontier.dedup_by_key(|s| s.hash);
        frontier.truncate(28);

        // Early exit if we found a single-op or 0-op optimal replacement.
        if best.as_ref().is_some_and(|(s, _)| s.op_count() <= 1) {
            break;
        }
    }

    (best, steps, frontier)
}

fn combine_unary(op: SliceOp, a: &AirSlice, width: u8) -> Option<AirSlice> {
    if a.nodes.len() + 1 > 16 {
        return None;
    }
    let mut nodes = a.nodes.clone();
    let Ok(root) = u8::try_from(nodes.len()) else { return None };
    nodes.push(SliceNode::Op { op, args: vec![a.root], flags: 0 });
    Some(AirSlice::from_nodes_preserving_vars(nodes, root, width, a.num_vars, "enum::unary"))
}

fn combine_binary(op: SliceOp, a: &AirSlice, b: &AirSlice, width: u8) -> Option<AirSlice> {
    if a.nodes.len() + b.nodes.len() + 1 > 16 {
        return None;
    }
    let mut nodes = a.nodes.clone();
    let Ok(offset) = u8::try_from(nodes.len()) else { return None };
    for node in &b.nodes {
        let shifted = match node {
            SliceNode::Op { op: cop, args, flags } => SliceNode::Op {
                op: *cop,
                args: args.iter().map(|&x| x.checked_add(offset)).collect::<Option<_>>()?,
                flags: *flags,
            },
            SliceNode::Var(_) | SliceNode::Const(_) | SliceNode::AllOnes => node.clone(),
        };
        nodes.push(shifted);
    }
    let Ok(root) = u8::try_from(nodes.len()) else { return None };
    nodes.push(SliceNode::Op { op, args: vec![a.root, b.root.checked_add(offset)?], flags: 0 });
    Some(AirSlice::from_nodes_preserving_vars(
        nodes,
        root,
        width,
        a.num_vars.max(b.num_vars),
        "enum::binary",
    ))
}

/// STOKE-style Metropolis-Hastings MCMC search over DAG mutations (deterministic fuel & seed).
fn run_stoke_mcmc<C: CostModel>(
    target: &AirSlice,
    target_sig: &[EvalOutcome; 64],
    best_cost_bound: u32,
    vecs: &[Vec<u128>],
    seed_consts: &[u128],
    isa: TargetIsa,
    cost_model: &C,
    fuel: u64,
    seed: u64,
) -> Option<(AirSlice, u32, u64)> {
    let mut rng = SplitMix64::new(seed);
    let mut current = target.clone();
    let mut current_energy = f64::from(cost_model.score_dag(&current, isa));
    let mut best: Option<(AirSlice, u32)> = None;
    let mut best_cost = best_cost_bound;
    let mut steps = 0u64;

    while steps < fuel {
        steps += 1;
        let cand = mutate_slice(&current, seed_consts, &mut rng)?;
        let c_cost = cost_model.score_dag(&cand, isa);
        let c_sig = eval_sig_64(&cand, vecs);
        let pen = mismatch_penalty_64(target_sig, &c_sig);

        if pen == 0 && refines_64(target_sig, &c_sig) && c_cost < best_cost {
            best_cost = c_cost;
            best = Some((cand.clone(), c_cost));
        }

        let cand_energy = f64::from(c_cost) + f64::from(pen);
        let delta = cand_energy - current_energy;
        // Deterministic Metropolis-Hastings acceptance at fixed beta = 0.002.
        let accept = if delta <= 0.0 {
            true
        } else {
            let prob = (-0.002 * delta).exp();
            rng.next_f64() < prob
        };
        if accept {
            current = cand;
            current_energy = cand_energy;
        }
    }

    best.map(|(s, c)| (s, c, steps))
}

fn mutate_slice(slice: &AirSlice, seed_consts: &[u128], rng: &mut SplitMix64) -> Option<AirSlice> {
    let mut nodes = slice.nodes.clone();
    let mut root = slice.root;
    let op_indices: Vec<usize> = nodes
        .iter()
        .enumerate()
        .filter_map(|(i, n)| matches!(n, SliceNode::Op { .. }).then_some(i))
        .collect();
    if op_indices.is_empty() {
        return Some(slice.clone());
    }
    let choice = rng.next_usize(4);
    let &idx = op_indices.get(rng.next_usize(op_indices.len()))?;
    match choice {
        0 => {
            // Contract an op node directly into one of its children (peephole elimination).
            if let SliceNode::Op { args, .. } = nodes.get(idx)? {
                if !args.is_empty() {
                    let &child = args.get(rng.next_usize(args.len()))?;
                    if idx == usize::from(root) {
                        root = child;
                    } else {
                        for n in &mut nodes {
                            if let SliceNode::Op { args: a, .. } = n {
                                for x in a.iter_mut() {
                                    if usize::from(*x) == idx {
                                        *x = child;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        1 => {
            // Mutate binary op kind among ALU/bitwise family.
            let family = [
                SliceOp::Add,
                SliceOp::Sub,
                SliceOp::And,
                SliceOp::Or,
                SliceOp::Xor,
                SliceOp::Shl,
                SliceOp::Lshr,
                SliceOp::Ashr,
            ];
            if let SliceNode::Op { op, args, flags } = nodes.get_mut(idx)? {
                if args.len() == 2 {
                    *op = *family.get(rng.next_usize(family.len()))?;
                    *flags = 0;
                }
            }
        }
        2 => {
            // Replace an operand with a variable or seed constant.
            let new_leaf = if rng.next_usize(2) == 0 && slice.num_vars > 0 {
                let Ok(v) = u8::try_from(rng.next_usize(usize::from(slice.num_vars))) else { return None };
                SliceNode::Var(v)
            } else if !seed_consts.is_empty() {
                SliceNode::Const(*seed_consts.get(rng.next_usize(seed_consts.len()))?)
            } else {
                SliceNode::Const(0)
            };
            if nodes.len() < 24 {
                let Ok(leaf_id) = u8::try_from(nodes.len()) else { return None };
                nodes.push(new_leaf);
                if let SliceNode::Op { args, .. } = nodes.get_mut(idx)? {
                    if !args.is_empty() {
                        let slot = rng.next_usize(args.len());
                        *args.get_mut(slot)? = leaf_id;
                    }
                }
            }
        }
        _ => {
            // Swap operands of a non-commutative binary op.
            if let SliceNode::Op { args, .. } = nodes.get_mut(idx)? {
                if args.len() == 2 {
                    args.reverse();
                }
            }
        }
    }
    Some(AirSlice::from_nodes_preserving_vars(nodes, root, slice.width, slice.num_vars, "stoke::mut"))
}

/// AlphaDev-style UCT-MCTS search over bounded sub-DAG replacement moves (deterministic fuel).
fn run_uct_mcts<C: CostModel>(
    target: &AirSlice,
    target_sig: &[EvalOutcome; 64],
    best_cost_bound: u32,
    vecs: &[Vec<u128>],
    pool: &[AirSlice],
    isa: TargetIsa,
    cost_model: &C,
    fuel: u64,
    seed: u64,
) -> Option<(AirSlice, u32, u64)> {
    struct MctsNode {
        slice: AirSlice,
        visits: u32,
        total_reward: f64,
        children: Vec<usize>,
        expanded: bool,
    }

    let target_cost = f64::from(cost_model.score_dag(target, isa).max(1));
    let mut tree = vec![MctsNode {
        slice: target.clone(),
        visits: 1,
        total_reward: 0.0,
        children: Vec::new(),
        expanded: false,
    }];
    let mut rng = SplitMix64::new(seed);
    let mut best: Option<(AirSlice, u32)> = None;
    let mut best_cost = best_cost_bound;
    let mut steps = 0u64;

    while steps < fuel && tree.len() < 256 {
        steps += 1;
        // Selection via UCB1.
        let mut path = vec![0usize];
        let mut cur = 0usize;
        loop {
            let parent = tree.get(cur)?;
            if !parent.expanded || parent.children.is_empty() {
                break;
            }
            let parent_visits = f64::from(parent.visits).max(1.0);
            let mut best_child = *parent.children.first()?;
            let mut best_ucb = f64::NEG_INFINITY;
            for &ch in &parent.children {
                let n = tree.get(ch)?;
                let ucb = if n.visits == 0 {
                    f64::INFINITY
                } else {
                    (n.total_reward / f64::from(n.visits))
                        + 1.414 * (parent_visits.ln() / f64::from(n.visits)).sqrt()
                };
                if ucb > best_ucb {
                    best_ucb = ucb;
                    best_child = ch;
                }
            }
            cur = best_child;
            path.push(cur);
        }

        // Expansion: generate deterministic contractions & pool combinations.
        let parent = tree.get_mut(cur)?;
        if !parent.expanded {
            parent.expanded = true;
            let parent_slice = parent.slice.clone();
            let mut proposals = Vec::new();
            for _ in 0..4 {
                proposals.push(mutate_slice(&parent_slice, &[0, 1], &mut rng)?);
            }
            if !pool.is_empty() {
                let a = pool.get(rng.next_usize(pool.len()))?;
                let b = pool.get(rng.next_usize(pool.len()))?;
                for op in [SliceOp::Add, SliceOp::Sub, SliceOp::And, SliceOp::Or, SliceOp::Xor] {
                    if let Some(c) = combine_binary(op, a, b, target.width) {
                        proposals.push(c);
                    }
                }
            }
            for prop in proposals {
                if tree.len() >= 256 {
                    break;
                }
                let child_id = tree.len();
                tree.push(MctsNode {
                    slice: prop,
                    visits: 0,
                    total_reward: 0.0,
                    children: Vec::new(),
                    expanded: false,
                });
                tree.get_mut(cur)?.children.push(child_id);
            }
        }

        let eval_idx = if let Some(&ch) = tree.get(cur)?.children.first() {
            path.push(ch);
            ch
        } else {
            cur
        };

        let cand = &tree.get(eval_idx)?.slice;
        let c_cost = cost_model.score_dag(cand, isa);
        let c_sig = eval_sig_64(cand, vecs);
        let pen = mismatch_penalty_64(target_sig, &c_sig);
        let reward = if pen == 0 && refines_64(target_sig, &c_sig) {
            if c_cost < best_cost {
                best_cost = c_cost;
                best = Some((cand.clone(), c_cost));
            }
            ((target_cost - f64::from(c_cost)) / target_cost).clamp(0.0, 2.0) + 1.0
        } else {
            1.0 / (1.0 + f64::from(pen) / 1000.0)
        };

        for node_id in path {
            let node = tree.get_mut(node_id)?;
            node.visits = node.visits.checked_add(1)?;
            node.total_reward += reward;
        }
    }

    best.map(|(s, c)| (s, c, steps))
}

// ---------------------------------------------------------------------------
// Ruler Anti-Unification (Generalizing Concrete Slices -> Pattern Rules)
// ---------------------------------------------------------------------------

/// Generalizes concrete constants & subexpressions in `(lhs, rhs)` into reusable `PatExpr` rules
/// with `ConstPred` guards and `ConstFold` RHS expressions when verified on fresh probe constants.
pub(crate) fn anti_unify_rule(
    lhs: &AirSlice,
    rhs: &AirSlice,
    vecs: &[Vec<u128>],
) -> Option<(PatExpr, PatExpr, Vec<SideCond>)> {
    let mut conds = Vec::new();
    let rf = lhs.root_flags();
    if (rf & FLAG_NSW) != 0 {
        conds.push(SideCond::NoSignedWrap);
    }
    if (rf & FLAG_NUW) != 0 {
        conds.push(SideCond::NoUnsignedWrap);
    }
    if (rf & FLAG_EXACT) != 0 {
        conds.push(SideCond::Exact);
    }
    if (rf & FLAG_IN_RANGE) != 0 {
        conds.push(SideCond::InRange);
    }
    if (rf & FLAG_DISJOINT) != 0 {
        conds.push(SideCond::Disjoint);
    }

    let raw_lhs = PatExpr::from_slice(lhs)?;
    let raw_rhs = PatExpr::from_slice(rhs)?;
    let width = u32::from(lhs.width);
    let m = width_mask(width);

    // Check if LHS has 2 concrete non-trivial constants and RHS has 1 constant that is a
    // constant-fold of them (e.g. `(add (add ?0 5) 7) => (add ?0 12)` -> `(@add #0 #1)`).
    let mut lhs_consts = Vec::new();
    collect_lits(&raw_lhs, &mut lhs_consts);
    let mut rhs_consts = Vec::new();
    collect_lits(&raw_rhs, &mut rhs_consts);

    if let ([a, b], [r]) = (lhs_consts.as_slice(), rhs_consts.as_slice()) {
        let (c0, c1, cr) = (u128::from(*a), u128::from(*b), u128::from(*r));
        let bin_folds = [
            ConstFoldOp::Add,
            ConstFoldOp::Sub,
            ConstFoldOp::Mul,
            ConstFoldOp::And,
            ConstFoldOp::Or,
            ConstFoldOp::Xor,
        ];
        for fop in bin_folds {
            if fop.eval(c0, c1, width) == (cr & m) {
                let mut slot = 0u8;
                let gen_lhs = replace_lits_with_const_slots(&raw_lhs, &mut slot, ConstPred::Any);
                let gen_rhs = replace_single_lit_with_fold(
                    &raw_rhs,
                    PatExpr::ConstFold { op: fop, lhs_slot: 0, rhs_slot: 1 },
                );
                // Probe with 3 independent constant pairs to confirm parametric generality!
                let probes = [(3u128, 11u128), (19u128, 42u128), (0xFFu128, 0x3Cu128)];
                let ok = probes.iter().all(|&(p0, p1)| {
                    vecs.iter().take(16).all(|row| {
                        let a = gen_lhs.eval(row, &[p0, p1], rf, width);
                        let b = gen_rhs.eval(row, &[p0, p1], 0, width);
                        EvalOutcome::refines(a, b)
                    })
                });
                if ok {
                    return Some((gen_lhs, gen_rhs, conds));
                }
            }
        }
    }

    // Check 1-constant power-of-two strength reductions (e.g. `(mul ?0 8) => (shl ?0 3)` -> `#0:pow2`, `(@ctz #0)`).
    if let ([a], [r]) = (lhs_consts.as_slice(), rhs_consts.as_slice()) {
        let c0 = u128::from(*a);
        let cr = u128::from(*r);
        if c0 > 1 && c0.is_power_of_two() {
            for (pred, fop) in [
                (ConstPred::IsPowerOfTwo, ConstFoldOp::Ctz),
                (ConstPred::IsPowerOfTwo, ConstFoldOp::Dec),
            ] {
                if fop.eval(c0, 0, width) == (cr & m) {
                    let mut slot = 0u8;
                    let gen_lhs = replace_lits_with_const_slots(&raw_lhs, &mut slot, pred);
                    let gen_rhs = replace_single_lit_with_fold(
                        &raw_rhs,
                        PatExpr::ConstFold { op: fop, lhs_slot: 0, rhs_slot: 0 },
                    );
                    let probes = [2u128, 4u128, 16u128, 64u128];
                    let ok = probes.iter().all(|&p0| {
                        vecs.iter().take(16).all(|row| {
                            let a = gen_lhs.eval(row, &[p0], rf, width);
                            let b = gen_rhs.eval(row, &[p0], 0, width);
                            EvalOutcome::refines(a, b)
                        })
                    });
                    if ok {
                        return Some((gen_lhs, gen_rhs, conds));
                    }
                }
            }
        }
    }

    Some((raw_lhs, raw_rhs, conds))
}

fn collect_lits(pat: &PatExpr, out: &mut Vec<u64>) {
    match pat {
        PatExpr::Lit(v) if *v > 1 => out.push(*v),
        PatExpr::Op { args, .. } => {
            for a in args {
                collect_lits(a, out);
            }
        }
        PatExpr::Var(_) | PatExpr::Lit(_) | PatExpr::LitAllOnes | PatExpr::Const { .. } | PatExpr::ConstFold { .. } => {}
    }
}

fn replace_lits_with_const_slots(pat: &PatExpr, next_slot: &mut u8, pred: ConstPred) -> PatExpr {
    match pat {
        PatExpr::Lit(v) if *v > 1 => {
            let s = *next_slot;
            *next_slot = next_slot.saturating_add(1);
            PatExpr::Const { slot: s, pred }
        }
        PatExpr::Op { op, args } => PatExpr::Op {
            op: *op,
            args: args
                .iter()
                .map(|a| replace_lits_with_const_slots(a, next_slot, pred))
                .collect(),
        },
        PatExpr::Var(_) | PatExpr::Lit(_) | PatExpr::LitAllOnes
        | PatExpr::Const { .. } | PatExpr::ConstFold { .. } => pat.clone(),
    }
}

fn replace_single_lit_with_fold(pat: &PatExpr, fold: PatExpr) -> PatExpr {
    match pat {
        PatExpr::Lit(v) if *v > 1 => fold,
        PatExpr::Op { op, args } => PatExpr::Op {
            op: *op,
            args: args
                .iter()
                .map(|a| replace_single_lit_with_fold(a, fold.clone()))
                .collect(),
        },
        PatExpr::Var(_) | PatExpr::Lit(_) | PatExpr::LitAllOnes
        | PatExpr::Const { .. } | PatExpr::ConstFold { .. } => pat.clone(),
    }
}

fn derive_rule_name(lhs: &PatExpr, rhs: &PatExpr) -> String {
    let mut raw = format!("{}_to_{}", lhs.format_sexpr(), rhs.format_sexpr());
    raw.retain(|c| c.is_ascii_alphanumeric() || c == '_');
    let digest = blaze_blake3::hash(format!("{} => {}", lhs.format_sexpr(), rhs.format_sexpr()).as_bytes());
    let [a, b, c, ..] = digest;
    let short = format!("{a:02x}{b:02x}{c:02x}");
    let prefix: String = raw.chars().take(28).collect();
    format!("so_{prefix}_{short}")
}
