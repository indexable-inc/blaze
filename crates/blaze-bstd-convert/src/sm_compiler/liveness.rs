//! Forward definite availability and backward liveness at suspension points.

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec,
    vec::Vec,
};
use syntax::{Edition, LexedStr, SyntaxKind};

use super::{SmCfg, Terminator};

/// Exact dataflow result: backward liveness intersected with forward definite availability.
#[derive(Debug, Clone)]
pub struct LivenessInfo {
    pub live_in: Vec<BTreeSet<String>>,
    pub live_out: Vec<BTreeSet<String>>,
    pub avail_in: Vec<BTreeSet<String>>,
    pub avail_out: Vec<BTreeSet<String>>,
    /// `suspend_index -> exact minimal sorted list of in-scope live locals saved across that suspension`.
    pub saved_at_suspend: BTreeMap<usize, Vec<String>>,
    pub total_locals: usize,
    pub max_live_at_suspend: usize,
}

/// Compute exact backward liveness (`LIVE_IN`/`LIVE_OUT`) AND forward definite availability
/// (`AVAIL_IN`/`AVAIL_OUT`), so `saved(S) = LIVE_IN(resume(S)) ∩ AVAIL_OUT(S)`:
/// - dead variables are pruned immediately, and
/// - variables declared only in later/disjoint blocks can NEVER leak into earlier states!
/// Invalid edges or excessive dataflow storage yield no block facts. Emission
/// uses the checked entry point below so it can never consume that result.
pub fn compute_liveness(cfg: &SmCfg) -> LivenessInfo {
    try_compute_liveness(cfg).unwrap_or_else(|| LivenessInfo {
        live_in: Vec::new(),
        live_out: Vec::new(),
        avail_in: Vec::new(),
        avail_out: Vec::new(),
        saved_at_suspend: BTreeMap::new(),
        total_locals: 0,
        max_live_at_suspend: 0,
    })
}

pub(super) fn try_compute_liveness(cfg: &SmCfg) -> Option<LivenessInfo> {
    type NameSet<'a> = BTreeSet<&'a str>;
    let n = cfg.blocks.len();
    cfg.blocks.get(cfg.entry.0)?;
    let mut all_locals: NameSet<'_> = cfg
        .local_types
        .keys()
        .map(String::as_str)
        .chain(cfg.params.iter().map(|(p, _)| p.as_str()))
        .collect();
    for bb in &cfg.blocks {
        for stmt in &bb.stmts {
            if let Some(v) = &stmt.defined_var {
                all_locals.insert(v.as_str());
            }
        }
        if let Terminator::Suspend { bind: Some(b), .. } = &bb.term {
            all_locals.insert(b.as_str());
        }
    }

    // Each of four result tables can own every local name in every block.
    // Bound both tree entries and cloned bytes before building the dense sets.
    let row_bytes = all_locals.iter().try_fold(core::mem::size_of::<NameSet<'_>>(), |size, name| {
        size.checked_add(name.len())?.checked_add(64)
    })?;
    if n.checked_mul(row_bytes)? > 32 * 1024 * 1024 {
        return None;
    }

    let mut block_uses = vec![NameSet::new(); n];
    let mut block_defs = vec![NameSet::new(); n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut resume_bound: BTreeMap<usize, &str> = BTreeMap::new();

    for (idx, bb) in cfg.blocks.iter().enumerate() {
        if bb.id.0 != idx {
            return None;
        }
        let mut defined_so_far = NameSet::new();
        for stmt in &bb.stmts {
            for ident in scan_identifiers(&stmt.code, stmt.defined_var.is_some())? {
                if let Some(&loc) = all_locals.get(ident.as_str()) {
                    if !defined_so_far.contains(loc) {
                        block_uses.get_mut(idx)?.insert(loc);
                    }
                }
            }
            if let Some(v) = &stmt.defined_var {
                defined_so_far.insert(v.as_str());
                block_defs.get_mut(idx)?.insert(v.as_str());
            }
        }

        match &bb.term {
            Terminator::Suspend { effect, bind, resume, .. } => {
                preds.get_mut(resume.0)?.push(idx);
                if let Some(b) = bind {
                    resume_bound.insert(resume.0, b.as_str());
                }
                for arg in &effect.args {
                    for ident in scan_identifiers(arg, false)? {
                        if let Some(&loc) = all_locals.get(ident.as_str()) {
                            if !defined_so_far.contains(loc) {
                                block_uses.get_mut(idx)?.insert(loc);
                            }
                        }
                    }
                }
            }
            Terminator::Branch { cond, then_bb, else_bb } => {
                preds.get_mut(then_bb.0)?.push(idx);
                preds.get_mut(else_bb.0)?.push(idx);
                for ident in scan_identifiers(cond, false)? {
                    if let Some(&loc) = all_locals.get(ident.as_str()) {
                        if !defined_so_far.contains(loc) {
                            block_uses.get_mut(idx)?.insert(loc);
                        }
                    }
                }
            }
            Terminator::Match { scrutinee, arms } => {
                for (pattern_and_guard, target) in arms {
                    preds.get_mut(target.0)?.push(idx);
                    for ident in scan_identifiers(pattern_and_guard, false)? {
                        if let Some(&loc) = all_locals.get(ident.as_str()) {
                            if !defined_so_far.contains(loc) {
                                block_uses.get_mut(idx)?.insert(loc);
                            }
                        }
                    }
                }
                for ident in scan_identifiers(scrutinee, false)? {
                    if let Some(&loc) = all_locals.get(ident.as_str()) {
                        if !defined_so_far.contains(loc) {
                            block_uses.get_mut(idx)?.insert(loc);
                        }
                    }
                }
            }
            Terminator::Goto(target) => {
                preds.get_mut(target.0)?.push(idx);
            }
            Terminator::Return(expr) => {
                for ident in scan_identifiers(expr, false)? {
                    if let Some(&loc) = all_locals.get(ident.as_str()) {
                        if !defined_so_far.contains(loc) {
                            block_uses.get_mut(idx)?.insert(loc);
                        }
                    }
                }
            }
            Terminator::Open => {}
        }
    }

    // A resume binding is defined on the suspension edge. Treating it as
    // a block fact is sound only when that edge is the sole way in.
    for &target in resume_bound.keys() {
        if target == cfg.entry.0 || preds.get(target)?.len() != 1 {
            return None;
        }
    }

    // 2a. Forward definite-availability fixpoint (`avail_in`, `avail_out`).
    let entry_params: NameSet<'_> = cfg.params.iter().map(|(p, _)| p.as_str()).collect();
    let mut avail_in: Vec<NameSet<'_>> = (0..n).map(|_| all_locals.iter().copied().collect()).collect();
    let mut avail_out: Vec<NameSet<'_>> = (0..n).map(|_| all_locals.iter().copied().collect()).collect();
    *avail_in.get_mut(cfg.entry.0)? = entry_params;

    // Availability descends from the finite universe, liveness ascends from
    // empty. Only convergence certifies either result, even for long back edges.
    loop {
        let mut changed = false;
        for idx in 0..n {
            if idx != cfg.entry.0 {
                let mut new_in = if let Some((&first, rest)) = preds.get(idx)?.split_first() {
                    let mut acc = avail_out.get(first)?.clone();
                    for &p in rest {
                        let available = avail_out.get(p)?;
                        acc.retain(|v| available.contains(v));
                    }
                    acc
                } else {
                    NameSet::new()
                };
                if let Some(&b) = resume_bound.get(&idx) {
                    new_in.insert(b);
                }
                if &new_in != avail_in.get(idx)? {
                    *avail_in.get_mut(idx)? = new_in;
                    changed = true;
                }
            }
            let mut new_out: NameSet<'_> = avail_in.get(idx)?.iter().copied().collect();
            new_out.extend(block_defs.get(idx)?.iter().copied());
            if &new_out != avail_out.get(idx)? {
                *avail_out.get_mut(idx)? = new_out;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 2b. Backward liveness fixpoint (`live_in`, `live_out`).
    let mut live_in = vec![NameSet::new(); n];
    let mut live_out = vec![NameSet::new(); n];

    loop {
        let mut changed = false;
        for idx in (0..n).rev() {
            let mut out = NameSet::new();
            match &cfg.blocks.get(idx)?.term {
                Terminator::Suspend { resume, bind, .. } => {
                    for &v in live_in.get(resume.0)? {
                        if bind.as_deref() != Some(v) {
                            out.insert(v);
                        }
                    }
                }
                Terminator::Branch { then_bb, else_bb, .. } => {
                    out.extend(live_in.get(then_bb.0)?.iter().copied());
                    out.extend(live_in.get(else_bb.0)?.iter().copied());
                }
                Terminator::Match { arms, .. } => {
                    for (_, target) in arms {
                        out.extend(live_in.get(target.0)?.iter().copied());
                    }
                }
                Terminator::Goto(target) => {
                    out.extend(live_in.get(target.0)?.iter().copied());
                }
                Terminator::Return(_) | Terminator::Open => {}
            }

            let mut inp: BTreeSet<&str> = block_uses.get(idx)?.iter().copied().collect();
            for &v in &out {
                if !block_defs.get(idx)?.contains(v) {
                    inp.insert(v);
                }
            }
            if let Some(&bound) = resume_bound.get(&idx) {
                inp.remove(bound);
            }

            if &out != live_out.get(idx)? || &inp != live_in.get(idx)? {
                *live_out.get_mut(idx)? = out;
                *live_in.get_mut(idx)? = inp;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 2c. Exact saved set = backward-live AND forward-definitely-available!
    let mut saved_at_suspend = BTreeMap::new();
    let mut max_live = 0usize;
    for (idx, bb) in cfg.blocks.iter().enumerate() {
        if let Terminator::Suspend { suspend_index, bind, resume, .. } = &bb.term {
            let available = avail_out.get(idx)?;
            let mut vars: Vec<String> = live_in.get(resume.0)?
                .iter()
                .filter(|&&v| bind.as_deref() != Some(v) && available.contains(v))
                .map(|&v| v.to_owned())
                .collect();
            vars.sort();
            max_live = max_live.max(vars.len());
            if *suspend_index >= cfg.suspend_count || saved_at_suspend.insert(*suspend_index, vars).is_some() {
                return None;
            }
        }
    }

    if saved_at_suspend.len() != cfg.suspend_count {
        return None;
    }

    let own_sets = |sets: Vec<BTreeSet<&str>>| -> Vec<BTreeSet<String>> {
        sets.into_iter().map(|s| s.into_iter().map(str::to_owned).collect()).collect()
    };

    Some(LivenessInfo {
        live_in: own_sets(live_in),
        live_out: own_sets(live_out),
        avail_in: own_sets(avail_in),
        avail_out: own_sets(avail_out),
        saved_at_suspend,
        total_locals: all_locals.len(),
        max_live_at_suspend: max_live,
    })
}

fn scan_identifiers(code: &str, mut before_initializer: bool) -> Option<Vec<String>> {
    if !crate::source_fits(code) {
        return None;
    }
    let lex = LexedStr::new(Edition::CURRENT, code);
    let mut out = Vec::new();
    let mut dot = false;
    let mut previous_ident = None;
    let mut macro_bang = None;
    let mut format_argument = false;
    let mut macro_depth = 0usize;
    for i in 0..lex.len() {
        let kind = lex.kind(i);
        if kind.is_trivia() {
            continue;
        }
        let text = lex.text(i);
        // A comment or literal can contain '=' before the initializer.
        if before_initializer {
            before_initializer = text != "=";
            continue;
        }
        // A literal path or payload containing "{name}" does not read name.
        // The lowered print effect uses format!; only its first argument
        // may capture names. Stay conservative for unknown macro input.
        let capture = format_argument || macro_depth != 0;
        let opens = matches!(text, "(" | "[" | "{");
        format_argument = (format_argument && text == "(")
            || (opens && matches!(macro_bang, Some("format" | "format_args")));
        if opens && (macro_depth != 0 || (macro_bang.is_some() && !format_argument)) {
            macro_depth = macro_depth.checked_add(1)?;
        } else if matches!(text, ")" | "]" | "}") && macro_depth != 0 {
            macro_depth = macro_depth.checked_sub(1)?;
        }
        macro_bang = if text == "!" { previous_ident } else { None };
        previous_ident = (kind == SyntaxKind::IDENT).then_some(text);
        if kind == SyntaxKind::IDENT && !dot {
            out.push(text.to_owned());
        } else if kind == SyntaxKind::STRING && capture {
            // Capture names and dynamic width/precision arguments inside a single
            // string token. Quotes inside raw strings cannot affect later tokens.
            let mut chars = text.char_indices().peekable();
            while let Some((_, ch)) = chars.next() {
                if ch != '{' {
                    continue;
                }
                if matches!(chars.peek(), Some((_, '{'))) {
                    chars.next();
                    continue;
                }
                let mut first = true;
                while let Some((start, c)) = chars.next() {
                    if c == '}' {
                        break;
                    }
                    if c == '_' || c.is_alphabetic() {
                        while chars.peek().is_some_and(|(_, c)| *c == '_' || c.is_alphanumeric()) {
                            chars.next();
                        }
                        let end = chars.peek().map_or(text.len(), |(i, _)| *i);
                        if first || text.get(end..)?.starts_with('$') {
                            out.push(text.get(start..end)?.to_owned());
                        }
                    }
                    first = false;
                }
            }
        }
        dot = text == "." && !dot;
    }
    Some(out)
}
