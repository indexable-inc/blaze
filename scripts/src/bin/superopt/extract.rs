//! Module 1 — Corpus Slice Harvester (`extract.rs`).
//!
//! Harvests bounded straight-line & branchless `AIR` expression DAGs (2..=16 ops) from:
//! - A local Rust crate / workspace directory,
//! - Blaze's shared corpus mirror (`$HOME/<blaze_paths::ROOT>/corpus-mirror`, matching `corpus`),
//! - Optional `.blzpgo` profile weight files,
//! - Or the built-in offline `--seed-bank` for zero-mirror runs and deterministic tests.
//!
//! Alpha-renames inputs canonically, deduplicates by structural BLAKE3 digest, ranks by
//! `corpus_frequency * pgo_weight`, and flags non-local CFG/memory/loop idioms for
//! `StructuralPassProposal` escalation.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use super::ir::{AirSlice, MAX_SLICE_OPS, MAX_SLICE_VARS, SliceNode, SliceOp};

/// Non-local hot pattern detected in corpus that cannot be solved by a local expression rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StructuralCandidate {
    pub(crate) id: String,
    pub(crate) category: String,
    pub(crate) summary: String,
    pub(crate) example_snippet: String,
    pub(crate) corpus_hits: u32,
    pub(crate) pgo_weight: u64,
    pub(crate) suggested_ir_layer: String,
}

impl StructuralCandidate {
    pub(crate) fn impact_score(&self) -> u128 {
        u128::from(self.corpus_hits.max(1)) * u128::from(self.pgo_weight.max(1))
    }
}

/// Complete output of corpus slice harvesting.
#[derive(Clone, Debug, Default)]
pub(crate) struct HarvestResult {
    pub(crate) slices: Vec<AirSlice>,
    pub(crate) structural: Vec<StructuralCandidate>,
    pub(crate) files_scanned: usize,
    pub(crate) raw_slices_found: usize,
}

/// Returns the canonical default corpus mirror directory (`$HOME/.blaze/corpus-mirror`)
/// constructed via `blaze_paths::ROOT` (zero raw `.blaze/` literals).
pub(crate) fn default_corpus_mirror() -> Option<PathBuf> {
    let home = std::env::var_os("HOME")?;
    Some(PathBuf::from(home).join(blaze_paths::ROOT).join("corpus-mirror"))
}

/// Loads optional `.blzpgo` function/site weights (`<name> <u64>` or `<name>\t<u64>` lines).
pub(crate) fn load_pgo_weights(path: &Path) -> Result<BTreeMap<String, u64>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("read pgo profile {}: {e}", path.display()))?;
    let mut weights = BTreeMap::new();
    for (idx, line) in text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') || trimmed.starts_with("BPG") {
            continue;
        }
        let mut parts = trimmed.split_whitespace();
        let (Some(sym), Some(w_str)) = (parts.next(), parts.next()) else {
            return Err(format!("{}:{}: expected symbol and weight", path.display(), idx + 1));
        };
        let w = w_str.parse::<u64>()
            .map_err(|e| format!("{}:{}: invalid weight: {e}", path.display(), idx + 1))?;
        let total = weights.entry(sym.to_owned()).or_insert(0u64);
        *total = total.checked_add(w.max(1))
            .ok_or_else(|| format!("{}:{}: weight overflow for {sym}", path.display(), idx + 1))?;
    }
    Ok(weights)
}

/// Harvests straight-line slices + non-local structural idioms from `corpus_path` (if provided)
/// and/or the built-in `--seed-bank`, deduplicating by BLAKE3 structural hash and ranking by
/// `corpus_hits * pgo_weight`.
pub(crate) fn harvest_corpus(
    corpus_path: Option<&Path>,
    pgo_weights: &BTreeMap<String, u64>,
    include_seed_bank: bool,
    max_files: usize,
) -> Result<HarvestResult, String> {
    let mut by_hash: BTreeMap<[u8; 32], AirSlice> = BTreeMap::new();
    let mut structural_by_id: BTreeMap<String, StructuralCandidate> = BTreeMap::new();
    let mut files_scanned = 0usize;
    let mut raw_slices_found = 0usize;

    if include_seed_bank {
        for mut slice in builtin_seed_bank() {
            raw_slices_found += 1;
            let pgo = pgo_weights.get(&slice.origin).copied().unwrap_or(slice.pgo_weight);
            slice.pgo_weight = pgo.max(1);
            merge_slice(&mut by_hash, slice);
        }
        for cand in builtin_structural_seeds() {
            merge_structural(&mut structural_by_id, cand);
        }
    }

    if let Some(root) = corpus_path {
        let mut rs_files = Vec::new();
        collect_rs_files(root, &mut rs_files, max_files)?;
        rs_files.sort();
        for file in rs_files {
            files_scanned += 1;
            let src = std::fs::read_to_string(&file)
                .map_err(|e| format!("read corpus source {}: {e}", file.display()))?;
            let origin_prefix = file
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_else(|| "corpus.rs".to_owned());
            let (extracted, structs) = extract_from_rust_source(&src, &origin_prefix, pgo_weights);
            raw_slices_found += extracted.len();
            for s in extracted {
                merge_slice(&mut by_hash, s);
            }
            for sc in structs {
                merge_structural(&mut structural_by_id, sc);
            }
        }
    }

    let mut slices: Vec<AirSlice> = by_hash.into_values().collect();
    slices.sort_by(|a, b| {
        b.priority_score()
            .cmp(&a.priority_score())
            .then_with(|| a.hash.cmp(&b.hash))
    });

    let mut structural: Vec<StructuralCandidate> = structural_by_id.into_values().collect();
    structural.sort_by(|a, b| {
        b.impact_score()
            .cmp(&a.impact_score())
            .then_with(|| a.id.cmp(&b.id))
    });

    Ok(HarvestResult { slices, structural, files_scanned, raw_slices_found })
}

fn merge_slice(by_hash: &mut BTreeMap<[u8; 32], AirSlice>, slice: AirSlice) {
    if let Some(existing) = by_hash.get_mut(&slice.hash) {
        existing.corpus_hits = existing.corpus_hits.saturating_add(slice.corpus_hits);
        existing.pgo_weight = existing.pgo_weight.saturating_add(slice.pgo_weight);
    } else {
        by_hash.insert(slice.hash, slice);
    }
}

fn merge_structural(by_id: &mut BTreeMap<String, StructuralCandidate>, cand: StructuralCandidate) {
    if let Some(existing) = by_id.get_mut(&cand.id) {
        existing.corpus_hits = existing.corpus_hits.saturating_add(cand.corpus_hits);
        existing.pgo_weight = existing.pgo_weight.saturating_add(cand.pgo_weight);
    } else {
        by_id.insert(cand.id.clone(), cand);
    }
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>, max_files: usize) -> Result<(), String> {
    if out.len() >= max_files {
        return Ok(());
    }
    if dir.is_file() {
        if dir.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(dir.to_path_buf());
        }
        return Ok(());
    }
    let entries = std::fs::read_dir(dir)
        .map_err(|e| format!("read dir {}: {e}", dir.display()))?;
    let mut paths = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("read entry in {}: {e}", dir.display()))?;
        paths.push(entry.path());
    }
    paths.sort();
    for p in paths {
        if out.len() >= max_files {
            break;
        }
        let kind = p.symlink_metadata()
            .map_err(|e| format!("inspect {}: {e}", p.display()))?.file_type();
        if kind.is_dir() {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(name, "target" | ".git" | "node_modules") {
                continue;
            }
            collect_rs_files(&p, out, max_files)?;
        } else if kind.is_file() && p.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(p);
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Deterministic Straight-Line Rust Expression Harvester (Sans-IO)
// ---------------------------------------------------------------------------

/// Extracts bounded straight-line bitwise/arithmetic expressions (2..=16 ops) and non-local
/// structural patterns from Rust source text.
pub(crate) fn extract_from_rust_source(
    src: &str,
    origin_prefix: &str,
    pgo_weights: &BTreeMap<String, u64>,
) -> (Vec<AirSlice>, Vec<StructuralCandidate>) {
    let mut slices = Vec::new();
    let mut structural = Vec::new();
    let mut current_fn = String::from("anon");
    let mut in_loop_depth = 0usize;

    for (line_idx, raw_line) in src.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with("//") {
            continue;
        }
        if let Some(after_fn) = line.strip_prefix("fn ").or_else(|| line.strip_prefix("pub fn ")) {
            if let Some(name) = after_fn.split('(').next() {
                let clean = name.split('<').next().unwrap_or(name).trim();
                if !clean.is_empty() {
                    current_fn = clean.to_owned();
                }
            }
        }
        if line.starts_with("for ") || line.starts_with("while ") || line.starts_with("loop ") {
            in_loop_depth = in_loop_depth.saturating_add(1);
        }
        if line == "}" && in_loop_depth > 0 {
            in_loop_depth -= 1;
        }

        // Detect non-local structural idioms for LLM pass escalation.
        let pgo_w = pgo_weights.get(&current_fn).copied().unwrap_or(10);
        if in_loop_depth > 0 && line.contains('[') && line.contains(']') && !line.starts_with('#') {
            structural.push(StructuralCandidate {
                id: "loop_checked_slice_index".to_owned(),
                category: "cfg_loop_bce".to_owned(),
                summary: "Repeated bounds-checked slice indexing inside loop body".to_owned(),
                example_snippet: format!("{origin_prefix}:{} `{line}`", line_idx + 1),
                corpus_hits: 1,
                pgo_weight: pgo_w,
                suggested_ir_layer: "blaze_lir::simplify::bce_hoist (SCEV loop-versioning BCE)".to_owned(),
            });
        }
        if line.contains(".get(") && line.contains(".unwrap") {
            structural.push(StructuralCandidate {
                id: "checked_get_unwrap_chain".to_owned(),
                category: "cfg_memory_abi".to_owned(),
                summary: "Option-returning `.get(...).unwrap()` pattern with redundant discriminant branch".to_owned(),
                example_snippet: format!("{origin_prefix}:{} `{line}`", line_idx + 1),
                corpus_hits: 1,
                pgo_weight: pgo_w,
                suggested_ir_layer: "blaze_lir::simplify::rules (colored discriminant folding)".to_owned(),
            });
        }

        // Extract candidate RHS expressions from `let x = <expr>;` or `return <expr>;` or bare expr.
        let expr_candidate = if let Some((_, rhs)) = line.split_once('=') {
            if line.contains("==") || line.contains("!=") || line.contains("<=") || line.contains(">=") {
                None
            } else {
                Some(rhs.trim().trim_end_matches(';').trim())
            }
        } else if let Some(ret) = line.strip_prefix("return ") {
            Some(ret.trim().trim_end_matches(';').trim())
        } else {
            None
        };

        if let Some(expr_str) = expr_candidate {
            if let Some(mut slice) = parse_straight_line_expr(expr_str, 64, &format!("{origin_prefix}::{current_fn}")) {
                let ops = slice.op_count();
                if (2..=MAX_SLICE_OPS).contains(&ops) && usize::from(slice.num_vars) <= MAX_SLICE_VARS {
                    slice.pgo_weight = pgo_w.max(1);
                    slices.push(slice);
                }
            }
        }
    }

    (slices, structural)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Num(u128),
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Bang,
    Shl,
    Shr,
}

fn tokenize_expr(s: &str) -> Option<Vec<Tok>> {
    let bytes = s.as_bytes();
    let mut i = 0;
    let mut toks = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if matches!(b, b' ' | b'\t') {
            i += 1;
            continue;
        }
        // Bound recursive unary and parenthesis chains before any DAG node is built.
        if toks.len() >= 3 * 32 {
            return None;
        }
        match b {
            b'(' => {
                toks.push(Tok::LParen);
                i += 1;
            }
            b')' => {
                toks.push(Tok::RParen);
                i += 1;
            }
            b'+' => {
                toks.push(Tok::Plus);
                i += 1;
            }
            b'-' => {
                toks.push(Tok::Minus);
                i += 1;
            }
            b'*' => {
                toks.push(Tok::Star);
                i += 1;
            }
            b'/' => {
                toks.push(Tok::Slash);
                i += 1;
            }
            b'%' => {
                toks.push(Tok::Percent);
                i += 1;
            }
            b'&' if bytes.get(i + 1) != Some(&b'&') => {
                toks.push(Tok::Amp);
                i += 1;
            }
            b'|' if bytes.get(i + 1) != Some(&b'|') => {
                toks.push(Tok::Pipe);
                i += 1;
            }
            b'^' => {
                toks.push(Tok::Caret);
                i += 1;
            }
            b'!' if bytes.get(i + 1) != Some(&b'=') => {
                toks.push(Tok::Bang);
                i += 1;
            }
            b'<' if bytes.get(i + 1) == Some(&b'<') => {
                toks.push(Tok::Shl);
                i += 2;
            }
            b'>' if bytes.get(i + 1) == Some(&b'>') => {
                toks.push(Tok::Shr);
                i += 2;
            }
            b'0'..=b'9' => {
                let start = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_')
                {
                    i += 1;
                }
                let raw = &s[start..i];
                let clean = raw
                    .trim_end_matches("u64")
                    .trim_end_matches("i64")
                    .trim_end_matches("u32")
                    .trim_end_matches("i32")
                    .trim_end_matches("usize")
                    .replace('_', "");
                let val = if let Some(hex) = clean.strip_prefix("0x") {
                    u128::from_str_radix(hex, 16).ok()?
                } else {
                    clean.parse::<u128>().ok()?
                };
                toks.push(Tok::Num(val));
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let id = &s[start..i];
                if matches!(id, "as" | "if" | "else" | "match" | "mut" | "ref" | "true" | "false") {
                    return None;
                }
                toks.push(Tok::Ident(id.to_owned()));
            }
            _ => return None,
        }
    }
    Some(toks)
}

struct ExprParser<'a> {
    toks: &'a [Tok],
    pos: usize,
    nodes: Vec<SliceNode>,
    vars: BTreeMap<String, u8>,
}

impl<'a> ExprParser<'a> {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn push_node(&mut self, node: SliceNode) -> Option<u8> {
        if self.nodes.len() >= 32 {
            return None;
        }
        let id = self.nodes.len() as u8;
        self.nodes.push(node);
        Some(id)
    }

    fn parse_or(&mut self) -> Option<u8> {
        let mut lhs = self.parse_xor()?;
        while self.peek() == Some(&Tok::Pipe) {
            self.pos += 1;
            let rhs = self.parse_xor()?;
            lhs = self.push_node(SliceNode::Op { op: SliceOp::Or, args: vec![lhs, rhs], flags: 0 })?;
        }
        Some(lhs)
    }

    fn parse_xor(&mut self) -> Option<u8> {
        let mut lhs = self.parse_and()?;
        while self.peek() == Some(&Tok::Caret) {
            self.pos += 1;
            let rhs = self.parse_and()?;
            lhs = self.push_node(SliceNode::Op { op: SliceOp::Xor, args: vec![lhs, rhs], flags: 0 })?;
        }
        Some(lhs)
    }

    fn parse_and(&mut self) -> Option<u8> {
        let mut lhs = self.parse_shift()?;
        while self.peek() == Some(&Tok::Amp) {
            self.pos += 1;
            let rhs = self.parse_shift()?;
            lhs = self.push_node(SliceNode::Op { op: SliceOp::And, args: vec![lhs, rhs], flags: 0 })?;
        }
        Some(lhs)
    }

    fn parse_shift(&mut self) -> Option<u8> {
        let mut lhs = self.parse_add()?;
        while let Some(op) = match self.peek() {
            Some(Tok::Shl) => Some(SliceOp::Shl),
            Some(Tok::Shr) => Some(SliceOp::Lshr),
            None | Some(Tok::Ident(_) | Tok::Num(_) | Tok::LParen | Tok::RParen | Tok::Plus
                | Tok::Minus | Tok::Star | Tok::Slash | Tok::Percent | Tok::Amp | Tok::Pipe
                | Tok::Caret | Tok::Bang) => None,
        } {
            self.pos += 1;
            let rhs = self.parse_add()?;
            lhs = self.push_node(SliceNode::Op { op, args: vec![lhs, rhs], flags: 0 })?;
        }
        Some(lhs)
    }

    fn parse_add(&mut self) -> Option<u8> {
        let mut lhs = self.parse_mul()?;
        while let Some(op) = match self.peek() {
            Some(Tok::Plus) => Some(SliceOp::Add),
            Some(Tok::Minus) => Some(SliceOp::Sub),
            None | Some(Tok::Ident(_) | Tok::Num(_) | Tok::LParen | Tok::RParen | Tok::Shl
                | Tok::Shr | Tok::Star | Tok::Slash | Tok::Percent | Tok::Amp | Tok::Pipe
                | Tok::Caret | Tok::Bang) => None,
        } {
            self.pos += 1;
            let rhs = self.parse_mul()?;
            lhs = self.push_node(SliceNode::Op { op, args: vec![lhs, rhs], flags: 0 })?;
        }
        Some(lhs)
    }

    fn parse_mul(&mut self) -> Option<u8> {
        let mut lhs = self.parse_unary()?;
        while let Some(op) = match self.peek() {
            Some(Tok::Star) => Some(SliceOp::Mul),
            Some(Tok::Slash) => Some(SliceOp::Udiv),
            Some(Tok::Percent) => Some(SliceOp::Urem),
            None | Some(Tok::Ident(_) | Tok::Num(_) | Tok::LParen | Tok::RParen | Tok::Shl
                | Tok::Shr | Tok::Plus | Tok::Minus | Tok::Amp | Tok::Pipe | Tok::Caret | Tok::Bang) => None,
        } {
            self.pos += 1;
            let rhs = self.parse_unary()?;
            lhs = self.push_node(SliceNode::Op { op, args: vec![lhs, rhs], flags: 0 })?;
        }
        Some(lhs)
    }

    fn parse_unary(&mut self) -> Option<u8> {
        match self.peek() {
            Some(Tok::Bang) => {
                self.pos += 1;
                let a = self.parse_unary()?;
                self.push_node(SliceNode::Op { op: SliceOp::Not, args: vec![a], flags: 0 })
            }
            Some(Tok::Minus) => {
                self.pos += 1;
                let a = self.parse_unary()?;
                self.push_node(SliceNode::Op { op: SliceOp::Neg, args: vec![a], flags: 0 })
            }
            None | Some(Tok::Ident(_) | Tok::Num(_) | Tok::LParen | Tok::RParen | Tok::Plus
                | Tok::Star | Tok::Slash | Tok::Percent | Tok::Amp | Tok::Pipe | Tok::Caret
                | Tok::Shl | Tok::Shr) => self.parse_atom(),
        }
    }

    fn parse_atom(&mut self) -> Option<u8> {
        match self.peek()?.clone() {
            Tok::LParen => {
                self.pos += 1;
                let inner = self.parse_or()?;
                if self.peek() != Some(&Tok::RParen) {
                    return None;
                }
                self.pos += 1;
                Some(inner)
            }
            Tok::Num(n) => {
                self.pos += 1;
                self.push_node(SliceNode::Const(n))
            }
            Tok::Ident(name) => {
                self.pos += 1;
                let next_id = self.vars.len() as u8;
                let slot = *self.vars.entry(name).or_insert(next_id);
                if usize::from(slot) >= MAX_SLICE_VARS {
                    return None;
                }
                self.push_node(SliceNode::Var(slot))
            }
            Tok::RParen | Tok::Plus | Tok::Minus | Tok::Star | Tok::Slash | Tok::Percent
            | Tok::Amp | Tok::Pipe | Tok::Caret | Tok::Bang | Tok::Shl | Tok::Shr => None,
        }
    }
}

pub(crate) fn parse_straight_line_expr(src: &str, width: u8, origin: &str) -> Option<AirSlice> {
    let toks = tokenize_expr(src)?;
    if toks.is_empty() {
        return None;
    }
    let mut p = ExprParser { toks: &toks, pos: 0, nodes: Vec::new(), vars: BTreeMap::new() };
    let root = p.parse_or()?;
    if p.pos != toks.len() {
        return None;
    }
    Some(AirSlice::from_nodes(p.nodes, root, width, origin))
}

// ---------------------------------------------------------------------------
// Built-In Offline Seed Bank (Classic Souper/Ruler/Hacker's Delight Slices)
// ---------------------------------------------------------------------------

/// Offline seed bank of high-value real-world straight-line bitvector & arithmetic slices.
pub(crate) fn builtin_seed_bank() -> Vec<AirSlice> {
    let mut out = Vec::new();
    let specs: &[(&str, &str, u32, u64)] = &[
        // Classic Souper / Hacker's Delight identities
        ("seed::add_and_xor", "(x & y) + (x ^ y)", 420, 500),
        ("seed::sub_or_xor", "(x | y) - (x ^ y)", 310, 400),
        ("seed::add_or_and", "(x | y) + (x & y)", 280, 350),
        ("seed::sub_add_cancel", "(x - y) + y", 510, 600),
        ("seed::add_sub_cancel", "(x + y) - y", 490, 550),
        ("seed::xor_xor_cancel", "(x ^ y) ^ y", 380, 420),
        ("seed::add_const_reassoc", "(x + 5) + 7", 610, 800),
        ("seed::and_mask_fold", "(x & 255) & 15", 430, 520),
        ("seed::or_and_absorb", "x | (x & y)", 260, 300),
        ("seed::and_or_absorb", "x & (x | y)", 250, 290),
        ("seed::demorgan_and", "!((!x) & (!y))", 240, 260),
        ("seed::demorgan_or", "!((!x) | (!y))", 230, 250),
        ("seed::sub_and_bic", "x - (x & y)", 350, 410),
        ("seed::not_not", "!(!x)", 410, 450),
        ("seed::neg_neg", "-(-x)", 290, 310),
        ("seed::add_not_one", "(!x) + 1", 300, 320),
        ("seed::and_not_self", "x & (!x)", 220, 210),
        ("seed::or_and_not", "x | ((!x) & y)", 190, 200),
        ("seed::mul_pow2_add", "(x * 8) + (x * 8)", 175, 240),
        // Non-trivial novel superopt candidate: `((x ^ y) + y) - y` -> `x ^ y`
        ("seed::xor_add_sub", "((x ^ y) + y) - y", 145, 220),
        // Novel candidate: `(x & y) | (x ^ y)` -> `x | y`!
        ("seed::or_and_xor", "(x & y) | (x ^ y)", 295, 380),
        // Novel candidate: `(x | y) ^ (x & y)` -> `x ^ y`!
        ("seed::xor_or_and", "(x | y) ^ (x & y)", 265, 340),
    ];

    for &(origin, expr, hits, pgo) in specs {
        if let Some(mut s) = parse_straight_line_expr(expr, 64, origin) {
            s.corpus_hits = hits;
            s.pgo_weight = pgo;
            out.push(s);
        }
    }

    // Add a branchless select seed: `select(c, x, x)` -> `x` and `umin(x, umin(x, y))` -> `umin(x, y)`.
    let mut sel_same = AirSlice::from_nodes(
        vec![
            SliceNode::Var(0),
            SliceNode::Var(1),
            SliceNode::Op { op: SliceOp::Select, args: vec![0, 1, 1], flags: 0 },
        ],
        2,
        64,
        "seed::select_same_arms",
    );
    sel_same.corpus_hits = 210;
    sel_same.pgo_weight = 310;
    out.push(sel_same);

    let mut umin_idem = AirSlice::from_nodes(
        vec![
            SliceNode::Var(0),
            SliceNode::Var(1),
            SliceNode::Op { op: SliceOp::Umin, args: vec![0, 1], flags: 0 },
            SliceNode::Op { op: SliceOp::Umin, args: vec![0, 2], flags: 0 },
        ],
        3,
        64,
        "seed::umin_absorb",
    );
    umin_idem.corpus_hits = 185;
    umin_idem.pgo_weight = 275;
    out.push(umin_idem);

    out
}

fn builtin_structural_seeds() -> Vec<StructuralCandidate> {
    vec![
        StructuralCandidate {
            id: "loop_checked_slice_index".to_owned(),
            category: "cfg_loop_bce".to_owned(),
            summary: "In-loop bounds-checked slice indexing across disjoint arrays (needs SCEV loop versioning + noalias)".to_owned(),
            example_snippet: "for i in 0..n { acc += a[i] * b[i]; }".to_owned(),
            corpus_hits: 840,
            pgo_weight: 5000,
            suggested_ir_layer: "blaze_lir::simplify::bce_hoist + vectorize (loop versioning + NEON/AVX2)".to_owned(),
        },
        StructuralCandidate {
            id: "repeated_map_probe_insert".to_owned(),
            category: "memory_alias_cfg".to_owned(),
            summary: "Contains-key followed by get/insert re-hashing and re-probing the same bucket".to_owned(),
            example_snippet: "if map.contains_key(&k) { map[&k] += 1; } else { map.insert(k, 1); }".to_owned(),
            corpus_hits: 420,
            pgo_weight: 2800,
            suggested_ir_layer: "blaze_lir::simplify::aegraph (entry-API / hash-slot CSE across dominating branch)".to_owned(),
        },
        StructuralCandidate {
            id: "tagged_enum_match_cascade".to_owned(),
            category: "abi_layout_cfg".to_owned(),
            summary: "Repeated discriminant switches on hot enum payloads without niche packing or jump-table lowering".to_owned(),
            example_snippet: "match tok { Tok::A(x) => ..., Tok::B(x) => ..., _ => ... }".to_owned(),
            corpus_hits: 360,
            pgo_weight: 2100,
            suggested_ir_layer: "blaze_build::lower_lir (niche discriminant + branchless table switch)".to_owned(),
        },
    ]
}
