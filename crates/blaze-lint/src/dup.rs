//! Fast structural duplicate-function detection (`find_duplicates`) and code-health complexity
//! analysis (`analyze_health`) in a single token pass over Rust source files.
//!
//! - **Exact clones** use a 128-bit BLAKE3 digest of body tokens. Simple parameter, let and
//!   loop bindings get IDs in declaration order. This is lexical, without pattern resolution.
//!   Literals, paths and member names keep their spelling.
//! - **Near clones** use the eight smallest distinct hashes of five-token windows per exact
//!   group representative. Index all seven-hash subsets so a common boilerplate shingle
//!   cannot force an all-pairs scan. A pair must share seven hashes, and the larger body
//!   must have at most 1.25 times the smaller body's token count.
//! - **Code-health smells**: flags deep nesting (`>= 5` brace levels inside a function),
//!   oversized/high-branch god functions, and redundant boolean `if cond { true } else { false }`
//!   expressions.
//!
//! Pure, deterministic, `#![no_std]`, `#![forbid(unsafe_code)]`, explicit allocator only.

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::{Alloc, cap::{BTreeMap, Vec}};
use bstd::int::Int as _;
use crate::{LintOutput, Span};

/// One extracted function item with its alpha-normalized BLAKE3 fingerprint and 5-gram shingles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FnFingerprint {
    pub file_id: u32,
    pub range: Span,
    pub name_span: Span,
    pub token_count: u32,
    pub exact_hash: [u8; 16],
    /// Compact deterministic sample of up to 8 smallest 64-bit token 5-gram shingles (MinHash).
    pub minhash: [u64; 8],
    pub shingle_count: u8,
}

/// Kind of duplicate detected between two or more function bodies.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum CloneKind {
    /// Identical structure after alpha-renaming local identifiers.
    ExactClone = 1,
    /// High MinHash shingle overlap (`>= 7/8` = `87.5%`) indicating copy-paste with minor edits.
    NearClone = 2,
}

/// One duplicate pair/group finding, sorted by wasted token volume descending.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DuplicateFinding {
    pub kind: CloneKind,
    pub first_file: u32,
    pub first_range: Span,
    pub second_file: u32,
    pub second_range: Span,
    pub wasted_tokens: u32,
    pub similarity_pct: u8,
}

/// Kind of code-health / maintainability smell detected in a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum HealthKind {
    /// Function body reaches brace nesting depth `>= max_depth`.
    DeepNesting = 1,
    /// Function exceeds token count or branch-point complexity budget.
    HighComplexity = 2,
    /// Redundant `if cond { true } else { false }` or `if cond { false } else { true }`.
    RedundantBoolIf = 3,
}

impl HealthKind {
    pub const fn label(self) -> &'static str {
        match self {
            HealthKind::DeepNesting => "deep-nesting",
            HealthKind::HighComplexity => "high-complexity",
            HealthKind::RedundantBoolIf => "redundant-bool-if",
        }
    }
}

/// Thresholds for [`analyze_health`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HealthLimits {
    /// Minimum non-trivia tokens for duplicate detection (default: `24`).
    pub min_dup_tokens: u32,
    /// Maximum brace nesting inside a function before flagging `DeepNesting` (default: `5`).
    pub max_nesting: u32,
    /// Maximum branch keywords (`if`, `match`, `for`, `while`, `loop`, `&&`, `||`) before flagging (default: `24`).
    pub max_branches: u32,
    /// Maximum non-trivia tokens inside a single function before flagging (default: `320`).
    pub max_fn_tokens: u32,
}

impl HealthLimits {
    pub const DEFAULT: HealthLimits = HealthLimits {
        min_dup_tokens: 24,
        max_nesting: 5,
        max_branches: 24,
        max_fn_tokens: 320,
    };
}

/// One code-health finding on a function or expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HealthFinding {
    pub kind: HealthKind,
    pub range: Span,
    pub metric: u32,
    pub limit: u32,
}

#[derive(Clone, Copy)]
struct Tok {
    kind: TokenKind,
    start: u32,
    end: u32,
}

impl Tok {
    fn spelling(self, text: &str) -> &str {
        Span::new(self.start, self.end).of(text)
    }

    fn ident(self) -> bool {
        matches!(self.kind, TokenKind::Ident | TokenKind::RawIdent)
    }

    fn opens_group(self) -> bool {
        matches!(self.kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace)
    }

    fn closes_group(self) -> bool {
        matches!(self.kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace)
    }
}

// Keep source offsets valid in the original file even if the span limit
// falls inside a code point. Each token consumes at least one byte.
fn source_prefix(text: &str, limit: u32) -> &str {
    let mut end = limit.widen_to::<usize>().min(text.len());
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    &text[..end]
}

fn lex(text: &str) -> Vec<Tok> using alloc: Alloc<'_> {
    let text = source_prefix(text, u32::MAX);
    // A large comment may produce no tokens at all.
    let mut toks = Vec::with_capacity((text.len() / 5 + 8).min(64 * 1024));
    let mut pos = 0;
    for t in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        pos += t.len;
        if !matches!(t.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            toks.push(Tok { kind: t.kind, start, end: pos });
        }
    }
    toks
}

struct Header {
    params: core::ops::Range<usize>,
    open: usize,
}

// Both scanners skip function pointers, declarations and parentheses in generic bounds.
fn header(toks: &[Tok], text: &str, i: usize) -> Option<Header> {
    let keyword = toks.get(i)?;
    if keyword.kind != TokenKind::Ident || keyword.spelling(text) != "fn" || !toks.get(i + 1)?.ident() {
        return None;
    }
    let mut groups = 0usize;
    let mut angles = 0usize;
    let mut contract = false;
    let mut start = None;
    let mut params = None;
    for (j, &tok) in toks.iter().enumerate().skip(i + 2) {
        // Stop malformed headers at the next named function. A function
        // pointer in a bound or parameter has no name after its keyword.
        if tok.kind == TokenKind::Ident && tok.spelling(text) == "fn"
            && toks.get(j + 1).is_some_and(|t| t.ident())
        {
            return None;
        }
        let prev = toks.get(j - 1)?;
        if groups == 0 {
            // A contract is an expression, so its comparisons cannot change
            // the signature's generic depth or hide the following body.
            if params.is_some() && angles == 0 && tok.kind == TokenKind::Ident
                && matches!(tok.spelling(text), "requires" | "ensures" | "decreases")
                && !matches!(prev.kind, TokenKind::Colon | TokenKind::Dot)
            {
                contract = true;
            }
            if !contract && tok.kind == TokenKind::Lt {
                angles += 1;
            } else if !contract && tok.kind == TokenKind::Gt && !matches!(prev.kind, TokenKind::Minus | TokenKind::Or) {
                angles = angles.checked_sub(1)?;
            } else if angles == 0 {
                if tok.kind == TokenKind::OpenBrace {
                    // A contextual keyword after `->` or `::` names the return type.
                    let type_name = j >= 3 && matches!(
                        (toks.get(j - 3)?.kind, toks.get(j - 2)?.kind),
                        (TokenKind::Colon, TokenKind::Colon) | (TokenKind::Minus, TokenKind::Gt)
                    );
                    if !crate::rules::signature_group(true, prev.spelling(text), type_name) {
                        return Some(Header { params: params?, open: j });
                    }
                }
                if tok.kind == TokenKind::Semi {
                    return None;
                }
                if tok.kind == TokenKind::OpenParen && start.is_none() {
                    start = Some(j + 1);
                }
            }
        }
        if tok.opens_group() {
            groups += 1;
        } else if tok.closes_group() {
            groups = groups.checked_sub(1)?;
            if groups == 0 && angles == 0 && params.is_none() && tok.kind == TokenKind::CloseParen {
                params = Some((start?)..j);
            }
        }
    }
    None
}

struct Binding<'a> {
    word: &'a str,
    depth: usize,
    // A shadowing declaration still sees the previous binding in its initializer.
    pending: Option<TokenKind>,
}

fn value_name(word: &str) -> bool {
    !matches!(word, "self" | "mut" | "ref" | "_")
        && !word.strip_prefix("r#").unwrap_or(word).as_bytes().first().is_some_and(u8::is_ascii_uppercase)
}

fn seed_params<'a>(params: &[Tok], text: &'a str, locals: &mut Vec<Binding<'a>>) using alloc: Alloc<'_> {
    let mut depth = 0usize;
    let mut in_type = false;
    for (i, tok) in params.iter().enumerate() {
        if depth == 0 && tok.kind == TokenKind::Comma {
            in_type = false;
        } else if depth == 0 && tok.kind == TokenKind::Colon && !in_type && i > 0 {
            let name = params[i - 1];
            let word = name.spelling(text);
            if name.ident() && value_name(word) {
                locals.push(Binding { word, depth: 0, pending: None });
            }
            in_type = true;
        } else if tok.opens_group() || tok.kind == TokenKind::Lt {
            depth += 1;
        } else if tok.closes_group() || (tok.kind == TokenKind::Gt && (i == 0 || params[i - 1].kind != TokenKind::Minus)) {
            depth = depth.saturating_sub(1);
        }
    }
}

// The enclosing braces provide one token of lookaround on either side.
fn local_id<'a>(
    toks: &[Tok],
    text: &'a str,
    i: usize,
    depth: usize,
    locals: &mut Vec<Binding<'a>>,
    active: &BTreeMap<(&'a str, usize), ()>,
) -> Option<usize> using alloc: Alloc<'_> {
    let word = toks[i].spelling(text);
    let prev = toks[i - 1].kind;
    let next = toks[i + 1].kind;
    // value_name rejects `ref` and `mut` themselves, so only the final name
    // in a long run of pattern modifiers walks back across that run.
    if !value_name(word)
        || (prev == TokenKind::Dot && toks[i - 2].kind != TokenKind::Dot)
        || (prev == TokenKind::Colon && toks[i - 2].kind == TokenKind::Colon)
        || next == TokenKind::OpenParen
        || (next == TokenKind::Bang && toks[i + 2].kind != TokenKind::Eq)
    {
        return None;
    }

    let mut before = i - 1;
    // Reference patterns such as `for &x in xs` bind x just like `for x in xs`.
    while matches!(toks.get(before)?.spelling(text), "ref" | "mut" | "&") {
        before = before.checked_sub(1)?;
    }
    let keyword = toks[before].spelling(text);
    if matches!(keyword, "let" | "for") && !(next == TokenKind::Colon && toks[i + 2].kind == TokenKind::Colon) {
        let block = keyword == "for" || matches!(toks[before - 1].spelling(text), "if" | "while");
        let pending = Some(if block { TokenKind::OpenBrace } else { TokenKind::Semi });
        let id = locals.len();
        locals.push(Binding { word, depth, pending });
        return Some(id);
    }
    // Both field labels and path qualifiers keep their spelling.
    if next == TokenKind::Colon {
        return None;
    }
    active.range((word, 0)..(word, locals.len())).next_back().map(|(&(_, id), _)| id)
}

#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

/// Extracts alpha-normalized function fingerprints from `text` (`file_id`) for functions with at
/// least `min_tokens` non-trivia body tokens.
/// For input larger than `u32::MAX` bytes, only complete functions in the
/// longest UTF-8 prefix fitting that byte limit are fingerprinted.
pub fn fingerprint_file<'a>(file_id: u32, text: &str, min_tokens: u32, alloc: Alloc<'a>) -> LintOutput<'a, Vec<FnFingerprint>> {
    with alloc = alloc {
        let mut out = LintOutput::keep(Vec::new(), alloc);
        fingerprint_file_into(file_id, text, min_tokens, out.columns_mut());
        out
    }
}

fn fingerprint_file_into(
    file_id: u32,
    text: &str,
    min_tokens: u32,
    out: &mut Vec<FnFingerprint>,
) using alloc: Alloc<'_> {
    let toks = lex(text);
    let mut locals = Vec::new();
    // Keep every active shadow by id. Lookup and block exit stay logarithmic
    // even in a generated function with thousands of distinct locals.
    let mut active = BTreeMap::new();
    let mut norm_ids = Vec::<u64>::new();

    let mut i = 0usize;
    while i + 3 < toks.len() {
        let Some(Header { params, open }) = header(&toks, text, i) else {
            i += 1;
            continue;
        };
        let t = toks[i];
        let name_tok = toks[i + 1];

        // Find matching `}` for the function body.
        let mut bdepth = 1usize;
        let mut k = open + 1;
        while k < toks.len() && bdepth > 0 {
            if toks[k].kind == TokenKind::OpenBrace {
                bdepth += 1;
            } else if toks[k].kind == TokenKind::CloseBrace {
                bdepth -= 1;
            }
            if bdepth > 0 {
                k += 1;
            }
        }
        if bdepth != 0 {
            break;
        }
        let close = k;
        let body_tokens = crate::low_u32(close.saturating_sub(open + 1));
        if body_tokens >= min_tokens {
            locals.clear();
            active.clear();
            seed_params(&toks[params], text, &mut locals);
            for (id, binding) in locals.iter().enumerate() {
                let _previous = active.insert((binding.word, id), ());
            }
            norm_ids.clear();
            let mut hasher = blaze_blake3::Hasher::new_derive_key("blaze-lint dup alpha 2");
            let mut depth = 0usize;
            for j in open + 1..close {
                let tok = toks[j];
                // A semicolon inside an array repeat or macro argument is not the
                // end of the surrounding let initializer.
                if matches!(tok.kind, TokenKind::OpenBrace | TokenKind::Semi) {
                    let id = locals.len().saturating_sub(1);
                    if let Some(last) = locals.last_mut() {
                        if last.depth == depth && last.pending == Some(tok.kind) {
                            last.pending = None;
                            let _previous = active.insert((last.word, id), ());
                            if tok.kind == TokenKind::OpenBrace {
                                last.depth += 1;
                            }
                        }
                    }
                }
                if tok.opens_group() {
                    depth += 1;
                } else if tok.closes_group() && depth > 0 {
                    while locals.last().is_some_and(|b| b.depth == depth) {
                        if let Some(binding) = locals.pop() {
                            let _removed = active.remove(&(binding.word, locals.len()));
                        }
                    }
                    depth -= 1;
                }
                if tok.ident() {
                    if let Some(id) = local_id(&toks, text, j, depth, &mut locals, &active) {
                        let id = crate::low_u32(id);
                        hasher.update(&[0]).update(&id.to_le_bytes());
                        norm_ids.push(mix64(0xCAFE_BABE ^ u64::from(id)));
                        continue;
                    }
                }
                // Length framing also handles embedded NULs in literal source.
                let tag = if matches!(tok.kind, TokenKind::Literal { .. }) { 1 } else if tok.ident() { 2 } else { 3 };
                let bytes = tok.spelling(text).as_bytes();
                hasher.update(&[tag]).update(&(tok.end - tok.start).to_le_bytes()).update(bytes);
                let mut code = u64::from(tag);
                for &byte in bytes {
                    code = code.wrapping_mul(0x0100_0000_01B3) ^ u64::from(byte);
                }
                norm_ids.push(mix64(code));
            }
            let full = hasher.finalize();
            let mut exact_hash = [0u8; 16];
            exact_hash.copy_from_slice(&full[..16]);

            // Compute 8 smallest 5-gram MinHash shingles.
            let mut minhash = [u64::MAX; 8];
            let mut shingle_count = 0u8;
            if norm_ids.len() >= 5 {
                for w in norm_ids.windows(5) {
                    let sh = mix64(
                        w[0].wrapping_mul(31)
                            ^ w[1].wrapping_mul(131)
                            ^ w[2].wrapping_mul(1313)
                            ^ w[3].wrapping_mul(13131)
                            ^ w[4],
                    );
                    let used = usize::from(shingle_count);
                    if (used < 8 || sh < minhash[7]) && !minhash[..used].contains(&sh) {
                        let mut idx = used.min(7);
                        minhash[idx] = sh;
                        // Insertion-sort 8 elements (branch-light).
                        while idx > 0 && minhash[idx] < minhash[idx - 1] {
                            minhash.swap(idx, idx - 1);
                            idx -= 1;
                        }
                        if shingle_count < 8 {
                            shingle_count += 1;
                        }
                    }
                }
            }

            out.push(FnFingerprint {
                file_id,
                range: Span::new(t.start, toks[close].end),
                name_span: Span::new(name_tok.start, name_tok.end),
                token_count: body_tokens,
                exact_hash,
                minhash,
                shingle_count,
            });
        }
        i = close + 1;
    }

    norm_ids.free();
    active.free();
    locals.free();
    toks.free();
}

/// Finds exact alpha-equivalent clones and near-duplicate functions (`>= 87.5%` MinHash overlap)
/// across a slice of [`FnFingerprint`]s, returning findings sorted by wasted tokens descending.
pub fn find_duplicates<'a>(fingerprints: &[FnFingerprint], alloc: Alloc<'a>) -> LintOutput<'a, Vec<DuplicateFinding>> {
    with alloc = alloc {
        // scripts/dups returns this buffer directly to its caller.
        let mut out = LintOutput::keep(Vec::new(), alloc);
        find_duplicates_into(fingerprints, |finding| out.columns_mut().push(finding));
        out.columns_mut().sort_unstable_by(|a, b| {
            b.wasted_tokens
                .cmp(&a.wasted_tokens)
                .then_with(|| a.kind.cmp(&b.kind))
                .then_with(|| a.first_file.cmp(&b.first_file))
                .then_with(|| a.first_range.cmp(&b.first_range))
                .then_with(|| a.second_file.cmp(&b.second_file))
                .then_with(|| a.second_range.cmp(&b.second_range))
                .then_with(|| a.similarity_pct.cmp(&b.similarity_pct))
        });
        out
    }
}

fn find_duplicates_into(fingerprints: &[FnFingerprint], mut emit: impl FnMut(DuplicateFinding)) using alloc: Alloc<'_> {
    if fingerprints.len() < 2 {
        return;
    }

    let site = |fp: &FnFingerprint| (fp.file_id, fp.range);
    // 1. The earliest site represents each exact group in the near-clone index.
    let mut by_hash = Vec::<usize>::with_capacity(fingerprints.len());
    for idx in 0..fingerprints.len() {
        by_hash.push(idx);
    }
    by_hash.sort_unstable_by(|&a, &b| {
        fingerprints[a]
            .exact_hash
            .cmp(&fingerprints[b].exact_hash)
            .then_with(|| site(&fingerprints[a]).cmp(&site(&fingerprints[b])))
    });

    // Store the omitted hash and index, without copying seven hashes per row.
    let mut by_sig = Vec::<(u64, usize)>::new();
    let mut i = 0;
    while i < by_hash.len() {
        let head = by_hash[i];
        let fp = &fingerprints[head];
        if fp.shingle_count == 8 && fp.minhash.windows(2).all(|w| w.first() < w.last()) {
            for hash in fp.minhash {
                by_sig.push((hash, head));
            }
        }
        let mut j = i + 1;
        while j < by_hash.len() && fingerprints[by_hash[j]].exact_hash == fp.exact_hash {
            let dup = &fingerprints[by_hash[j]];
            emit(DuplicateFinding {
                kind: CloneKind::ExactClone,
                first_file: fp.file_id,
                first_range: fp.range,
                second_file: dup.file_id,
                second_range: dup.range,
                wasted_tokens: dup.token_count,
                similarity_pct: 100,
            });
            j += 1;
        }
        i = j;
    }
    by_hash.free();

    // 2. Stop each bucket scan as soon as the size ratio exceeds 5:4.
    let subset = |omit: u64, idx: usize| {
        fingerprints.get(idx).into_iter().flat_map(|fp| fp.minhash).filter(move |&hash| hash != omit)
    };
    by_sig.sort_unstable_by(|&(ha, a), &(hb, b)| {
        subset(ha, a).cmp(subset(hb, b))
            .then_with(|| fingerprints[a].token_count.cmp(&fingerprints[b].token_count))
            .then_with(|| site(&fingerprints[a]).cmp(&site(&fingerprints[b])))
    });

    for (s, &(omit_a, a_idx)) in by_sig.iter().enumerate() {
        let Some(a) = fingerprints.get(a_idx) else { break };
        let Some(rest) = by_sig.get(s + 1..) else { break };
        for &(omit_b, b_idx) in rest {
            let Some(b) = fingerprints.get(b_idx) else { break };
            if u64::from(b.token_count) * 4 > u64::from(a.token_count) * 5
                || !subset(omit_a, a_idx).eq(subset(omit_b, b_idx))
            {
                break;
            }
            // Equal sketches meet in all eight buckets. Emit only at the first omission.
            if omit_a != omit_b || a.minhash.first() == Some(&omit_a) {
                let (first, second) = if site(a) <= site(b) { (a, b) } else { (b, a) };
                emit(DuplicateFinding {
                    kind: CloneKind::NearClone,
                    first_file: first.file_id,
                    first_range: first.range,
                    second_file: second.file_id,
                    second_range: second.range,
                    wasted_tokens: a.token_count,
                    similarity_pct: if omit_a == omit_b { 100 } else { 87 },
                });
            }
        }
    }
    by_sig.free();
}

// At expression start, && borrows twice and || opens a closure.
fn ends_operand(tok: Tok, text: &str) -> bool {
    if tok.kind == TokenKind::Ident {
        return !matches!(
            tok.spelling(text),
            "move" | "async" | "return" | "break" | "yield" | "if" | "while" | "in" | "match"
        );
    }
    tok.closes_group() || matches!(tok.kind, TokenKind::RawIdent | TokenKind::Literal { .. } | TokenKind::Question)
}

struct HealthBlock {
    function: Option<Span>,
    open: usize,
    nesting: u32,
    branches_before: u32,
}

/// Scans `text` in a single pass for maintainability smells: deep brace nesting, high-complexity
/// god functions, and redundant boolean `if cond { true } else { false }` branches.
/// For input larger than `u32::MAX` bytes, findings cover only the longest
/// UTF-8 prefix fitting that byte limit.
/// Free the returned vector with the same allocator.
pub fn analyze_health(text: &str, limits: HealthLimits) -> Vec<HealthFinding> using alloc: Alloc<'_> {
    let mut out = Vec::new();

    let toks = lex(text);

    // One branch prefix counter and a stack of subtree maxima let nested
    // functions contribute to their parents without rescanning their bodies.
    let mut blocks = Vec::<HealthBlock>::new();
    let mut branches = 0u32;
    let mut pending = None;
    let mut conditions = Vec::new();
    let mut in_if = false;
    for (i, &tok) in toks.iter().enumerate() {
        if let Some(Header { open, .. }) = header(&toks, text, i) {
            if let Some(name) = toks.get(i + 1) {
                pending = Some((open, Span::new(tok.start, name.end)));
            }
        }
        let follows_if = in_if;
        if tok.opens_group() {
            conditions.push(in_if);
            in_if = false;
        } else if tok.closes_group() {
            in_if = conditions.pop().unwrap_or(false);
        } else if matches!(tok.kind, TokenKind::Comma | TokenKind::Semi) {
            in_if = false;
        } else if tok.kind == TokenKind::Ident && tok.spelling(text) == "if" {
            in_if = true;
        }
        if tok.kind == TokenKind::OpenBrace {
            let function = if pending.is_some_and(|(open, _)| open == i) {
                pending.take().map(|(_, span)| span)
            } else {
                None
            };
            blocks.push(HealthBlock { function, open: i, nesting: 0, branches_before: branches });
        } else if tok.kind == TokenKind::CloseBrace {
            let Some(block) = blocks.pop() else { continue };
            let nesting = block.nesting;
            if let Some(parent) = blocks.last_mut() {
                parent.nesting = parent.nesting.max(nesting + 1);
            }
            if let Some(fn_span) = block.function {
                let branches = branches - block.branches_before;
                let body_tokens = crate::low_u32(i.saturating_sub(block.open + 1));
                if nesting >= limits.max_nesting {
                    out.push(HealthFinding {
                        kind: HealthKind::DeepNesting,
                        range: fn_span,
                        metric: nesting,
                        limit: limits.max_nesting,
                    });
                }
                if branches >= limits.max_branches || body_tokens >= limits.max_fn_tokens {
                    let metric = if branches >= limits.max_branches { branches } else { body_tokens };
                    let limit = if branches >= limits.max_branches { limits.max_branches } else { limits.max_fn_tokens };
                    out.push(HealthFinding {
                        kind: HealthKind::HighComplexity,
                        range: fn_span,
                        metric,
                        limit,
                    });
                }
            }
        }
        if tok.kind == TokenKind::Ident && matches!(tok.spelling(text), "if" | "match" | "for" | "while" | "loop")
            || matches!(tok.kind, TokenKind::And | TokenKind::Or)
                && i.checked_sub(1).and_then(|p| toks.get(p)).is_some_and(|prev| ends_operand(*prev, text))
                && toks.get(i + 1).is_some_and(|next| next.kind == tok.kind && tok.end == next.start)
        {
            branches += 1;
        }
        if follows_if && tok.kind == TokenKind::OpenBrace {
            if let Some([a, close, otherwise, open, b, end]) = toks.get(i + 1..i + 7) {
                if close.kind == TokenKind::CloseBrace && otherwise.spelling(text) == "else"
                    && open.kind == TokenKind::OpenBrace && end.kind == TokenKind::CloseBrace
                    && matches!((a.spelling(text), b.spelling(text)), ("true", "false") | ("false", "true"))
                {
                    out.push(HealthFinding {
                        kind: HealthKind::RedundantBoolIf,
                        range: Span::new(tok.start, end.end),
                        metric: 1,
                        limit: 0,
                    });
                }
            }
        }
    }
    conditions.free();
    blocks.free();

    toks.free();
    out.sort_unstable_by(|a, b| a.range.start.cmp(&b.range.start).then_with(|| a.kind.cmp(&b.kind)));
    out
}

#[cfg(test)]
#[test]
fn span_limit_keeps_complete_functions_and_health_findings() {
    let first = "fn f() { if x { true } else { false } }";
    let src = "fn f() { if x { true } else { false } }β fn g() {}";
    let Ok(end) = u32::try_from(first.len()) else { panic!("function length exceeds u32") };
    assert_eq!(source_prefix(src, end), first);
    assert_eq!(source_prefix(src, end + 2), &src[..first.len() + 2]);
    assert_eq!(source_prefix(src, u32::MAX), src);
    let prefix = source_prefix(src, end + 1);
    assert_eq!(prefix, first);
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let fps = fingerprint_file(0, prefix, 1, alloc);
        assert_eq!(fps.len(), 1);
        assert_eq!(fps[0].range.of(src), first);
        let health = analyze_health(prefix, HealthLimits::DEFAULT);
        assert_eq!(health.len(), 1);
        assert_eq!(health[0].kind, HealthKind::RedundantBoolIf);
        assert_eq!(health[0].range.of(src), "{ true } else { false }");
        health.free();
    }
}

#[test]
fn braced_using_is_not_the_function_body() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let src = "pub comptime fn f(x: T) -> type using { io: Io } { x.match { A => U, B => V } }";
        let fps = fingerprint_file(0, src, 1, alloc);
        assert_eq!(fps.first().map(|fp| fp.range.of(src)), src.strip_prefix("pub comptime "));
        let health = analyze_health(src, HealthLimits { max_branches: 1, ..HealthLimits::DEFAULT });
        assert_eq!(health.len(), 1);
        assert_eq!(health.first().map(|f| f.metric), Some(1));
        health.free();
    }
}

#[test]
fn signature_comparisons_leave_the_function_body_visible() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for src in [
            "fn f(len: usize) requires len > 0 { if ready() { work(); } }",
            "fn f(i: usize, len: usize) requires i < len { if ready() { work(); } }",
            "fn f() -> (r: usize) ensures r >= 1 { if ready() { 1 } else { 2 } }",
            "fn f() -> using { if ready() { a() } else { b() } }",
            "fn f() -> types::using { if ready() { a() } else { b() } }",
            "fn f() / {block} { if ready() { work(); } }",
        ] {
            let fps = fingerprint_file(0, src, 1, alloc);
            assert_eq!(fps.first().map(|fp| fp.range.of(src)), Some(src));
            let health = analyze_health(src, HealthLimits { max_branches: 1, ..HealthLimits::DEFAULT });
            assert_eq!(health.first().map(|f| f.metric), Some(1));
            health.free();
        }
    }
}

#[test]
fn deep_functions_and_truncated_headers_have_bounded_walks() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut src = blaze_own::cap::String::new();
        for _ in 0..2048 {
            src.push_str("fn f() {");
        }
        src.push_str("if x { true } else { false }");
        for _ in 0..2048 {
            src.push_str("}");
        }
        let health = analyze_health(src.as_str(), HealthLimits {
            max_nesting: 1, max_fn_tokens: u32::MAX, ..HealthLimits::DEFAULT
        });
        assert_eq!(health.iter().filter(|h| h.kind == HealthKind::DeepNesting).count(), 2048);
        assert_eq!(health.iter().filter(|h| h.kind == HealthKind::RedundantBoolIf).count(), 1);
        health.free();
        src.truncate(0);
        src.push_str("fn f() { let ");
        for _ in 0..2048 {
            src.push_str("ref mut ");
        }
        src.push_str("x = value; use_it(x); }");
        assert_eq!(fingerprint_file(0, src.as_str(), 1, alloc).len(), 1);
        src.truncate(0);
        for _ in 0..2048 {
            src.push_str("fn f<");
        }
        assert!(fingerprint_file(0, src.as_str(), 1, alloc).is_empty());
        let health = analyze_health(src.as_str(), HealthLimits::DEFAULT);
        assert!(health.is_empty());
        health.free();
        src.free();
    }
}

#[test]
fn shared_minima_alone_do_not_make_near_clones() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut fps = Vec::new();
        for id in 0u32..2048 {
            let h = u64::from(id) * 6 + 3;
            fps.push(FnFingerprint {
                file_id: id, range: Span::new(0, 80), name_span: Span::new(3, 4),
                token_count: 40, exact_hash: u128::from(id).to_le_bytes(),
                minhash: [1, 2, h, h + 1, h + 2, h + 3, h + 4, h + 5], shingle_count: 8,
            });
        }
        assert!(find_duplicates(&fps, alloc).is_empty());
        fps.free();
    }
}
