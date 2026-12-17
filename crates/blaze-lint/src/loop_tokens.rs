//! Shared operations on engine tokens and the complexity pass's proof-annotated tokens.

use bstd::int::Int as _;

use crate::Span;
use crate::engine::{K, NO_MATCH_POS, Tok};
use crate::rules::{View, macro_input_end, scope_track};

/// Constructor targets shared by allocation and pattern compilation. A pipe
/// supplies the argument even when the target has no argument list.
pub(crate) fn constructor_target(view: &View<'_, '_>, owner: usize, alternate: u16) -> Option<usize> {
    if !view.colons(owner + 1) {
        return None;
    }
    let mut method = owner + 3;
    if view.punct(method, b'<') {
        let gt = scope_track::matching_angle_close(view, method)?;
        if !view.colons(gt + 1) {
            return None;
        }
        method = gt + 3;
    }
    let word = view.tok(method)?.word();
    if word != crate::sequences::W_NEW && word != alternate {
        return None;
    }
    (view.punct(method + 1, b'(')
        || (terminal_target(view, method) && scope_track::piped_path(view, owner))).then_some(method)
}

/// A path prefix or a macro name isn't a bare function target.
pub(crate) fn terminal_target(view: &View<'_, '_>, at: usize) -> bool {
    !view.colons(at + 1) && macro_input_end(view, at + 1).is_none()
}

pub(crate) trait Token: Copy {
    fn span(self) -> Span;
    fn kind(self) -> K;
}

impl Token for Tok {
    fn span(self) -> Span {
        Span::new(self.start, self.end)
    }

    fn kind(self) -> K {
        self.k
    }
}

#[inline]
pub(crate) fn text_slice(text: &str, span: Span) -> &str {
    let start = usize::try_from(span.start).unwrap_or(usize::MAX);
    let end = usize::try_from(span.end).unwrap_or(usize::MAX);
    text.get(start..end).unwrap_or("")
}

#[inline]
pub(crate) fn tok_str(text: &str, tok: impl Token) -> &str {
    text_slice(text, tok.span())
}

#[inline]
pub(crate) fn is_ident(text: &str, tok: impl Token, name: &str) -> bool {
    tok.kind() == K::Ident && tok_str(text, tok) == name
}

#[inline]
pub(crate) fn is_punct(tok: impl Token, ch: u8) -> bool {
    tok.kind() == K::P(ch)
}

#[inline]
pub(crate) fn is_pipe(toks: &[impl Token], at: usize) -> bool {
    let Some(&bar) = toks.get(at) else { return false };
    is_punct(bar, b'|') && toks.get(at + 1).is_some_and(|&gt| is_punct(gt, b'>') && bar.span().end == gt.span().start)
}

#[inline]
pub(crate) fn is_double_colon(toks: &[impl Token], at: usize) -> bool {
    let (Some(&a), Some(&b)) = (toks.get(at), toks.get(at + 1)) else { return false };
    is_punct(a, b':') && is_punct(b, b':') && a.span().end == b.span().start
}

#[inline]
pub(crate) fn match_delim(match_pos: &[u32], idx: usize) -> Option<usize> {
    let m = *match_pos.get(idx)?;
    (m != NO_MATCH_POS).then_some(m.widen_to::<usize>())
}

pub(crate) fn is_linear_seq_type_name(name: &str) -> bool {
    matches!(
        name,
        "Vec"
            | "StdVec"
            | "CompactVec"
            | "SmallVec"
            | "FixedVec"
            | "VecDeque"
            | "ADeque"
    )
}

pub(crate) fn is_map_or_set_type_name(name: &str) -> bool {
    matches!(
        name,
        "HashMap"
            | "BTreeMap"
            | "IndexMap"
            | "ByHash"
            | "SharedMap"
            | "FxHashMap"
            | "AHashMap"
            | "DashMap"
            | "SlotMap"
            | "Slab"
            | "Map"
            | "OrderMap"
            | "FlatMap"
            | "GenMap"
            | "HashSet"
            | "BTreeSet"
            | "IndexSet"
            | "ByHashSet"
            | "FxHashSet"
            | "AHashSet"
            | "Set"
            | "OrderSet"
            | "FlatSet"
            | "BitSet"
            | "DenseSet"
            | "SmallSet"
            | "LintSet"
            | "RuleSet"
    )
}

/// Parses an unsigned integer literal (decimal/hex/octal/binary, with optional `_` and Rust
/// integer type suffix) into `u64`.
pub(crate) fn parse_uint_lit(raw: &str) -> Option<u64> {
    if !raw.as_bytes().first()?.is_ascii_digit() {
        return None;
    }
    let stripped = raw
        .strip_suffix("usize")
        .or_else(|| raw.strip_suffix("isize"))
        .or_else(|| raw.strip_suffix("u128"))
        .or_else(|| raw.strip_suffix("i128"))
        .or_else(|| raw.strip_suffix("u64"))
        .or_else(|| raw.strip_suffix("i64"))
        .or_else(|| raw.strip_suffix("u32"))
        .or_else(|| raw.strip_suffix("i32"))
        .or_else(|| raw.strip_suffix("u16"))
        .or_else(|| raw.strip_suffix("i16"))
        .or_else(|| raw.strip_suffix("u8"))
        .or_else(|| raw.strip_suffix("i8"))
        .unwrap_or(raw);
    let (radix, digits) = if let Some(h) = stripped.strip_prefix("0x").or_else(|| stripped.strip_prefix("0X")) {
        (16u64, h)
    } else if let Some(b) = stripped.strip_prefix("0b").or_else(|| stripped.strip_prefix("0B")) {
        (2u64, b)
    } else if let Some(o) = stripped.strip_prefix("0o").or_else(|| stripped.strip_prefix("0O")) {
        (8u64, o)
    } else {
        (10u64, stripped)
    };
    let mut val = 0u64;
    let mut saw_digit = false;
    for b in digits.bytes() {
        if b == b'_' {
            continue;
        }
        let d = match b {
            b'0'..=b'9' => u64::from(b - b'0'),
            b'a'..=b'f' if radix == 16 => u64::from(b - b'a' + 10),
            b'A'..=b'F' if radix == 16 => u64::from(b - b'A' + 10),
            _ => return None,
        };
        if d >= radix {
            return None;
        }
        val = val.checked_mul(radix)?.checked_add(d)?;
        saw_digit = true;
    }
    saw_digit.then_some(val)
}

/// A repeat count must be one integer literal. Skip groups so a nested array or block
/// contributes one element regardless of its own commas or semicolons.
pub(crate) fn small_array(
    text: &str, toks: &[impl Token], match_pos: &[u32], open: usize, close: usize, bound: u64,
) -> bool {
    array_len(text, toks, match_pos, open, close).is_some_and(|n| n <= bound)
}

pub(crate) fn array_len(
    text: &str, toks: &[impl Token], match_pos: &[u32], open: usize, close: usize,
) -> Option<u64> {
    let mut count = 0u64;
    let mut i = open + 1;
    while i < close {
        match toks.get(i)?.kind() {
            K::P(b'(' | b'[' | b'{') => {
                i = match_delim(match_pos, i)?;
            }
            K::P(b';') => {
                if i + 2 != close || toks.get(i + 1)?.kind() != K::Int { return None; }
                return parse_uint_lit(tok_str(text, *toks.get(i + 1)?));
            }
            K::P(b',') => count += 1,
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        i += 1;
    }
    if close > open + 1 && !is_punct(*toks.get(close - 1)?, b',') {
        count += 1;
    }
    Some(count)
}

/// Distinguish a small array literal from indexing into an arbitrary collection.
pub(crate) fn receiver_is_small_array(
    text: &str, toks: &[impl Token], match_pos: &[u32], dot_idx: usize, bound: u64,
) -> bool {
    let Some(close) = dot_idx.checked_sub(1) else { return false };
    if !toks.get(close).is_some_and(|&tok| is_punct(tok, b']')) {
        return false;
    }
    let Some(open) = match_delim(match_pos, close) else { return false };
    if let Some(&prev) = open.checked_sub(1).and_then(|i| toks.get(i)) {
        match prev.kind() {
            K::Raw | K::Int | K::Float | K::Lit | K::P(b')' | b']' | b'}') => return false,
            K::Ident if !matches!(
                tok_str(text, prev),
                "return" | "break" | "in" | "if" | "else" | "while" | "match" | "let"
                    | "mut" | "ref" | "uniq" | "const" | "static"
            ) => return false,
            K::Ident | K::Life | K::P(_) | K::Hole | K::Other => {}
        }
    }
    small_array(text, toks, match_pos, open, close, bound)
}

/// Walk back through zero-argument adapters to an iterator constructor. Only the
/// position checks also recognize a direct call on an arbitrary iterator.
pub(crate) fn preceding_iter_chain_dot(
    text: &str, toks: &[impl Token], match_pos: &[u32], dot: usize, direct: bool,
) -> Option<usize> {
    let mut cursor = dot;
    // Every adapter strictly decreases the cursor past its method name and dot.
    while let Some(close) = cursor.checked_sub(1) {
        if !is_punct(*toks.get(close)?, b')') {
            break;
        }
        let open = match_delim(match_pos, close)?;
        let Some(prev_dot) = open.checked_sub(2) else { break };
        let name = *toks.get(prev_dot + 1)?;
        if !is_punct(*toks.get(prev_dot)?, b'.') || name.kind() != K::Ident {
            break;
        }
        match tok_str(text, name) {
            "iter" | "iter_mut" | "into_iter" => return (open + 1 == close).then_some(prev_dot),
            "rev" | "copied" | "cloned" | "enumerate" => {
                if open + 1 != close {
                    return None;
                }
                cursor = prev_dot;
            }
            _ => break,
        }
    }
    direct.then_some(dot)
}
