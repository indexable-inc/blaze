//! Keywords recognized from an identifier's bytes, with no string `match` (a compare chain per
//! length) and no loop over the bytes.
//!
//! Both strict keywords (at most 8 bytes, looked up for every identifier by the lexer) and
//! contextual keywords (at most 15 bytes, looked up when building parser input) use compile-time
//! multiplicative perfect hashes over fixed little-endian word windows: 1 word (`u64`) for strict
//! keywords and 2 words (`(u64, u64)`) for contextual keywords. A probe is one table lookup and a
//! single branchless compare of the window, length, and edition.

use crate::SyntaxKind::{
    ABSTRACT_KW, ASM_KW, ASYNC_KW, AS_KW, ATT_SYNTAX_KW, AUTO_KW, AWAIT_KW, BECOME_KW, BIKESHED_KW,
    BOX_KW, BREAK_KW, BUILTIN_KW, BY_KW, CFG_ATTR_KW, CFG_KW, CLOBBER_ABI_KW, COMPTIME_KW, CONST_KW,
    CONTINUE_KW, CRATE_KW, DECREASES_KW, DEFAULT_KW, DEFER_KW, DEREF_KW, DO_KW, DYN_KW, ELSE_KW,
    ENSURES_KW, ENUM_KW, EOF, ERRDEFER_KW, EXTERN_KW, FALSE_KW, FINAL_KW, FN_KW, FORMAT_ARGS_KW,
    FOR_KW, GEN_KW, GHOST_KW, GLOBAL_ASM_KW, IF_KW, IMPL_KW, INCLUDE_BYTES_KW, INLATEOUT_KW,
    INLINE_KW, INOUT_KW, INVARIANT_KW, IN_KW, IS_KW, LABEL_KW, LATEOUT_KW, LET_KW, LOOP_KW,
    MACHINE_KW, MACRO_KW, MACRO_RULES_KW, MATCH_KW, MAY_UNWIND_KW, MOD_KW, MOVE_KW, MUT_KW,
    NAKED_ASM_KW, NOMEM_KW, NORETURN_KW, NOSTACK_KW, NULL_KW, OFFSET_OF_KW, ON_KW, OPTIONS_KW,
    OUT_KW, OVERRIDE_KW, PATTERN_TYPE_KW, PIN_KW, PRESERVES_FLAGS_KW, PRIV_KW, PROOF_KW, PUB_KW,
    PURE_KW, RAW_KW, READONLY_KW, RECOMMENDS_KW, REF_KW, REGION_KW, REQUIRES_KW, RETURN_KW, SAFE_KW,
    SELF_KW, SELF_TYPE_KW, SPEC_KW, STATE_KW, STATIC_KW, STRUCT_KW, SUPER_KW, SYM_KW, TRAIT_KW,
    TRUE_KW, TRY_KW, TYPEOF_KW, TYPE_KW, UNION_KW, UNIQ_KW, UNSAFE_KW, UNSIZED_KW, UNWRAP_BINDER_KW,
    USE_KW, USING_KW, VIRTUAL_KW, WHERE_KW, WHILE_KW, WITH_KW, WRAP_BINDER_KW, YEET_KW, YIELD_KW,
};
use crate::{Edition, SyntaxKind};

/// The strict and reserved keywords, with the edition each is a keyword from.
const STRICT: &[(&str, SyntaxKind, Edition)] = &[
    ("Self", SELF_TYPE_KW, Edition::Edition2015),
    ("abstract", ABSTRACT_KW, Edition::Edition2015),
    ("as", AS_KW, Edition::Edition2015),
    ("become", BECOME_KW, Edition::Edition2015),
    ("box", BOX_KW, Edition::Edition2015),
    ("break", BREAK_KW, Edition::Edition2015),
    ("const", CONST_KW, Edition::Edition2015),
    ("continue", CONTINUE_KW, Edition::Edition2015),
    ("crate", CRATE_KW, Edition::Edition2015),
    ("do", DO_KW, Edition::Edition2015),
    ("else", ELSE_KW, Edition::Edition2015),
    ("enum", ENUM_KW, Edition::Edition2015),
    ("extern", EXTERN_KW, Edition::Edition2015),
    ("false", FALSE_KW, Edition::Edition2015),
    ("final", FINAL_KW, Edition::Edition2015),
    ("fn", FN_KW, Edition::Edition2015),
    ("for", FOR_KW, Edition::Edition2015),
    ("if", IF_KW, Edition::Edition2015),
    ("impl", IMPL_KW, Edition::Edition2015),
    ("in", IN_KW, Edition::Edition2015),
    ("let", LET_KW, Edition::Edition2015),
    ("loop", LOOP_KW, Edition::Edition2015),
    ("macro", MACRO_KW, Edition::Edition2015),
    ("match", MATCH_KW, Edition::Edition2015),
    ("mod", MOD_KW, Edition::Edition2015),
    ("move", MOVE_KW, Edition::Edition2015),
    ("mut", MUT_KW, Edition::Edition2015),
    ("override", OVERRIDE_KW, Edition::Edition2015),
    ("priv", PRIV_KW, Edition::Edition2015),
    ("pub", PUB_KW, Edition::Edition2015),
    ("ref", REF_KW, Edition::Edition2015),
    ("return", RETURN_KW, Edition::Edition2015),
    ("self", SELF_KW, Edition::Edition2015),
    ("static", STATIC_KW, Edition::Edition2015),
    ("struct", STRUCT_KW, Edition::Edition2015),
    ("super", SUPER_KW, Edition::Edition2015),
    ("trait", TRAIT_KW, Edition::Edition2015),
    ("true", TRUE_KW, Edition::Edition2015),
    ("type", TYPE_KW, Edition::Edition2015),
    ("typeof", TYPEOF_KW, Edition::Edition2015),
    ("unsafe", UNSAFE_KW, Edition::Edition2015),
    ("unsized", UNSIZED_KW, Edition::Edition2015),
    ("use", USE_KW, Edition::Edition2015),
    ("virtual", VIRTUAL_KW, Edition::Edition2015),
    ("where", WHERE_KW, Edition::Edition2015),
    ("while", WHILE_KW, Edition::Edition2015),
    ("yield", YIELD_KW, Edition::Edition2015),
    ("async", ASYNC_KW, Edition::Edition2018),
    ("await", AWAIT_KW, Edition::Edition2018),
    ("dyn", DYN_KW, Edition::Edition2018),
    ("gen", GEN_KW, Edition::Edition2024),
    ("try", TRY_KW, Edition::Edition2018),
];

/// The contextual keywords, with the edition each stops being one at, if it does.
const CONTEXTUAL: &[(&str, SyntaxKind, Option<Edition>)] = &[
    ("asm", ASM_KW, None),
    ("att_syntax", ATT_SYNTAX_KW, None),
    ("auto", AUTO_KW, None),
    ("bikeshed", BIKESHED_KW, None),
    ("builtin", BUILTIN_KW, None),
    ("cfg", CFG_KW, None),
    ("cfg_attr", CFG_ATTR_KW, None),
    ("clobber_abi", CLOBBER_ABI_KW, None),
    ("default", DEFAULT_KW, None),
    ("deref", DEREF_KW, None),
    ("dyn", DYN_KW, Some(Edition::Edition2018)),
    ("format_args", FORMAT_ARGS_KW, None),
    ("global_asm", GLOBAL_ASM_KW, None),
    ("include_bytes", INCLUDE_BYTES_KW, None),
    ("inlateout", INLATEOUT_KW, None),
    ("inout", INOUT_KW, None),
    ("is", IS_KW, None),
    ("label", LABEL_KW, None),
    ("lateout", LATEOUT_KW, None),
    ("macro_rules", MACRO_RULES_KW, None),
    ("may_unwind", MAY_UNWIND_KW, None),
    ("naked_asm", NAKED_ASM_KW, None),
    ("nomem", NOMEM_KW, None),
    ("noreturn", NORETURN_KW, None),
    ("nostack", NOSTACK_KW, None),
    ("null", NULL_KW, None),
    ("offset_of", OFFSET_OF_KW, None),
    ("options", OPTIONS_KW, None),
    ("out", OUT_KW, None),
    ("pattern_type", PATTERN_TYPE_KW, None),
    ("pin", PIN_KW, None),
    ("preserves_flags", PRESERVES_FLAGS_KW, None),
    ("pure", PURE_KW, None),
    ("raw", RAW_KW, None),
    ("readonly", READONLY_KW, None),
    ("safe", SAFE_KW, None),
    ("sym", SYM_KW, None),
    ("union", UNION_KW, None),
    ("unwrap_binder", UNWRAP_BINDER_KW, None),
    ("wrap_binder", WRAP_BINDER_KW, None),
    ("yeet", YEET_KW, None),
    // blaze_verify's specification clauses and qualifiers (docs/plan/design/contracts.md).
    ("decreases", DECREASES_KW, None),
    ("ensures", ENSURES_KW, None),
    ("invariant", INVARIANT_KW, None),
    ("recommends", RECOMMENDS_KW, None),
    ("requires", REQUIRES_KW, None),
    ("spec", SPEC_KW, None),
    ("proof", PROOF_KW, None),
    ("ghost", GHOST_KW, None),
    // `#![blaze::uniq]`'s unique reference (docs/plan/design/edition.md, change 10): a
    // keyword only where the grammar's gated rules say (`grammar/uniq.rs`).
    ("uniq", UNIQ_KW, None),
    // Comptime field unrolling (`inline for pat in expr { ... }`): contextual keyword only
    // immediately before `for`.
    ("inline", INLINE_KW, None),
    // Lexical cleanup block (`defer { ... }`): contextual keyword only immediately before `{`.
    ("defer", DEFER_KW, None),
    // `using` capability clause, `with` scoped capability block, and `region` lexical scope.
    ("using", USING_KW, None),
    ("with", WITH_KW, None),
    ("region", REGION_KW, None),
    // Blaze 2040 Wave 1 contextual keywords: `comptime` fn/param qualifier, verified `machine` item.
    ("comptime", COMPTIME_KW, None),
    ("machine", MACHINE_KW, None),
    ("state", STATE_KW, None),
    ("on", ON_KW, None),
    // Trait delegation (`impl Trait for T by self.inner`) and error-only cleanup (`errdefer`).
    ("by", BY_KW, None),
    ("errdefer", ERRDEFER_KW, None),
];

const fn names<const N: usize, T: Copy, U: Copy>(
    table: &[(&'static str, T, U)],
) -> [&'static str; N] {
    assert!(table.len() == N);
    let mut names = [""; N];
    let mut i = 0;
    while i < N {
        names[i] = table[i].0;
        i += 1;
    }
    names
}

/// The shortest and the longest of `names`.
const fn lengths(names: &[&str]) -> (usize, usize) {
    let (mut shortest, mut longest) = (usize::MAX, 0);
    let mut i = 0;
    while i < names.len() {
        let len = names[i].len();
        if len < shortest {
            shortest = len;
        }
        if len > longest {
            longest = len;
        }
        i += 1;
    }
    (shortest, longest)
}

const STRICT_NAMES: [&str; STRICT.len()] = names(STRICT);
const CONTEXTUAL_NAMES: [&str; CONTEXTUAL.len()] = names(CONTEXTUAL);
const STRICT_LENGTHS: (usize, usize) = lengths(&STRICT_NAMES);
const CONTEXTUAL_LENGTHS: (usize, usize) = lengths(&CONTEXTUAL_NAMES);

/// Masks for a 2-word (16-byte) little-endian window of `len` bytes (`0..=16`).
const WINDOW2_MASKS: [(u64, u64); 17] = {
    let mut masks = [(0u64, 0u64); 17];
    let mut len = 1usize;
    while len <= 8 {
        masks[len] = (u64::MAX >> (64 - 8 * len), 0);
        len += 1;
    }
    while len <= 16 {
        masks[len] = (u64::MAX, u64::MAX >> (128 - 8 * len));
        len += 1;
    }
    masks
};

/// An identifier of 1 to 8 bytes as one little-endian word, zero above `bytes.len()`.
#[inline(always)]
const fn window_1_to_8(bytes: &[u8]) -> u64 {
    if bytes.len() == 1 { u64::from_le_bytes([bytes[0], 0, 0, 0, 0, 0, 0, 0]) } else { window(bytes) }
}

/// An identifier of 2 to 15 bytes as two little-endian words `(lo, hi)`, zero above its length.
#[inline(always)]
const fn window2(bytes: &[u8]) -> (u64, u64) {
    if bytes.len() <= 8 {
        (window(bytes), 0)
    } else {
        let lo = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        let hi = window_1_to_8(bytes.split_at(8).1);
        (lo, hi)
    }
}

/// [`window2`] of `text[start..start + len]` (`len` 2 to 15) with one 16-byte load when `text`
/// has 16 bytes at `start`.
#[inline(always)]
fn window2_in(text: &[u8], start: usize, len: usize) -> Option<(u64, u64)> {
    let tail = text.get(start..)?;
    match crate::byte_prefix::<16>(tail) {
        Some(sixteen) => {
            let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = *sixteen;
            let lo = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
            let hi = u64::from_le_bytes([i, j, k, l, m, n, o, p]);
            let (mask_lo, mask_hi) = WINDOW2_MASKS[len];
            Some((lo & mask_lo, hi & mask_hi))
        }
        None => Some(window2(tail.get(..len)?)),
    }
}

#[inline(always)]
const fn contextual_slot(lo: u64, hi: u64, len: usize, multiplier: u64) -> usize {
    strict_slot(lo ^ hi.rotate_left(17), len, multiplier)
}

#[derive(Clone, Copy)]
struct ContextualEntry {
    lo: u64,
    hi: u64,
    len: u8,
    kind: SyntaxKind,
    /// Last edition in which this keyword is contextual (`Edition::LATEST` when never removed).
    last: Edition,
}

const fn contextual_last_edition(until: Option<Edition>) -> Edition {
    match until {
        None => Edition::LATEST,
        Some(Edition::Edition2018) => Edition::Edition2015,
        Some(Edition::Edition2021) => Edition::Edition2018,
        Some(Edition::Edition2024) => Edition::Edition2021,
        Some(Edition::Edition2015) => panic!("contextual keyword cannot end before Edition2015"),
    }
}

/// The first odd multiplier, in the same fixed LCG sequence as [`STRICT_MULTIPLIER`], that sends
/// every contextual keyword to a slot of its own among 256.
#[expect(
    blaze::retry,
    reason = "not a retry: `tries` bounds a compile-time search over multipliers, and the bound's assert fails the build"
)]
const CONTEXTUAL_MULTIPLIER: u64 = {
    assert!(
        CONTEXTUAL_LENGTHS.0 >= 2 && CONTEXTUAL_LENGTHS.1 <= 16,
        "a 2-word window holds 2 to 16 bytes"
    );
    assert!(CONTEXTUAL.len() < 256, "an entry's index, the empty slots' included, is a u8");
    let mut multiplier: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut tries = 0;
    loop {
        assert!(tries < 100_000, "no perfect multiplier for the contextual keywords");
        let mut taken = [false; 256];
        let mut i = 0;
        while i < CONTEXTUAL.len() {
            let bytes = CONTEXTUAL[i].0.as_bytes();
            let (lo, hi) = window2(bytes);
            let slot = contextual_slot(lo, hi, bytes.len(), multiplier);
            if taken[slot] {
                break;
            }
            taken[slot] = true;
            i += 1;
        }
        if i == CONTEXTUAL.len() {
            break multiplier;
        }
        multiplier = multiplier
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407)
            | 1;
        tries += 1;
    }
};

/// Each slot's entry in [`CONTEXTUAL_ENTRIES`]; an empty slot names the sentinel entry (`len == 0`).
static CONTEXTUAL_SLOTS: [u8; 256] = {
    let mut slots = [CONTEXTUAL.len().to_le_bytes()[0]; 256];
    let mut i = 0;
    while i < CONTEXTUAL.len() {
        let bytes = CONTEXTUAL[i].0.as_bytes();
        let (lo, hi) = window2(bytes);
        slots[contextual_slot(lo, hi, bytes.len(), CONTEXTUAL_MULTIPLIER)] = i.to_le_bytes()[0];
        i += 1;
    }
    slots
};

static CONTEXTUAL_ENTRIES: [ContextualEntry; CONTEXTUAL.len() + 1] = {
    let empty = ContextualEntry { lo: 0, hi: 0, len: 0, kind: EOF, last: Edition::Edition2015 };
    let mut entries = [empty; CONTEXTUAL.len() + 1];
    let mut i = 0;
    while i < CONTEXTUAL.len() {
        let (name, kind, until) = CONTEXTUAL[i];
        let (lo, hi) = window2(name.as_bytes());
        entries[i] = ContextualEntry {
            lo,
            hi,
            len: name.len().to_le_bytes()[0],
            kind,
            last: contextual_last_edition(until),
        };
        i += 1;
    }
    entries
};

/// An identifier of 2 to 8 bytes as one word, its bytes little-endian and zero above them, read
/// without going past its end: the 2-byte pairs at 0, `min(2, len - 2)`, `len - 4` (or 0) and
/// `len - 2` cover every byte, and each is or-ed in at its own offset.
#[inline(always)]
const fn window(bytes: &[u8]) -> u64 {
    let len = bytes.len();
    let second = if len - 2 < 2 { len - 2 } else { 2 };
    let third = len.saturating_sub(4);
    pair(bytes, 0) | pair(bytes, second) | pair(bytes, third) | pair(bytes, len - 2)
}

#[inline(always)]
const fn pair(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes([bytes[at], bytes[at + 1], 0, 0, 0, 0, 0, 0]) << (8 * at)
}

/// [`window`] of `text[start..start + len]` (`len` 2 to 8) with one 8-byte load, when `text`
/// has 8 bytes at `start`.
#[inline(always)]
fn window_in(text: &[u8], start: usize, len: usize) -> u64 {
    match text.get(start..).and_then(crate::byte_prefix::<8>) {
        Some(eight) => u64::from_le_bytes(*eight) & (u64::MAX >> (64 - 8 * len)),
        None => window(&text[start..start + len]),
    }
}

#[inline(always)]
const fn strict_slot(window: u64, len: usize, multiplier: u64) -> usize {
    // Each keyword occupies at most 16 bytes. The hash uses its high byte as the slot.
    let length = u64::from_le_bytes([len.to_le_bytes()[0], 0, 0, 0, 0, 0, 0, 0]);
    let slot = (window ^ length).wrapping_mul(multiplier).to_be_bytes()[0];
    crate::wide(u32::from_le_bytes([slot, 0, 0, 0]))
}

#[derive(Clone, Copy)]
struct StrictEntry {
    window: u64,
    len: u8,
    kind: SyntaxKind,
    since: Edition,
}

/// The first odd multiplier, in a fixed sequence, that sends every strict keyword to a slot of
/// its own among 256. The sequence is a constant, so the table is the same in every build.
#[expect(
    blaze::retry,
    reason = "not a retry: `tries` bounds a compile-time search over multipliers, and the bound's assert fails the build"
)]
const STRICT_MULTIPLIER: u64 = {
    assert!(STRICT_LENGTHS.0 >= 2 && STRICT_LENGTHS.1 <= 8, "a window holds 2 to 8 bytes");
    assert!(STRICT.len() < 256, "an entry's index, the empty slots' included, is a u8");
    let mut multiplier: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut tries = 0;
    loop {
        assert!(tries < 100_000, "no perfect multiplier for the strict keywords");
        let mut taken = [false; 256];
        let mut i = 0;
        while i < STRICT.len() {
            let bytes = STRICT[i].0.as_bytes();
            let slot = strict_slot(window(bytes), bytes.len(), multiplier);
            if taken[slot] {
                break;
            }
            taken[slot] = true;
            i += 1;
        }
        if i == STRICT.len() {
            break multiplier;
        }
        multiplier = multiplier
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407)
            | 1;
        tries += 1;
    }
};

/// Each slot's entry in [`STRICT_ENTRIES`]; an empty slot names the last entry, whose length
/// (0) no looked-up identifier has.
static STRICT_SLOTS: [u8; 256] = {
    let mut slots = [STRICT.len().to_le_bytes()[0]; 256];
    let mut i = 0;
    while i < STRICT.len() {
        let bytes = STRICT[i].0.as_bytes();
        slots[strict_slot(window(bytes), bytes.len(), STRICT_MULTIPLIER)] = i.to_le_bytes()[0];
        i += 1;
    }
    slots
};

static STRICT_ENTRIES: [StrictEntry; STRICT.len() + 1] = {
    let empty = StrictEntry { window: 0, len: 0, kind: EOF, since: Edition::Edition2015 };
    let mut entries = [empty; STRICT.len() + 1];
    let mut i = 0;
    while i < STRICT.len() {
        let (name, kind, since) = STRICT[i];
        let (window, len) = (window(name.as_bytes()), name.len().to_le_bytes()[0]);
        entries[i] = StrictEntry { window, len, kind, since };
        i += 1;
    }
    entries
};

/// Every strict, reserved and contextual keyword's text, a text in both lists twice.
pub(super) fn texts() -> impl Iterator<Item = &'static str> {
    STRICT_NAMES.into_iter().chain(CONTEXTUAL_NAMES)
}

/// [`SyntaxKind::from_keyword`].
#[inline]
pub(super) fn strict(ident: &str, edition: Edition) -> Option<SyntaxKind> {
    let bytes = ident.as_bytes();
    let len = bytes.len();
    if len < STRICT_LENGTHS.0 || len > STRICT_LENGTHS.1 {
        return None;
    }
    strict_window(window(bytes), len, edition)
}

/// [`SyntaxKind::from_keyword_in`].
#[inline]
pub(super) fn strict_in(
    text: &[u8],
    start: usize,
    len: usize,
    edition: Edition,
) -> Option<SyntaxKind> {
    if len < STRICT_LENGTHS.0 || len > STRICT_LENGTHS.1 || len > text.len().saturating_sub(start) {
        return None;
    }
    strict_window(window_in(text, start, len), len, edition)
}

/// The identifier `text[start..start + len]` (`len` 1 to 8) as one word, its bytes
/// little-endian and zero above them: the window the strict keywords' hash reads, which the
/// lexer also hashes for the interner ([`blaze_phf::name_hash`] of one word).
#[inline(always)]
pub(crate) fn ident_window(text: &[u8], start: usize, len: usize) -> u64 {
    debug_assert!((1..=8).contains(&len));
    match len {
        1 => u64::from(text[start]),
        _ => window_in(text, start, len),
    }
}

/// [`SyntaxKind::from_keyword`] of an identifier of `len` bytes (1 to 8) whose window is
/// `window` ([`ident_window`]).
#[inline(always)]
pub(crate) fn strict_by_window(window: u64, len: usize, edition: Edition) -> Option<SyntaxKind> {
    if len < STRICT_LENGTHS.0 || len > STRICT_LENGTHS.1 {
        return None;
    }
    strict_window(window, len, edition)
}

/// Whether `kind` is one of the strict or reserved keywords' kinds, in any edition: a kind the
/// lexer gives an identifier.
#[inline]
pub(crate) fn is_strict_kind(kind: SyntaxKind) -> bool {
    STRICT_KINDS.get(kind.index()).copied().unwrap_or(false)
}

static STRICT_KINDS: [bool; SyntaxKind::__LAST.index() + 1] = {
    let mut kinds = [false; SyntaxKind::__LAST.index() + 1];
    let mut i = 0;
    while i < STRICT.len() {
        kinds[STRICT[i].1.index()] = true;
        i += 1;
    }
    kinds
};

#[inline(always)]
fn strict_window(window: u64, len: usize, edition: Edition) -> Option<SyntaxKind> {
    let entry = STRICT_ENTRIES[usize::from(STRICT_SLOTS[strict_slot(window, len, STRICT_MULTIPLIER)])];
    let found = entry.window == window && usize::from(entry.len) == len && entry.since <= edition;
    found.then_some(entry.kind)
}

#[inline(always)]
fn contextual_window(lo: u64, hi: u64, len: usize, edition: Edition) -> Option<SyntaxKind> {
    let entry = CONTEXTUAL_ENTRIES
        [usize::from(CONTEXTUAL_SLOTS[contextual_slot(lo, hi, len, CONTEXTUAL_MULTIPLIER)])];
    let found = entry.lo == lo && entry.hi == hi && usize::from(entry.len) == len && edition <= entry.last;
    found.then_some(entry.kind)
}

/// [`SyntaxKind::from_contextual_keyword`].
#[inline]
pub(super) fn contextual(ident: &str, edition: Edition) -> Option<SyntaxKind> {
    let bytes = ident.as_bytes();
    let len = bytes.len();
    if len < CONTEXTUAL_LENGTHS.0 || len > CONTEXTUAL_LENGTHS.1 {
        return None;
    }
    let (lo, hi) = window2(bytes);
    contextual_window(lo, hi, len, edition)
}

/// [`SyntaxKind::from_contextual_keyword_in`]: branchless 2-word multiplicative hash with a single
/// 16-byte load when `text` has 16 bytes at `start`.
#[inline]
pub(super) fn contextual_in(
    text: &[u8],
    start: usize,
    len: usize,
    edition: Edition,
) -> Option<SyntaxKind> {
    if len < CONTEXTUAL_LENGTHS.0 || len > CONTEXTUAL_LENGTHS.1 {
        return None;
    }
    let (lo, hi) = window2_in(text, start, len)?;
    contextual_window(lo, hi, len, edition)
}

#[cfg(test)]
mod tests {
    use super::{
        CONTEXTUAL_LENGTHS, CONTEXTUAL_NAMES, STRICT_LENGTHS, STRICT_NAMES, contextual,
        contextual_in, strict, strict_in, texts,
    };
    use crate::SyntaxKind::{
        ABSTRACT_KW, ASM_KW, ASYNC_KW, AS_KW, ATT_SYNTAX_KW, AUTO_KW, AWAIT_KW, BECOME_KW,
        BIKESHED_KW, BOX_KW, BREAK_KW, BUILTIN_KW, BY_KW, CFG_ATTR_KW, CFG_KW, CLOBBER_ABI_KW,
        COMPTIME_KW, CONST_KW, CONTINUE_KW, CRATE_KW, DECREASES_KW, DEFAULT_KW, DEFER_KW, DEREF_KW,
        DO_KW, DYN_KW, ELSE_KW, ENSURES_KW, ENUM_KW, EOF, ERRDEFER_KW, EXTERN_KW, FALSE_KW,
        FINAL_KW, FN_KW, FORMAT_ARGS_KW, FOR_KW, GEN_KW, GHOST_KW, GLOBAL_ASM_KW, IDENT, IF_KW,
        IMPL_KW, INCLUDE_BYTES_KW, INLATEOUT_KW, INLINE_KW, INOUT_KW, INVARIANT_KW, IN_KW, IS_KW,
        LABEL_KW, LATEOUT_KW, LET_KW, LOOP_KW, MACHINE_KW, MACRO_KW, MACRO_RULES_KW, MATCH_KW,
        MAY_UNWIND_KW, MOD_KW, MOVE_KW, MUT_KW, NAKED_ASM_KW, NOMEM_KW, NORETURN_KW, NOSTACK_KW,
        NULL_KW, OFFSET_OF_KW, ON_KW, OPTIONS_KW, OUT_KW, OVERRIDE_KW, PATTERN_TYPE_KW, PIN_KW,
        PRESERVES_FLAGS_KW, PRIV_KW, PROOF_KW, PUB_KW, PURE_KW, RAW_KW, READONLY_KW, RECOMMENDS_KW,
        REF_KW, REGION_KW, REQUIRES_KW, RETURN_KW, SAFE_KW, SELF_KW, SELF_TYPE_KW, SPEC_KW,
        STATE_KW, STATIC_KW, STRUCT_KW, SUPER_KW, SYM_KW, TRAIT_KW, TRUE_KW, TRY_KW, TYPEOF_KW,
        TYPE_KW, UNION_KW, UNIQ_KW, UNSAFE_KW, UNSIZED_KW, UNWRAP_BINDER_KW, USE_KW, USING_KW,
        VIRTUAL_KW, WHERE_KW, WHILE_KW, WITH_KW, WRAP_BINDER_KW, YEET_KW, YIELD_KW,
    };
    use crate::{Edition, SyntaxKind};

    /// The `match` the tables replace, as the grammar generator wrote it.
    fn strict_by_match(ident: &str, edition: Edition) -> Option<SyntaxKind> {
        let kw = match ident {
            "Self" => SELF_TYPE_KW,
            "abstract" => ABSTRACT_KW,
            "as" => AS_KW,
            "become" => BECOME_KW,
            "box" => BOX_KW,
            "break" => BREAK_KW,
            "const" => CONST_KW,
            "continue" => CONTINUE_KW,
            "crate" => CRATE_KW,
            "do" => DO_KW,
            "else" => ELSE_KW,
            "enum" => ENUM_KW,
            "extern" => EXTERN_KW,
            "false" => FALSE_KW,
            "final" => FINAL_KW,
            "fn" => FN_KW,
            "for" => FOR_KW,
            "if" => IF_KW,
            "impl" => IMPL_KW,
            "in" => IN_KW,
            "let" => LET_KW,
            "loop" => LOOP_KW,
            "macro" => MACRO_KW,
            "match" => MATCH_KW,
            "mod" => MOD_KW,
            "move" => MOVE_KW,
            "mut" => MUT_KW,
            "override" => OVERRIDE_KW,
            "priv" => PRIV_KW,
            "pub" => PUB_KW,
            "ref" => REF_KW,
            "return" => RETURN_KW,
            "self" => SELF_KW,
            "static" => STATIC_KW,
            "struct" => STRUCT_KW,
            "super" => SUPER_KW,
            "trait" => TRAIT_KW,
            "true" => TRUE_KW,
            "type" => TYPE_KW,
            "typeof" => TYPEOF_KW,
            "unsafe" => UNSAFE_KW,
            "unsized" => UNSIZED_KW,
            "use" => USE_KW,
            "virtual" => VIRTUAL_KW,
            "where" => WHERE_KW,
            "while" => WHILE_KW,
            "yield" => YIELD_KW,
            "async" if Edition::Edition2018 <= edition => ASYNC_KW,
            "await" if Edition::Edition2018 <= edition => AWAIT_KW,
            "dyn" if Edition::Edition2018 <= edition => DYN_KW,
            "gen" if Edition::Edition2024 <= edition => GEN_KW,
            "try" if Edition::Edition2018 <= edition => TRY_KW,
            _ => return None,
        };
        Some(kw)
    }

    fn contextual_by_match(ident: &str, edition: Edition) -> Option<SyntaxKind> {
        let kw = match ident {
            "asm" => ASM_KW,
            "att_syntax" => ATT_SYNTAX_KW,
            "auto" => AUTO_KW,
            "bikeshed" => BIKESHED_KW,
            "builtin" => BUILTIN_KW,
            "cfg" => CFG_KW,
            "cfg_attr" => CFG_ATTR_KW,
            "clobber_abi" => CLOBBER_ABI_KW,
            "default" => DEFAULT_KW,
            "deref" => DEREF_KW,
            "dyn" if edition < Edition::Edition2018 => DYN_KW,
            "format_args" => FORMAT_ARGS_KW,
            "global_asm" => GLOBAL_ASM_KW,
            "include_bytes" => INCLUDE_BYTES_KW,
            "inlateout" => INLATEOUT_KW,
            "inout" => INOUT_KW,
            "is" => IS_KW,
            "label" => LABEL_KW,
            "lateout" => LATEOUT_KW,
            "macro_rules" => MACRO_RULES_KW,
            "may_unwind" => MAY_UNWIND_KW,
            "naked_asm" => NAKED_ASM_KW,
            "nomem" => NOMEM_KW,
            "noreturn" => NORETURN_KW,
            "nostack" => NOSTACK_KW,
            "null" => NULL_KW,
            "offset_of" => OFFSET_OF_KW,
            "options" => OPTIONS_KW,
            "out" => OUT_KW,
            "pattern_type" => PATTERN_TYPE_KW,
            "pin" => PIN_KW,
            "preserves_flags" => PRESERVES_FLAGS_KW,
            "pure" => PURE_KW,
            "raw" => RAW_KW,
            "readonly" => READONLY_KW,
            "safe" => SAFE_KW,
            "sym" => SYM_KW,
            "union" => UNION_KW,
            "unwrap_binder" => UNWRAP_BINDER_KW,
            "wrap_binder" => WRAP_BINDER_KW,
            "decreases" => DECREASES_KW,
            "ensures" => ENSURES_KW,
            "invariant" => INVARIANT_KW,
            "recommends" => RECOMMENDS_KW,
            "requires" => REQUIRES_KW,
            "spec" => SPEC_KW,
            "proof" => PROOF_KW,
            "ghost" => GHOST_KW,
            "uniq" => UNIQ_KW,
            "inline" => INLINE_KW,
            "defer" => DEFER_KW,
            "using" => USING_KW,
            "with" => WITH_KW,
            "region" => REGION_KW,
            "comptime" => COMPTIME_KW,
            "machine" => MACHINE_KW,
            "state" => STATE_KW,
            "on" => ON_KW,
            "by" => BY_KW,
            "errdefer" => ERRDEFER_KW,
            "yeet" => YEET_KW,
            _ => return None,
        };
        Some(kw)
    }

    const EDITIONS: [Edition; 4] =
        [Edition::Edition2015, Edition::Edition2018, Edition::Edition2021, Edition::Edition2024];

    #[test]
    fn tables_give_what_the_match_gave() {
        let mut idents: Vec<String> = Vec::new();
        for name in STRICT_NAMES.iter().chain(&CONTEXTUAL_NAMES) {
            idents.push((*name).to_owned());
            idents.push(format!("{name}_"));
            idents.push(format!("r#{name}"));
            idents.push(name.to_uppercase());
            idents.push(name[1..].to_owned());
            idents.push(name[..name.len() - 1].to_owned());
            idents.push(name.repeat(2));
            for i in 0..name.len() {
                let mut changed = name.as_bytes().to_vec();
                changed[i] ^= 1;
                idents.extend(String::from_utf8(changed));
                idents.push(format!("{}{}", &name[..=i], &name[i..]));
            }
        }
        idents.extend(
            ["", "_", "a", "x", "self_", "Self_", "macro_rules!", "union_", "unions"]
                .map(String::from),
        );
        idents.push("a".repeat(100));
        for ident in &idents {
            for edition in EDITIONS {
                assert_eq!(
                    strict(ident, edition),
                    strict_by_match(ident, edition),
                    "{ident:?} {edition:?}"
                );
                assert_eq!(
                    contextual(ident, edition),
                    contextual_by_match(ident, edition),
                    "{ident:?} {edition:?}"
                );
                assert_eq!(
                    SyntaxKind::from_keyword(ident, edition),
                    strict_by_match(ident, edition)
                );
                for text in [
                    format!(" {ident} = x; // trailing padding\n"),
                    format!(" {ident} = x;\n"),
                    format!(" {ident}"),
                ] {
                    assert_eq!(
                        strict_in(text.as_bytes(), 1, ident.len(), edition),
                        strict_by_match(ident, edition),
                        "{text:?} {edition:?}"
                    );
                    assert_eq!(
                        contextual_in(text.as_bytes(), 1, ident.len(), edition),
                        contextual_by_match(ident, edition),
                        "{text:?} {edition:?}"
                    );
                }
                assert_eq!(
                    SyntaxKind::from_contextual_keyword(ident, edition),
                    contextual_by_match(ident, edition)
                );
            }
        }
    }

    #[test]
    fn a_lookup_allocates_nothing() {
        let text = "fn main() { let r#type = Self::new(); macro_rules! union {} }".repeat(4);
        let words: Vec<(usize, usize)> = text
            .match_indices(|c: char| !c.is_alphanumeric() && c != '_')
            .scan(0, |start, (at, sep)| {
                let word = (*start, at - *start);
                *start = at + sep.len();
                Some(word)
            })
            .filter(|&(_, len)| len > 0)
            .collect();
        blaze_alloc_count::assert_at_most(0, "keyword lookups", || {
            for &(start, len) in &words {
                for edition in EDITIONS {
                    let ident = &text[start..start + len];
                    core::hint::black_box(SyntaxKind::from_keyword(ident, edition));
                    core::hint::black_box(SyntaxKind::from_keyword_in(
                        text.as_bytes(),
                        start,
                        len,
                        edition,
                    ));
                    core::hint::black_box(SyntaxKind::from_contextual_keyword(ident, edition));
                    core::hint::black_box(SyntaxKind::from_contextual_keyword_in(
                        text.as_bytes(),
                        start,
                        len,
                        edition,
                    ));
                }
            }
        });
    }

    #[test]
    fn keyword_kinds_reach_full_and_outline_inputs() {
        for edition in Edition::iter() {
            for name in texts().chain(["reuse"]) {
                let strict = strict_by_match(name, edition);
                let contextual = contextual_by_match(name, edition);
                if let Some(kind) = strict.or(contextual) {
                    assert_eq!(kind.fixed_text(), Some(name));
                    assert_eq!(kind.is_strict_keyword(edition), strict.is_some());
                    assert_eq!(kind.is_contextual_keyword(edition), contextual.is_some());
                    assert!(kind.is_keyword(edition));
                }
                let text = format!("{name} r#{name}");
                for lexed in [
                    crate::LexedStr::new(edition, &text),
                    crate::LexedStr::new_outline(edition, &text),
                ] {
                    let input = lexed.to_input(edition);
                    let tokens = input.tokens();
                    assert_eq!(tokens.len(), 2, "{edition} {text}");
                    assert_eq!(tokens.kind(0), strict.unwrap_or(IDENT), "{edition} {text}");
                    let expected = if strict.is_some() { EOF } else { contextual.unwrap_or(IDENT) };
                    assert_eq!(tokens.contextual_kind(0), expected, "{edition} {text}");
                    assert_eq!(tokens.kind(1), IDENT, "{edition} {text}");
                    assert_eq!(tokens.contextual_kind(1), IDENT, "{edition} {text}");
                }
            }
        }
    }

    #[test]
    fn edition_keywords() {
        assert_eq!(strict("async", Edition::Edition2015), None);
        assert_eq!(strict("async", Edition::Edition2018), Some(ASYNC_KW));
        assert_eq!(strict("gen", Edition::Edition2021), None);
        assert_eq!(strict("gen", Edition::Edition2024), Some(GEN_KW));
        assert_eq!(contextual("dyn", Edition::Edition2015), Some(DYN_KW));
        assert_eq!(contextual("dyn", Edition::Edition2018), None);
        assert_eq!(STRICT_LENGTHS, (2, 8));
        assert_eq!(CONTEXTUAL_LENGTHS, (2, 15));
    }
}
