//! Zero-alloc, `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO `const fn` Multi-Pattern
//! Automaton Compiler (`bstd::automaton`).
//!
//! Compiles composable pattern sets at compile time into flat, L1-cache-resident deterministic
//! finite automata (`<= 16 KB` for typical rule sets) with zero heap allocations and zero
//! runtime construction cost:
//!
//! - **Composable byte/regex-subset patterns ([`Pat`], [`compile_byte_dfa`], [`ByteDfa`],
//!   [`ByteDfa8`])**: Glushkov NFA -> subset-constructed DFA with **256-byte equivalence-class
//!   compression** (`class_map: [u8; 256]`), **power-of-2 shift-stride indexing**
//!   (`(state << CLASS_SHIFT) | class`, zero multiply on the state-step critical path),
//!   **16-byte / 64-byte SIMD/NEON nibble-mask (`Teddy`) anchor skip** at `state == 0` via safe
//!   `core::simd::Simd::<u8, 16>::swizzle_dyn` (`tbl` on AArch64, `pshufb` on SSSE3+), and
//!   accepting pattern bitsets (`u128` / `u64`).
//! - **Multi-pattern token/symbol streams ([`TokenPattern`], [`compile_token_dfa`],
//!   [`TokenDfa`])**: Aho-Corasick DFA-DAG with **symbol equivalence-class compression**
//!   (ordered so dead + non-starter classes bypass all transition tables at `state == 0`),
//!   **interior/leaf state partitioning** (accepting leaf states allocate zero transition rows),
//!   and **Tarjan-Yao First-Fit Decreasing row-displacement (comb) packing** (`base`/`check`/`next`
//!   plus direct O(1) `root` lookup).

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

use core::simd::Simd;
use core::simd::num::SimdUint;

use blaze_int::{Cast, idx};

/// Sentinel indicating no pattern ends at a state or follows in a match list.
pub const NO_MATCH: u16 = u16::MAX;
/// Sentinel indicating no transition exists in an uncompressed trie/comb slot.
pub const DEAD_STATE: u16 = u16::MAX;
/// Maximum number of Glushkov leaf positions supported in [`compile_byte_dfa`].
pub const MAX_GLUSHKOV_POS: usize = 128;
/// Maximum number of patterns supported in [`compile_byte_dfa`] (one bit each in `u128`).
pub const MAX_BYTE_PATTERNS: usize = 128;
/// Maximum reachable DFA states during `const fn` [`compile_byte_dfa`] construction.
pub const MAX_BYTE_DFA_STATES: usize = 256;
/// Maximum symbol length of a single [`TokenPattern`].
pub const MAX_TOKEN_PAT_LEN: usize = 16;
/// Maximum states supported during `const fn` [`compile_token_dfa`] construction.
pub const MAX_TOKEN_STATES: usize = 512;
/// Maximum patterns supported during `const fn` [`compile_token_dfa`] construction.
pub const MAX_TOKEN_PATS: usize = 256;
/// Maximum distinct equivalence classes supported during `const fn` [`compile_token_dfa`].
pub const MAX_TOKEN_CLASSES: usize = 256;
/// Maximum Tarjan-Yao comb table slots during `const fn` [`compile_token_dfa`].
pub const MAX_COMB_SLOTS: usize = 2048;

// ============================================================================
// Part 1: Composable `const` Byte Pattern Descriptors + Glushkov ByteDfa
// ============================================================================

/// Composable compile-time pattern descriptor compiled by [`compile_byte_dfa`].
///
/// All combinators are pure `const` data with zero runtime allocation and zero nested closure
/// types.
#[derive(Clone, Copy, Debug)]
pub enum Pat {
    /// Exact non-empty literal byte sequence.
    Lit(&'static [u8]),
    /// Concatenation of sub-patterns in order.
    Seq(&'static [Pat]),
    /// Alternation (union) of sub-patterns.
    Alt(&'static [Pat]),
    /// Single byte matching any byte present in the slice.
    AnyOf(&'static [u8]),
    /// Single byte matching any value in the inclusive range `lo..=hi`.
    ByteRange(u8, u8),
}

impl Pat {
    /// Literal byte sequence pattern.
    pub const fn lit(bytes: &'static [u8]) -> Self {
        Self::Lit(bytes)
    }

    /// Concatenation of sub-patterns.
    pub const fn seq(parts: &'static [Pat]) -> Self {
        Self::Seq(parts)
    }

    /// Alternation (union) of sub-patterns.
    pub const fn alt(branches: &'static [Pat]) -> Self {
        Self::Alt(branches)
    }

    /// Single byte matching any byte in `bytes`.
    pub const fn any_of(bytes: &'static [u8]) -> Self {
        Self::AnyOf(bytes)
    }

    /// Single byte matching any byte in `lo..=hi`.
    pub const fn range(lo: u8, hi: u8) -> Self {
        Self::ByteRange(lo, hi)
    }
}

/// Exact compile-time dimensions returned by [`byte_dfa_dims`] for sizing [`ByteDfa`] /
/// [`ByteDfa8`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ByteDfaDims {
    pub states: usize,
    pub classes: usize,
    /// Power-of-2 column stride (`classes.next_power_of_two()`) for zero-multiply shift-OR
    /// state transitions `(state << CLASS_SHIFT) | class`.
    pub stride: usize,
}

/// 256-bit byte membership set stored as 4 `u64` words.
#[derive(Clone, Copy)]
struct ByteSet {
    words: [u64; 4],
}

impl ByteSet {
    const EMPTY: Self = Self { words: [0; 4] };

    const fn insert(&mut self, b: u8) {
        self.words[Cast::<u8, usize>::widen(b >> 6)] |= 1u64 << (b & 63);
    }
}

/// Intermediate Glushkov NFA built at `const` time from `&[Pat]`.
struct GlushkovNfa {
    n_pos: usize,
    pos_bytes: [ByteSet; MAX_GLUSHKOV_POS],
    follow: [u128; MAX_GLUSHKOV_POS],
    root_first: u128,
    pat_last: [u128; MAX_BYTE_PATTERNS],
    n_pats: usize,
}

#[derive(Clone, Copy)]
struct Fragment {
    first: u128,
    last: u128,
}

impl GlushkovNfa {
    const fn new() -> Self {
        Self {
            n_pos: 0,
            pos_bytes: [ByteSet::EMPTY; MAX_GLUSHKOV_POS],
            follow: [0; MAX_GLUSHKOV_POS],
            root_first: 0,
            pat_last: [0; MAX_BYTE_PATTERNS],
            n_pats: 0,
        }
    }

    const fn add_pos(&mut self, set: ByteSet) -> usize {
        assert!(self.n_pos < MAX_GLUSHKOV_POS, "pattern exceeds MAX_GLUSHKOV_POS (128)");
        let id = self.n_pos;
        self.pos_bytes[id] = set;
        self.n_pos += 1;
        id
    }

    const fn connect(&mut self, from_mask: u128, to_mask: u128) {
        let mut m = from_mask;
        // Bounded: at most 128 set bits.
        while m != 0 {
            let p = idx(m.trailing_zeros());
            self.follow[p] |= to_mask;
            m &= m - 1;
        }
    }

    const fn lower_pat(&mut self, pat: &Pat) -> Fragment {
        match *pat {
            Pat::Lit(bytes) => {
                assert!(!bytes.is_empty(), "Pat::Lit must be non-empty");
                let mut first = 0u128;
                let mut prev = 0u128;
                let mut i = 0;
                // Bounded: one turn per byte of the literal.
                while i < bytes.len() {
                    let mut set = ByteSet::EMPTY;
                    set.insert(bytes[i]);
                    let bit = 1u128 << self.add_pos(set);
                    if i == 0 {
                        first = bit;
                    } else {
                        self.connect(prev, bit);
                    }
                    prev = bit;
                    i += 1;
                }
                Fragment { first, last: prev }
            }
            Pat::AnyOf(bytes) => {
                assert!(!bytes.is_empty(), "Pat::AnyOf must be non-empty");
                let mut set = ByteSet::EMPTY;
                let mut i = 0;
                // Bounded: one turn per byte in the class.
                while i < bytes.len() {
                    set.insert(bytes[i]);
                    i += 1;
                }
                let bit = 1u128 << self.add_pos(set);
                Fragment { first: bit, last: bit }
            }
            Pat::ByteRange(lo, hi) => {
                assert!(lo <= hi, "Pat::ByteRange requires lo <= hi");
                let mut set = ByteSet::EMPTY;
                let mut b = lo;
                // Bounded: at most 256 iterations.
                loop {
                    set.insert(b);
                    if b == hi {
                        break;
                    }
                    b += 1;
                }
                let bit = 1u128 << self.add_pos(set);
                Fragment { first: bit, last: bit }
            }
            Pat::Seq(parts) => {
                assert!(!parts.is_empty(), "Pat::Seq must be non-empty");
                let first_frag = self.lower_pat(&parts[0]);
                let mut last = first_frag.last;
                let mut i = 1;
                // Bounded: one turn per element of `parts`.
                while i < parts.len() {
                    let next_frag = self.lower_pat(&parts[i]);
                    self.connect(last, next_frag.first);
                    last = next_frag.last;
                    i += 1;
                }
                Fragment { first: first_frag.first, last }
            }
            Pat::Alt(branches) => {
                assert!(!branches.is_empty(), "Pat::Alt must be non-empty");
                let mut first = 0u128;
                let mut last = 0u128;
                let mut i = 0;
                // Bounded: one turn per branch.
                while i < branches.len() {
                    let f = self.lower_pat(&branches[i]);
                    first |= f.first;
                    last |= f.last;
                    i += 1;
                }
                Fragment { first, last }
            }
        }
    }

    const fn build(patterns: &[Pat]) -> Self {
        assert!(!patterns.is_empty(), "at least one pattern is required");
        assert!(patterns.len() <= MAX_BYTE_PATTERNS, "at most MAX_BYTE_PATTERNS (128) supported");
        let mut nfa = Self::new();
        nfa.n_pats = patterns.len();
        let mut p = 0;
        // Bounded: one turn per pattern.
        while p < patterns.len() {
            let frag = nfa.lower_pat(&patterns[p]);
            nfa.root_first |= frag.first;
            nfa.pat_last[p] = frag.last;
            p += 1;
        }
        nfa
    }

    /// Bitmask of Glushkov positions that accept byte `b`.
    const fn pos_mask_for_byte(&self, b: usize) -> u128 {
        let word = b >> 6;
        let bit = 1u64 << (b & 63);
        let mut mask = 0u128;
        let mut i = 0;
        // Bounded: `n_pos <= 128`.
        while i < self.n_pos {
            if self.pos_bytes[i].words[word] & bit != 0 {
                mask |= 1u128 << i;
            }
            i += 1;
        }
        mask
    }
}

/// Intermediate subset-constructed byte DFA with final equivalence-class compression and
/// precomputed 16-byte Teddy nibble masks for `state == 0` SIMD anchor skipping.
struct CompiledByteDfa {
    class_map: [u8; 256],
    teddy_lo: [u8; 16],
    teddy_hi: [u8; 16],
    n_classes: usize,
    n_states: usize,
    next: [[u16; 256]; MAX_BYTE_DFA_STATES],
    accept: [u128; MAX_BYTE_DFA_STATES],
}

const fn build_byte_dfa_raw(patterns: &[Pat]) -> CompiledByteDfa {
    let nfa = GlushkovNfa::build(patterns);

    // Phase 1: pre-partition the 256 byte alphabet by identical Glushkov position masks.
    // Class 0 is reserved for the dead/background byte class (mask == 0) if any byte has mask 0.
    let mut pre_map = [0usize; 256];
    let mut pre_masks = [0u128; 256];
    let mut n_pre = 0usize;

    let mut byte_masks = [0u128; 256];
    let mut b = 0usize;
    while b < 256 {
        byte_masks[b] = nfa.pos_mask_for_byte(b);
        if byte_masks[b] == 0 {
            n_pre = 1;
        }
        b += 1;
    }

    let mut b = 0usize;
    // Bounded: 256 bytes.
    while b < 256 {
        let m = byte_masks[b];
        let mut found = usize::MAX;
        let mut c = 0;
        while c < n_pre {
            if pre_masks[c] == m {
                found = c;
                break;
            }
            c += 1;
        }
        if found != usize::MAX {
            pre_map[b] = found;
        } else {
            pre_masks[n_pre] = m;
            pre_map[b] = n_pre;
            n_pre += 1;
        }
        b += 1;
    }

    // Phase 2: subset construction over pre-classes (unanchored streaming: root_first is
    // always active so matches may start at any byte offset).
    let mut state_sets = [0u128; MAX_BYTE_DFA_STATES];
    // Encode each state once, keeping the dense transition matrix compact.
    let mut state_ids = [0u16; MAX_BYTE_DFA_STATES];
    let mut raw_next = [[0u16; 256]; MAX_BYTE_DFA_STATES];
    let mut accept = [0u128; MAX_BYTE_DFA_STATES];
    let mut n_states = 1usize; // state 0 = empty active set (start state)
    state_sets[0] = 0;

    let mut s = 0usize;
    // Bounded: `n_states <= MAX_BYTE_DFA_STATES`.
    while s < n_states {
        let cur_set = state_sets[s];
        let mut follow_union = nfa.root_first;
        let mut m = cur_set;
        while m != 0 {
            let p = idx(m.trailing_zeros());
            follow_union |= nfa.follow[p];
            m &= m - 1;
        }

        let mut acc = 0u128;
        let mut pat = 0;
        while pat < nfa.n_pats {
            if (cur_set & nfa.pat_last[pat]) != 0 {
                acc |= 1u128 << pat;
            }
            pat += 1;
        }
        accept[s] = acc;

        let mut c = 0;
        while c < n_pre {
            let dst_set = follow_union & pre_masks[c];
            let mut dst_id = usize::MAX;
            let mut k = 0;
            while k < n_states {
                if state_sets[k] == dst_set {
                    dst_id = k;
                    break;
                }
                k += 1;
            }
            if dst_id == usize::MAX {
                assert!(n_states < MAX_BYTE_DFA_STATES, "ByteDfa exceeds MAX_BYTE_DFA_STATES (256)");
                dst_id = n_states;
                state_sets[n_states] = dst_set;
                state_ids[n_states] = state_ids[n_states - 1] + 1;
                n_states += 1;
            }
            raw_next[s][c] = state_ids[dst_id];
            c += 1;
        }
        s += 1;
    }

    // Phase 3: final equivalence-class column compression across all reachable DFA states.
    let mut pre_to_final = [0usize; 256];
    let mut final_rep = [0usize; 256];
    let mut n_classes = 0usize;
    let mut c = 0;
    while c < n_pre {
        let mut found = usize::MAX;
        let mut f = 0;
        while f < n_classes {
            let rep = final_rep[f];
            let mut eq = true;
            let mut st = 0;
            while st < n_states {
                if raw_next[st][c] != raw_next[st][rep] {
                    eq = false;
                    break;
                }
                st += 1;
            }
            if eq {
                found = f;
                break;
            }
            f += 1;
        }
        if found != usize::MAX {
            pre_to_final[c] = found;
        } else {
            final_rep[n_classes] = c;
            pre_to_final[c] = n_classes;
            n_classes += 1;
        }
        c += 1;
    }

    let mut next = [[0u16; 256]; MAX_BYTE_DFA_STATES];
    let mut st = 0;
    while st < n_states {
        let mut f = 0;
        while f < n_classes {
            next[st][f] = raw_next[st][final_rep[f]];
            f += 1;
        }
        st += 1;
    }

    // Phase 4: Build 16-byte SIMD/NEON Teddy nibble masks for all bytes that escape state `0`
    // (`next[0][class_map[b]] != 0`, or where state 0 itself accepts — empty never occurs here).
    // Bit `hi & 7` encodes high nibble `hi` (100% exact with zero false positives for all 128
    // ASCII bytes, and zero false negatives for all 256 byte values including 0x80..=0xFF).
    let mut class_map = [0u8; 256];
    let mut teddy_lo = [0u8; 16];
    let mut teddy_hi = [0u8; 16];
    let mut b = 0usize;
    while b < 256 {
        let cls = pre_to_final[pre_map[b]];
        class_map[b] = Cast::<usize, u8>::truncate(cls);
        if next[0][cls] != 0 {
            let lo = b & 0x0F;
            let hi = b >> 4;
            let bit = 1u8 << (hi & 7);
            teddy_lo[lo] |= bit;
            teddy_hi[hi] |= bit;
        }
        b += 1;
    }

    CompiledByteDfa { class_map, teddy_lo, teddy_hi, n_classes, n_states, next, accept }
}

/// Computes the exact `(states, classes, stride)` dimensions needed for [`compile_byte_dfa`] /
/// [`compile_byte_dfa8`], where `stride = classes.next_power_of_two()` enables zero-multiply
/// shift-OR indexing `(state << CLASS_SHIFT) | class`.
pub const fn byte_dfa_dims(patterns: &[Pat]) -> ByteDfaDims {
    let raw = build_byte_dfa_raw(patterns);
    ByteDfaDims {
        states: raw.n_states,
        classes: raw.n_classes,
        stride: raw.n_classes.next_power_of_two(),
    }
}

/// Extracts the index (`0..16`) of the first non-zero byte in a non-zero `Simd<u8, 16>` lane
/// vector using two branchless `u64` `trailing_zeros` ops (zero `unsafe`).
#[inline(always)]
fn first_nonzero_lane16(v: Simd<u8, 16>) -> usize {
    let a = v.to_array();
    let lo = u64::from_le_bytes([a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]]);
    if lo != 0 {
        idx(lo.trailing_zeros() >> 3)
    } else {
        let hi = u64::from_le_bytes([a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15]]);
        8 + idx(hi.trailing_zeros() >> 3)
    }
}

/// Skips non-starting bytes from `pos` in `haystack` using 64-byte (4x16B unrolled) and 16-byte
/// safe SIMD/NEON nibble-mask (`Teddy`) lookups (`swizzle_dyn` -> `tbl` on AArch64, `pshufb` on
/// SSSE3+). Never skips any byte `b` with `(teddy_lo[b & 15] & teddy_hi[b >> 4]) != 0`.
#[inline(always)]
fn teddy_skip_root(
    haystack: &[u8],
    mut pos: usize,
    lo_tbl: Simd<u8, 16>,
    hi_tbl: Simd<u8, 16>,
) -> usize {
    let nibble = Simd::<u8, 16>::splat(0x0F);
    let four = Simd::<u8, 16>::splat(4);

    // 64-byte unrolled loop: 1 `umaxv`/OR reduction per 64 bytes saturating all NEON pipes.
    for block in haystack[pos..].chunks_exact(64) {
        let c0 = Simd::<u8, 16>::from_slice(&block[0..16]);
        let c1 = Simd::<u8, 16>::from_slice(&block[16..32]);
        let c2 = Simd::<u8, 16>::from_slice(&block[32..48]);
        let c3 = Simd::<u8, 16>::from_slice(&block[48..64]);
        let h0 = lo_tbl.swizzle_dyn(c0 & nibble) & hi_tbl.swizzle_dyn(c0 >> four);
        let h1 = lo_tbl.swizzle_dyn(c1 & nibble) & hi_tbl.swizzle_dyn(c1 >> four);
        let h2 = lo_tbl.swizzle_dyn(c2 & nibble) & hi_tbl.swizzle_dyn(c2 >> four);
        let h3 = lo_tbl.swizzle_dyn(c3 & nibble) & hi_tbl.swizzle_dyn(c3 >> four);
        if (h0 | h1 | h2 | h3).reduce_or() == 0 {
            pos += 64;
            continue;
        }
        if h0.reduce_or() != 0 {
            return pos + first_nonzero_lane16(h0);
        }
        if h1.reduce_or() != 0 {
            return pos + 16 + first_nonzero_lane16(h1);
        }
        if h2.reduce_or() != 0 {
            return pos + 32 + first_nonzero_lane16(h2);
        }
        return pos + 48 + first_nonzero_lane16(h3);
    }

    // 16-byte tail skip.
    for block in haystack[pos..].chunks_exact(16) {
        let c = Simd::<u8, 16>::from_slice(block);
        let h = lo_tbl.swizzle_dyn(c & nibble) & hi_tbl.swizzle_dyn(c >> four);
        if h.reduce_or() == 0 {
            pos += 16;
            continue;
        }
        return pos + first_nonzero_lane16(h);
    }

    pos
}

/// Flat, L1-resident equivalence-class-compressed multi-pattern byte DFA (`u16` state indices,
/// power-of-2 `STRIDE` shift indexing `(state << CLASS_SHIFT) | class`, 16B/64B SIMD Teddy root
/// anchor skip, and `u128` accepting pattern bitset supporting up to 128 patterns).
#[derive(Clone, Copy, Debug)]
pub struct ByteDfa<const STATES: usize, const STRIDE: usize> {
    class_map: [u8; 256],
    teddy_lo: [u8; 16],
    teddy_hi: [u8; 16],
    next: [[u16; STRIDE]; STATES],
    accept: [u128; STATES],
}

impl<const STATES: usize, const STRIDE: usize> ByteDfa<STATES, STRIDE> {
    /// Start state index (`0`).
    pub const START: u16 = 0;
    /// Right/left bit shift for power-of-2 row stride (`1 << CLASS_SHIFT == STRIDE`).
    pub const CLASS_SHIFT: u32 = STRIDE.trailing_zeros();

    /// Equivalence class (`0..STRIDE`) of byte `b`.
    #[inline(always)]
    pub const fn class(&self, b: u8) -> u8 {
        self.class_map[Cast::<u8, usize>::widen(b)]
    }

    /// Advances `state` by one input byte in O(1) using power-of-2 shift-OR indexing
    /// `((state << CLASS_SHIFT) | class)`. Out-of-range states transition to
    /// the absorbing [`DEAD_STATE`] and accept no patterns.
    #[inline(always)]
    pub fn step(&self, state: u16, b: u8) -> u16 {
        if usize::from(state) >= STATES {
            return DEAD_STATE;
        }
        let cls = usize::from(self.class_map[usize::from(b)]);
        self.next.as_flattened()[(usize::from(state) << Self::CLASS_SHIFT) | cls]
    }

    /// Bitmask of all patterns (bit `p` = pattern `p`) ending at `state`.
    #[inline(always)]
    pub const fn accepts(&self, state: u16) -> u128 {
        if Cast::<u16, usize>::widen(state) >= STATES {
            return 0;
        }
        self.accept[Cast::<u16, usize>::widen(state)]
    }

    /// Lower 64-bit accepting bitmask for `<= 64` patterns.
    #[inline(always)]
    pub const fn accepts_u64(&self, state: u16) -> u64 {
        Cast::<u128, u64>::truncate(self.accepts(state))
    }

    /// Total in-memory footprint in bytes of this DFA table.
    pub const fn byte_size(&self) -> usize {
        core::mem::size_of::<Self>()
    }

    /// Pure scalar streaming pass (reference baseline for differential testing against SIMD Teddy).
    #[inline]
    pub fn find_all_scalar(&self, haystack: &[u8], mut on_match: impl FnMut(u16, usize)) {
        let mut state = Self::START;
        let mut pos = 0usize;
        // Bounded: one iteration per input byte.
        while pos < haystack.len() {
            state = self.step(state, haystack[pos]);
            let mut mask = self.accept[usize::from(state)];
            while mask != 0 {
                let pat = Cast::<u32, u16>::truncate(mask.trailing_zeros());
                on_match(pat, pos);
                mask &= mask - 1;
            }
            pos += 1;
        }
    }

    /// Streams through `haystack` in one linear pass with zero allocations, accelerating
    /// `state == 0` stretches via 64B/16B SIMD/NEON Teddy anchor skipping and invoking
    /// `on_match(pattern_id, end_byte_index)` for every pattern ending at each byte position.
    #[inline]
    pub fn find_all(&self, haystack: &[u8], mut on_match: impl FnMut(u16, usize)) {
        let len = haystack.len();
        let lo_tbl = Simd::<u8, 16>::from_array(self.teddy_lo);
        let hi_tbl = Simd::<u8, 16>::from_array(self.teddy_hi);
        let mut state = Self::START;
        let mut pos = 0usize;
        // Bounded: `pos` strictly increases every iteration.
        while pos < len {
            if state == 0 && pos + 16 <= len {
                pos = teddy_skip_root(haystack, pos, lo_tbl, hi_tbl);
                if pos >= len {
                    break;
                }
            }
            state = self.step(state, haystack[pos]);
            let mut mask = self.accept[usize::from(state)];
            while mask != 0 {
                let pat = Cast::<u32, u16>::truncate(mask.trailing_zeros());
                on_match(pat, pos);
                mask &= mask - 1;
            }
            pos += 1;
        }
    }

    /// Returns `true` as soon as any pattern matches anywhere in `haystack` (SIMD Teddy accelerated).
    #[inline]
    pub fn matches_any(&self, haystack: &[u8]) -> bool {
        let len = haystack.len();
        let lo_tbl = Simd::<u8, 16>::from_array(self.teddy_lo);
        let hi_tbl = Simd::<u8, 16>::from_array(self.teddy_hi);
        let mut state = Self::START;
        let mut pos = 0usize;
        // Bounded: `pos` strictly increases every iteration.
        while pos < len {
            if state == 0 && pos + 16 <= len {
                pos = teddy_skip_root(haystack, pos, lo_tbl, hi_tbl);
                if pos >= len {
                    return false;
                }
            }
            state = self.step(state, haystack[pos]);
            if self.accept[usize::from(state)] != 0 {
                return true;
            }
            pos += 1;
        }
        false
    }
}

/// Compiles `patterns` at `const` time into a flat equivalence-class-compressed, power-of-2
/// shift-stride [`ByteDfa`] with precomputed SIMD Teddy nibble masks.
pub const fn compile_byte_dfa<const STATES: usize, const STRIDE: usize>(
    patterns: &[Pat],
) -> ByteDfa<STATES, STRIDE> {
    assert!(STRIDE.is_power_of_two(), "STRIDE must be a power of two (use byte_dfa_dims(patterns).stride)");
    let raw = build_byte_dfa_raw(patterns);
    assert!(raw.n_states == STATES, "STATES must equal byte_dfa_dims(patterns).states");
    assert!(raw.n_classes <= STRIDE, "STRIDE must be >= byte_dfa_dims(patterns).classes");

    let mut next = [[0u16; STRIDE]; STATES];
    let mut accept = [0u128; STATES];
    let mut s = 0;
    while s < STATES {
        accept[s] = raw.accept[s];
        let mut c = 0;
        while c < raw.n_classes {
            next[s][c] = raw.next[s][c];
            c += 1;
        }
        s += 1;
    }
    ByteDfa {
        class_map: raw.class_map,
        teddy_lo: raw.teddy_lo,
        teddy_hi: raw.teddy_hi,
        next,
        accept,
    }
}

/// Compact 8-bit-state variant of [`ByteDfa`] (`u8` states, power-of-2 `STRIDE` shift-OR indexing,
/// 16B/64B SIMD Teddy anchor skip, and `u64` accepting bitset — half the transition footprint
/// when `STATES <= 255` and `patterns.len() <= 64`).
#[derive(Clone, Copy, Debug)]
pub struct ByteDfa8<const STATES: usize, const STRIDE: usize> {
    class_map: [u8; 256],
    teddy_lo: [u8; 16],
    teddy_hi: [u8; 16],
    next: [[u8; STRIDE]; STATES],
    accept: [u64; STATES],
}

impl<const STATES: usize, const STRIDE: usize> ByteDfa8<STATES, STRIDE> {
    pub const START: u8 = 0;
    pub const CLASS_SHIFT: u32 = STRIDE.trailing_zeros();

    /// Out-of-range states transition to the absorbing `u8::MAX` and accept
    /// no patterns. The compact table has at most 255 states.
    #[inline(always)]
    pub fn step(&self, state: u8, b: u8) -> u8 {
        if usize::from(state) >= STATES {
            return u8::MAX;
        }
        let cls = usize::from(self.class_map[usize::from(b)]);
        self.next.as_flattened()[(usize::from(state) << Self::CLASS_SHIFT) | cls]
    }

    #[inline(always)]
    pub const fn accepts(&self, state: u8) -> u64 {
        if Cast::<u8, usize>::widen(state) >= STATES {
            return 0;
        }
        self.accept[Cast::<u8, usize>::widen(state)]
    }

    pub const fn byte_size(&self) -> usize {
        core::mem::size_of::<Self>()
    }

    /// Pure scalar streaming pass (reference baseline for differential testing against SIMD Teddy).
    #[inline]
    pub fn find_all_scalar(&self, haystack: &[u8], mut on_match: impl FnMut(u16, usize)) {
        let mut state = Self::START;
        let mut pos = 0usize;
        while pos < haystack.len() {
            state = self.step(state, haystack[pos]);
            let mut mask = self.accept[usize::from(state)];
            while mask != 0 {
                let pat = Cast::<u32, u16>::truncate(mask.trailing_zeros());
                on_match(pat, pos);
                mask &= mask - 1;
            }
            pos += 1;
        }
    }

    /// Streams through `haystack` with 64B/16B SIMD/NEON Teddy root-anchor skipping.
    #[inline]
    pub fn find_all(&self, haystack: &[u8], mut on_match: impl FnMut(u16, usize)) {
        let len = haystack.len();
        let lo_tbl = Simd::<u8, 16>::from_array(self.teddy_lo);
        let hi_tbl = Simd::<u8, 16>::from_array(self.teddy_hi);
        let mut state = Self::START;
        let mut pos = 0usize;
        while pos < len {
            if state == 0 && pos + 16 <= len {
                pos = teddy_skip_root(haystack, pos, lo_tbl, hi_tbl);
                if pos >= len {
                    break;
                }
            }
            state = self.step(state, haystack[pos]);
            let mut mask = self.accept[usize::from(state)];
            while mask != 0 {
                let pat = Cast::<u32, u16>::truncate(mask.trailing_zeros());
                on_match(pat, pos);
                mask &= mask - 1;
            }
            pos += 1;
        }
    }

    #[inline]
    pub fn matches_any(&self, haystack: &[u8]) -> bool {
        let len = haystack.len();
        let lo_tbl = Simd::<u8, 16>::from_array(self.teddy_lo);
        let hi_tbl = Simd::<u8, 16>::from_array(self.teddy_hi);
        let mut state = Self::START;
        let mut pos = 0usize;
        while pos < len {
            if state == 0 && pos + 16 <= len {
                pos = teddy_skip_root(haystack, pos, lo_tbl, hi_tbl);
                if pos >= len {
                    return false;
                }
            }
            state = self.step(state, haystack[pos]);
            if self.accept[usize::from(state)] != 0 {
                return true;
            }
            pos += 1;
        }
        false
    }
}

/// Compiles `patterns` (`<= 64` patterns, `<= 255` states) into a compact power-of-2 shift-stride
/// [`ByteDfa8`] with precomputed SIMD Teddy nibble masks.
pub const fn compile_byte_dfa8<const STATES: usize, const STRIDE: usize>(
    patterns: &[Pat],
) -> ByteDfa8<STATES, STRIDE> {
    assert!(STRIDE.is_power_of_two(), "STRIDE must be a power of two (use byte_dfa_dims(patterns).stride)");
    assert!(patterns.len() <= 64, "ByteDfa8 supports at most 64 patterns");
    assert!(STATES <= Cast::<u8, usize>::widen(u8::MAX), "ByteDfa8 supports at most 255 states");
    let raw = build_byte_dfa_raw(patterns);
    assert!(raw.n_states == STATES, "STATES must equal byte_dfa_dims(patterns).states");
    assert!(raw.n_classes <= STRIDE, "STRIDE must be >= byte_dfa_dims(patterns).classes");

    let mut next = [[0u8; STRIDE]; STATES];
    let mut accept = [0u64; STATES];
    let mut s = 0;
    while s < STATES {
        accept[s] = Cast::<u128, u64>::truncate(raw.accept[s]);
        let mut c = 0;
        while c < raw.n_classes {
            next[s][c] = Cast::<u16, u8>::truncate(raw.next[s][c]);
            c += 1;
        }
        s += 1;
    }
    ByteDfa8 {
        class_map: raw.class_map,
        teddy_lo: raw.teddy_lo,
        teddy_hi: raw.teddy_hi,
        next,
        accept,
    }
}

// ============================================================================
// Part 2: Equivalence-Class + Comb-Compressed Aho-Corasick `TokenDfa`
// ============================================================================

/// One fixed-symbol token pattern (length `1..=MAX_TOKEN_PAT_LEN`) for [`compile_token_dfa`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenPattern {
    pub syms: [u8; MAX_TOKEN_PAT_LEN],
    pub len: u8,
}

impl TokenPattern {
    pub const EMPTY: Self = Self { syms: [0; MAX_TOKEN_PAT_LEN], len: 0 };

    /// Constructs a [`TokenPattern`] from a non-empty symbol slice.
    pub const fn of(syms: &[u8]) -> Self {
        assert!(!syms.is_empty() && syms.len() <= MAX_TOKEN_PAT_LEN, "pattern length must be 1..=MAX_TOKEN_PAT_LEN");
        let mut out = Self::EMPTY;
        let mut i = 0;
        // Bounded: `syms.len() <= MAX_TOKEN_PAT_LEN`.
        while i < syms.len() {
            out.syms[i] = syms[i];
            i += 1;
        }
        out.len = Cast::<usize, u8>::truncate(syms.len());
        out
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.syms[..usize::from(self.len)]
    }
}

/// Exact compile-time dimensions returned by [`token_dfa_dims`] for sizing [`TokenDfa`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenDfaDims {
    pub classes: usize,
    pub states: usize,
    pub interior: usize,
    pub comb: usize,
}

/// Intermediate Aho-Corasick comb-compressed token DFA built at `const` time.
struct CompiledTokenDfa {
    class_map: [u8; 256],
    starter_start: u8,
    n_classes: usize,
    n_states: usize,
    n_interior: usize,
    comb_len: usize,
    root: [u16; MAX_TOKEN_CLASSES],
    base: [u16; MAX_TOKEN_STATES],
    check: [u16; MAX_COMB_SLOTS],
    next: [u16; MAX_COMB_SLOTS],
    fail: [u16; MAX_TOKEN_STATES],
    match_head: [u16; MAX_TOKEN_STATES],
    out_link: [u16; MAX_TOKEN_STATES],
    first_match: [u16; MAX_TOKEN_STATES],
    next_match: [u16; MAX_TOKEN_PATS],
}

/// Lookup helper on the raw trie edge CSR during `const fn` construction.
const fn csr_lookup(
    state: usize,
    sym_or_cls: usize,
    edge_start: &[usize; MAX_TOKEN_STATES],
    edge_len: &[usize; MAX_TOKEN_STATES],
    edge_key: &[usize; MAX_TOKEN_STATES],
    edge_dst: &[usize; MAX_TOKEN_STATES],
) -> usize {
    let start = edge_start[state];
    let end = start + edge_len[state];
    let mut e = start;
    // Bounded: degree of `state` (`<= MAX_TOKEN_STATES`).
    while e < end {
        if edge_key[e] == sym_or_cls {
            return edge_dst[e];
        }
        e += 1;
    }
    usize::MAX
}

const fn build_token_dfa_raw(patterns: &[TokenPattern], alphabet: usize) -> CompiledTokenDfa {
    assert!(alphabet > 0 && alphabet <= 256, "ALPHABET must be in 1..=256");
    assert!(patterns.len() <= MAX_TOKEN_PATS, "too many patterns for compile_token_dfa");

    // Step 1: Preserve insertion order in the flat edge table. Only search the
    // current node's children when inserting a symbol.
    let mut edge_src = [0usize; MAX_TOKEN_STATES];
    let mut edge_sym = [0usize; MAX_TOKEN_STATES];
    let mut edge_dst = [0usize; MAX_TOKEN_STATES];
    let mut node_first_edge = [usize::MAX; MAX_TOKEN_STATES];
    let mut edge_next_node = [usize::MAX; MAX_TOKEN_STATES];
    let mut n_edges = 0usize;
    let mut n_raw_nodes = 1usize;
    let mut sym_is_starter = [false; 256];
    let mut raw_first_match = [usize::MAX; MAX_TOKEN_STATES];
    let mut next_match = [usize::MAX; MAX_TOKEN_PATS];

    // Zero-extend input bytes once, without allocating a Cast call frame in
    // consteval for every symbol. All construction indices stay pointer-sized.
    let mut bytes = [0u8; core::mem::size_of::<usize>()];
    let mut p = 0;
    while p < patterns.len() {
        let pat = &patterns[p];
        bytes[0] = pat.len;
        let len = usize::from_le_bytes(bytes);
        assert!(len > 0 && len <= MAX_TOKEN_PAT_LEN, "invalid TokenPattern length");
        let mut node = 0usize;
        let mut k = 0;
        while k < len {
            bytes[0] = pat.syms[k];
            let sym = usize::from_le_bytes(bytes);
            assert!(sym < alphabet, "pattern symbol exceeds ALPHABET");
            if k == 0 {
                sym_is_starter[sym] = true;
            }

            let mut e = node_first_edge[node];
            while e != usize::MAX && edge_sym[e] != sym {
                e = edge_next_node[e];
            }
            if e == usize::MAX {
                assert!(n_raw_nodes < MAX_TOKEN_STATES, "TokenDfa exceeds MAX_TOKEN_STATES");
                e = n_edges;
                edge_src[e] = node;
                edge_sym[e] = sym;
                edge_dst[e] = n_raw_nodes;
                edge_next_node[e] = node_first_edge[node];
                node_first_edge[node] = e;
                n_edges += 1;
                n_raw_nodes += 1;
            }
            node = edge_dst[e];
            k += 1;
        }
        next_match[p] = raw_first_match[node];
        raw_first_match[node] = p;
        p += 1;
    }

    // Step 2: Partition states so `0` = root, `1..n_interior` = non-root interior states,
    // `n_interior..n_states` = leaf states (zero outgoing edges -> zero comb rows!).
    let mut old_to_new = [0usize; MAX_TOKEN_STATES];
    old_to_new[0] = 0;
    let mut next_id = 1usize;
    let mut u = 1;
    while u < n_raw_nodes {
        if node_first_edge[u] != usize::MAX {
            old_to_new[u] = next_id;
            next_id += 1;
        }
        u += 1;
    }
    let n_interior = next_id;
    let mut u = 1;
    while u < n_raw_nodes {
        if node_first_edge[u] == usize::MAX {
            old_to_new[u] = next_id;
            next_id += 1;
        }
        u += 1;
    }
    let n_states = next_id;
    assert!(n_states == n_raw_nodes, "partition covers every node");

    let mut first_match = [usize::MAX; MAX_TOKEN_STATES];
    let mut u = 0;
    while u < n_raw_nodes {
        first_match[old_to_new[u]] = raw_first_match[u];
        u += 1;
    }
    let mut e = 0;
    while e < n_edges {
        edge_src[e] = old_to_new[edge_src[e]];
        edge_dst[e] = old_to_new[edge_dst[e]];
        e += 1;
    }

    // Step 3: Equivalence-class compression on `0..alphabet`, ordered cleanly so:
    //   - class 0               = dead symbols (unused in every pattern)
    //   - 1..starter_start      = active non-starter symbols (`root[cls] == 0`)
    //   - starter_start..n_cls  = pattern-starting symbols (`root[cls] != 0`)
    // This lets `state == 0` reject dead AND non-starter symbols in 1 compare without touching
    // `root[]`, `base[]`, `check[]`, or `fail[]`.
    // Prepend in reverse order so the first edge is still the earliest inserted.
    let mut sym_edge_count = [0usize; 256];
    let mut sym_first_edge = [usize::MAX; 256];
    let mut edge_next_sym = [usize::MAX; MAX_TOKEN_STATES];
    let mut e = n_edges;
    while e > 0 {
        e -= 1;
        let s = edge_sym[e];
        edge_next_sym[e] = sym_first_edge[s];
        sym_first_edge[s] = e;
        sym_edge_count[s] += 1;
    }

    let mut class_map = [0usize; 256];
    let mut class_rep_sym = [0usize; MAX_TOKEN_CLASSES];
    let mut n_classes = 1usize; // class 0 = dead symbols

    // Two passes: pass 0 assigns active non-starter classes, pass 1 assigns starter classes.
    let mut starter_start = 1usize;
    let mut pass = 0usize;
    while pass < 2 {
        let want_starter = pass == 1;
        if want_starter {
            // Class zero is reserved. Never wrap the first starter back to it.
            assert!(n_classes < MAX_TOKEN_CLASSES, "too many symbol equivalence classes");
            starter_start = n_classes;
        }
        let mut s = 0;
        while s < alphabet {
            if sym_first_edge[s] == usize::MAX || sym_is_starter[s] != want_starter {
                s += 1;
                continue;
            }
            let deg_s = sym_edge_count[s];
            let first_s = sym_first_edge[s];
            let mut c = if want_starter { starter_start } else { 1 };
            while c < n_classes {
                let rep = class_rep_sym[c];
                let first_rep = sym_first_edge[rep];
                if sym_edge_count[rep] == deg_s
                    && edge_src[first_s] == edge_src[first_rep]
                    && edge_dst[first_s] == edge_dst[first_rep]
                {
                    if deg_s == 1 {
                        break;
                    }
                    // The first pair already matches. Compare the remaining
                    // edges as sets, independent of insertion order.
                    let mut e1 = edge_next_sym[first_s];
                    while e1 != usize::MAX {
                        let mut e2 = edge_next_sym[first_rep];
                        while e2 != usize::MAX
                            && (edge_src[e2] != edge_src[e1] || edge_dst[e2] != edge_dst[e1])
                        {
                            e2 = edge_next_sym[e2];
                        }
                        if e2 == usize::MAX {
                            break;
                        }
                        e1 = edge_next_sym[e1];
                    }
                    if e1 == usize::MAX {
                        break;
                    }
                }
                c += 1;
            }

            if c == n_classes {
                assert!(n_classes < MAX_TOKEN_CLASSES, "too many symbol equivalence classes");
                class_rep_sym[c] = s;
                n_classes += 1;
            }
            class_map[s] = c;
            s += 1;
        }
        pass += 1;
    }

    // Build CSR of deduplicated `(state, class) -> dst` edges over interior states `0..n_interior`.
    let mut csr_len = [0usize; MAX_TOKEN_STATES];
    let mut e = 0;
    while e < n_edges {
        let sym = edge_sym[e];
        let cls = class_map[sym];
        if class_rep_sym[cls] == sym {
            csr_len[edge_src[e]] += 1;
        }
        e += 1;
    }
    let mut csr_start = [0usize; MAX_TOKEN_STATES];
    let mut total_csr = 0usize;
    let mut st = 0;
    while st < n_interior {
        csr_start[st] = total_csr;
        total_csr += csr_len[st];
        st += 1;
    }
    let mut csr_fill = [0usize; MAX_TOKEN_STATES];
    let mut csr_cls = [0usize; MAX_TOKEN_STATES];
    let mut csr_dst = [0usize; MAX_TOKEN_STATES];
    let mut e = 0;
    while e < n_edges {
        let sym = edge_sym[e];
        let cls = class_map[sym];
        if class_rep_sym[cls] == sym {
            let src = edge_src[e];
            let pos = csr_start[src] + csr_fill[src];
            csr_cls[pos] = cls;
            csr_dst[pos] = edge_dst[e];
            csr_fill[src] += 1;
        }
        e += 1;
    }

    // Step 4: Direct root transition table `root[cls]` (0 = back to root on miss).
    let mut root = [0usize; MAX_TOKEN_CLASSES];
    let mut e = csr_start[0];
    let root_end = e + csr_len[0];
    while e < root_end {
        root[csr_cls[e]] = csr_dst[e];
        e += 1;
    }

    // Step 5: Aho-Corasick BFS for `fail[state]` and dictionary suffix links `out_link[state]`.
    let mut fail = [0usize; MAX_TOKEN_STATES];
    let mut out_link = [0usize; MAX_TOKEN_STATES];
    let mut queue = [0usize; MAX_TOKEN_STATES];
    let mut q_head = 0usize;
    let mut q_tail = 0usize;

    let mut e = csr_start[0];
    while e < root_end {
        let child = csr_dst[e];
        fail[child] = 0;
        out_link[child] = 0;
        queue[q_tail] = child;
        q_tail += 1;
        e += 1;
    }

    while q_head < q_tail {
        let u = queue[q_head];
        q_head += 1;
        if u >= n_interior {
            continue;
        }
        let mut e = csr_start[u];
        let end = e + csr_len[u];
        while e < end {
            let cls = csr_cls[e];
            let v = csr_dst[e];

            let mut f = fail[u];
            let mut target = usize::MAX;
            while f != 0 {
                if f < n_interior {
                    let hit = csr_lookup(f, cls, &csr_start, &csr_len, &csr_cls, &csr_dst);
                    if hit != usize::MAX {
                        target = hit;
                        break;
                    }
                }
                f = fail[f];
            }
            if target == usize::MAX {
                target = root[cls];
            }
            fail[v] = target;
            out_link[v] = if first_match[target] != usize::MAX {
                target
            } else {
                out_link[target]
            };

            queue[q_tail] = v;
            q_tail += 1;
            e += 1;
        }
    }

    // Step 6: Tarjan-Yao First-Fit Decreasing comb packing for non-root interior states `1..n_interior`.
    let mut order = [0usize; MAX_TOKEN_STATES];
    let n_pack = if n_interior > 1 { n_interior - 1 } else { 0 };
    let mut idx = 0;
    while idx < n_pack {
        order[idx] = idx + 1;
        idx += 1;
    }
    let mut i = 1;
    while i < n_pack {
        let key = order[i];
        let key_deg = csr_len[key];
        let mut j = i;
        while j > 0 && csr_len[order[j - 1]] < key_deg {
            order[j] = order[j - 1];
            j -= 1;
        }
        order[j] = key;
        i += 1;
    }

    let mut base = [0usize; MAX_TOKEN_STATES];
    let mut check = [usize::MAX; MAX_COMB_SLOTS];
    let mut next = [0usize; MAX_COMB_SLOTS];
    let mut max_base = 0usize;

    let mut idx = 0;
    while idx < n_pack {
        let st = order[idx];
        let start = csr_start[st];
        let end = start + csr_len[st];

        let mut b = 0usize;
        loop {
            assert!(b + n_classes <= MAX_COMB_SLOTS, "comb table exceeded MAX_COMB_SLOTS");
            let mut fits = true;
            let mut e = start;
            while e < end {
                if check[b + csr_cls[e]] != usize::MAX {
                    fits = false;
                    break;
                }
                e += 1;
            }
            if fits {
                base[st] = b;
                if b > max_base {
                    max_base = b;
                }
                let mut e = start;
                while e < end {
                    let slot = b + csr_cls[e];
                    check[slot] = st;
                    next[slot] = csr_dst[e];
                    e += 1;
                }
                break;
            }
            b += 1;
        }
        idx += 1;
    }

    let comb_len = if n_pack == 0 { 1 } else { max_base + n_classes };

    // Narrow only live entries. Unused slots and absent matches keep their
    // compact sentinels, so usize::MAX never needs to be converted.
    let mut out = CompiledTokenDfa {
        class_map: [0; 256],
        starter_start: Cast::<usize, u8>::truncate(starter_start),
        n_classes,
        n_states,
        n_interior,
        comb_len,
        root: [0; MAX_TOKEN_CLASSES],
        base: [0; MAX_TOKEN_STATES],
        check: [DEAD_STATE; MAX_COMB_SLOTS],
        next: [0; MAX_COMB_SLOTS],
        fail: [0; MAX_TOKEN_STATES],
        match_head: [0; MAX_TOKEN_STATES],
        out_link: [0; MAX_TOKEN_STATES],
        first_match: [NO_MATCH; MAX_TOKEN_STATES],
        next_match: [NO_MATCH; MAX_TOKEN_PATS],
    };
    let mut s = 0;
    while s < alphabet {
        out.class_map[s] = Cast::<usize, u8>::truncate(class_map[s]);
        s += 1;
    }
    let mut c = starter_start;
    while c < n_classes {
        out.root[c] = Cast::<usize, u16>::truncate(root[c]);
        c += 1;
    }
    let mut st = 1;
    while st < n_states {
        if st < n_interior {
            out.base[st] = Cast::<usize, u16>::truncate(base[st]);
        }
        out.fail[st] = Cast::<usize, u16>::truncate(fail[st]);
        out.out_link[st] = Cast::<usize, u16>::truncate(out_link[st]);
        if first_match[st] != usize::MAX {
            out.first_match[st] = Cast::<usize, u16>::truncate(first_match[st]);
            out.match_head[st] = Cast::<usize, u16>::truncate(st);
        } else {
            out.match_head[st] = out.out_link[st];
        }
        st += 1;
    }
    let mut slot = 0;
    while slot < comb_len {
        if check[slot] != usize::MAX {
            out.check[slot] = Cast::<usize, u16>::truncate(check[slot]);
            out.next[slot] = Cast::<usize, u16>::truncate(next[slot]);
        }
        slot += 1;
    }
    let mut p = 0;
    while p < patterns.len() {
        if next_match[p] != usize::MAX {
            out.next_match[p] = Cast::<usize, u16>::truncate(next_match[p]);
        }
        p += 1;
    }
    out
}

/// Computes exact compile-time dimensions for [`compile_token_dfa`].
pub const fn token_dfa_dims<const ALPHABET: usize>(patterns: &[TokenPattern]) -> TokenDfaDims {
    let raw = build_token_dfa_raw(patterns, ALPHABET);
    TokenDfaDims {
        classes: raw.n_classes,
        states: raw.n_states,
        interior: raw.n_interior,
        comb: raw.comb_len,
    }
}

/// L1-cache-resident equivalence-class + Tarjan-Yao comb-compressed Aho-Corasick DFA-DAG
/// over a `u8` symbol alphabet (`0..ALPHABET`).
///
/// Tracks an entire multi-pattern automaton in a single `u16` state register (`0` = start).
#[derive(Clone, Copy, Debug)]
pub struct TokenDfa<
    const ALPHABET: usize,
    const CLASSES: usize,
    const STATES: usize,
    const INTERIOR: usize,
    const COMB: usize,
    const PATS: usize,
> {
    class_map: [u8; ALPHABET],
    starter_start: u8,
    root: [u16; CLASSES],
    base: [u16; INTERIOR],
    check: [u16; COMB],
    next: [u16; COMB],
    fail: [u16; STATES],
    match_head: [u16; STATES],
    out_link: [u16; STATES],
    first_match: [u16; STATES],
    next_match: [u16; PATS],
}

impl<
    const ALPHABET: usize,
    const CLASSES: usize,
    const STATES: usize,
    const INTERIOR: usize,
    const COMB: usize,
    const PATS: usize,
> TokenDfa<ALPHABET, CLASSES, STATES, INTERIOR, COMB, PATS>
{
    /// Start state (`0`).
    pub const START: u16 = 0;

    /// Total static byte footprint of this DFA table (`<= 16 KB` L1 budget).
    pub const fn byte_size(&self) -> usize {
        core::mem::size_of::<Self>()
    }

    /// Equivalence class (`0` = dead/unreferenced symbol, `1..starter_start` = non-starter active
    /// symbol, `starter_start..CLASSES` = pattern-starting symbol).
    #[inline(always)]
    pub const fn class(&self, sym: u8) -> u8 {
        let sym = Cast::<u8, usize>::widen(sym);
        if sym < ALPHABET {
            self.class_map[sym]
        } else {
            0
        }
    }

    /// Direct O(1) root transition for `sym`: returns `0` with **zero** `root[]`/`base[]`/`check[]`
    /// table loads for all dead and non-starter symbols (`cls < starter_start`).
    #[inline(always)]
    pub const fn root_of_sym(&self, sym: u8) -> u16 {
        let cls = Cast::<u8, usize>::widen(self.class(sym));
        if cls < Cast::<u8, usize>::widen(self.starter_start) {
            0
        } else {
            self.root[cls]
        }
    }

    /// Advances the automaton by one symbol `sym` from `state` in O(1) amortized time.
    /// Out-of-range states transition to the absorbing [`DEAD_STATE`] and
    /// have no matches, so `for_each_match` invokes no callbacks for them.
    ///
    /// Fast-paths `(state | cls) == 0` and `state == 0 && cls < starter_start` so 90%+ dead/root
    /// tokens perform **zero** `root[]`/`base[]`/`check[]`/`fail[]` table loads.
    #[inline(always)]
    pub fn step(&self, mut state: u16, sym: u8) -> u16 {
        if usize::from(state) >= STATES {
            return DEAD_STATE;
        }
        let cls = usize::from(self.class(sym));
        if (usize::from(state) | cls) == 0 {
            return 0;
        }
        if cls == 0 {
            return 0;
        }
        if state == 0 {
            return if cls < usize::from(self.starter_start) { 0 } else { self.root[cls] };
        }
        // Bounded: each fallback strictly reduces state depth until reaching root `0`.
        loop {
            if usize::from(state) < INTERIOR {
                let slot = usize::from(self.base[usize::from(state)]) + cls;
                if self.check[slot] == state {
                    return self.next[slot];
                }
            }
            state = self.fail[usize::from(state)];
            if state == 0 {
                return if cls < usize::from(self.starter_start) { 0 } else { self.root[cls] };
            }
        }
    }

    /// Returns `true` iff at least one pattern ends at `state` (or a suffix of `state`).
    #[inline(always)]
    pub const fn has_match(&self, state: u16) -> bool {
        let state = Cast::<u16, usize>::widen(state);
        state < STATES && self.match_head[state] != 0
    }

    /// Invokes `on_match(pattern_id)` for every pattern ending at `state`, longest suffix first.
    #[inline(always)]
    pub fn for_each_match(&self, state: u16, mut on_match: impl FnMut(u16)) {
        if usize::from(state) >= STATES {
            return;
        }
        let mut m_state = self.match_head[usize::from(state)];
        // Bounded: dictionary suffix chain strictly decreases depth toward `0`.
        while m_state != 0 {
            let mut pat = self.first_match[usize::from(m_state)];
            while pat != NO_MATCH {
                on_match(pat);
                pat = self.next_match[usize::from(pat)];
            }
            m_state = self.out_link[usize::from(m_state)];
        }
    }

    /// Streams over `syms`, invoking `on_match(pattern_id, end_index)` for every match.
    #[inline]
    pub fn scan(&self, syms: &[u8], mut on_match: impl FnMut(u16, usize)) {
        let mut state = Self::START;
        let mut i = 0usize;
        // Bounded: one iteration per input symbol.
        while i < syms.len() {
            state = self.step(state, syms[i]);
            if self.has_match(state) {
                self.for_each_match(state, |pat| on_match(pat, i));
            }
            i += 1;
        }
    }
}

/// Compiles `patterns` over `0..ALPHABET` at `const` time into an L1-resident [`TokenDfa`].
pub const fn compile_token_dfa<
    const ALPHABET: usize,
    const CLASSES: usize,
    const STATES: usize,
    const INTERIOR: usize,
    const COMB: usize,
    const PATS: usize,
>(
    patterns: &[TokenPattern],
) -> TokenDfa<ALPHABET, CLASSES, STATES, INTERIOR, COMB, PATS> {
    assert!(patterns.len() == PATS, "PATS must equal patterns.len()");
    let raw = build_token_dfa_raw(patterns, ALPHABET);
    assert!(raw.n_classes == CLASSES, "CLASSES must equal token_dfa_dims(patterns).classes");
    assert!(raw.n_states == STATES, "STATES must equal token_dfa_dims(patterns).states");
    assert!(raw.n_interior == INTERIOR, "INTERIOR must equal token_dfa_dims(patterns).interior");
    assert!(raw.comb_len == COMB, "COMB must equal token_dfa_dims(patterns).comb");

    let mut class_map = [0u8; ALPHABET];
    let mut i = 0;
    while i < ALPHABET {
        class_map[i] = raw.class_map[i];
        i += 1;
    }

    let mut root = [0u16; CLASSES];
    let mut c = 0;
    while c < CLASSES {
        root[c] = raw.root[c];
        c += 1;
    }

    let mut base = [0u16; INTERIOR];
    let mut s = 0;
    while s < INTERIOR {
        base[s] = raw.base[s];
        s += 1;
    }

    let mut check = [DEAD_STATE; COMB];
    let mut next = [0u16; COMB];
    let mut k = 0;
    while k < COMB {
        check[k] = raw.check[k];
        next[k] = raw.next[k];
        k += 1;
    }

    let mut fail = [0u16; STATES];
    let mut match_head = [0u16; STATES];
    let mut out_link = [0u16; STATES];
    let mut first_match = [NO_MATCH; STATES];
    let mut s = 0;
    while s < STATES {
        fail[s] = raw.fail[s];
        match_head[s] = raw.match_head[s];
        out_link[s] = raw.out_link[s];
        first_match[s] = raw.first_match[s];
        s += 1;
    }

    let mut next_match = [NO_MATCH; PATS];
    let mut p = 0;
    while p < PATS {
        next_match[p] = raw.next_match[p];
        p += 1;
    }

    TokenDfa {
        class_map,
        starter_start: raw.starter_start,
        root,
        base,
        check,
        next,
        fail,
        match_head,
        out_link,
        first_match,
        next_match,
    }
}

#[cfg(test)]
mod tests {
    extern crate alloc;

    use alloc::vec::Vec;

    use super::{
        ByteDfa, ByteDfa8, ByteDfaDims, DEAD_STATE, NO_MATCH, Pat, TokenDfa, TokenDfaDims, TokenPattern,
        byte_dfa_dims, compile_byte_dfa, compile_byte_dfa8, compile_token_dfa, token_dfa_dims,
    };

    const BYTE_PATS: &[Pat] = &[
        Pat::lit(b"panic!"),
        Pat::lit(b"todo!"),
        Pat::seq(&[Pat::lit(b"0x"), Pat::any_of(b"0123456789abcdefABCDEF"), Pat::range(b'0', b'9')]),
        Pat::alt(&[Pat::lit(b"KiB"), Pat::lit(b"MiB"), Pat::lit(b"GiB")]),
        Pat::seq(&[Pat::alt(&[Pat::lit(b"Vec"), Pat::lit(b"Box")]), Pat::lit(b"::new(")]),
    ];
    const BYTE_DIMS: ByteDfaDims = byte_dfa_dims(BYTE_PATS);
    const BYTE_STATES: usize = BYTE_DIMS.states;
    const BYTE_STRIDE: usize = BYTE_DIMS.stride;
    static BYTE_DFA: ByteDfa<BYTE_STATES, BYTE_STRIDE> = compile_byte_dfa(BYTE_PATS);
    static BYTE_DFA8: ByteDfa8<BYTE_STATES, BYTE_STRIDE> = compile_byte_dfa8(BYTE_PATS);

    const HIGH_BYTE_PATS: &[Pat] = &[
        Pat::lit(&[0xFF, 0x80, 0xAB]),
        Pat::lit(b"END"),
    ];
    const HB_DIMS: ByteDfaDims = byte_dfa_dims(HIGH_BYTE_PATS);
    const HB_STATES: usize = HB_DIMS.states;
    const HB_STRIDE: usize = HB_DIMS.stride;
    static HB_DFA: ByteDfa<HB_STATES, HB_STRIDE> = compile_byte_dfa(HIGH_BYTE_PATS);

    /// Naive recursive oracle matching `pat` ending at `end` in `haystack`.
    fn pat_matches_at_end(pat: &Pat, haystack: &[u8], end: usize) -> bool {
        fn match_from(pat: &Pat, haystack: &[u8], pos: usize, out_ends: &mut Vec<usize>) {
            match *pat {
                Pat::Lit(lit) => {
                    if haystack.get(pos..pos + lit.len()) == Some(lit) {
                        out_ends.push(pos + lit.len());
                    }
                }
                Pat::AnyOf(bytes) => {
                    if let Some(&b) = haystack.get(pos) {
                        if bytes.contains(&b) {
                            out_ends.push(pos + 1);
                        }
                    }
                }
                Pat::ByteRange(lo, hi) => {
                    if let Some(&b) = haystack.get(pos) {
                        if (lo..=hi).contains(&b) {
                            out_ends.push(pos + 1);
                        }
                    }
                }
                Pat::Seq(parts) => {
                    let mut cur = Vec::new();
                    cur.push(pos);
                    for part in parts {
                        let mut next = Vec::new();
                        for &p in &cur {
                            match_from(part, haystack, p, &mut next);
                        }
                        next.sort_unstable();
                        next.dedup();
                        cur = next;
                        if cur.is_empty() {
                            break;
                        }
                    }
                    out_ends.extend(cur);
                }
                Pat::Alt(branches) => {
                    for br in branches {
                        match_from(br, haystack, pos, out_ends);
                    }
                }
            }
        }
        for start in 0..=end {
            let mut ends = Vec::new();
            match_from(pat, haystack, start, &mut ends);
            if ends.contains(&(end + 1)) {
                return true;
            }
        }
        false
    }

    fn naive_byte_matches(patterns: &[Pat], haystack: &[u8]) -> Vec<(u16, usize)> {
        let mut out = Vec::new();
        for pos in 0..haystack.len() {
            for (p, pat) in (0u16..).zip(patterns) {
                if pat_matches_at_end(pat, haystack, pos) {
                    out.push((p, pos));
                }
            }
        }
        out.sort_unstable();
        out
    }

    #[test]
    fn byte_dfa_combinators_shift_stride_teddy_and_l1_budget() {
        assert!(BYTE_STRIDE.is_power_of_two(), "stride must be power of two");
        assert!(BYTE_DFA.byte_size() <= 16_384, "ByteDfa size {} exceeds 16 KB L1 budget", BYTE_DFA.byte_size());
        assert!(BYTE_DFA8.byte_size() < BYTE_DFA.byte_size(), "ByteDfa8 must be smaller than ByteDfa");
        assert!(BYTE_DIMS.classes < 64, "equivalence classes {} should compress 256-byte alphabet", BYTE_DIMS.classes);

        // Long sparse haystack crossing 64B + 16B Teddy boundaries at exact offsets.
        let mut sample = Vec::new();
        sample.extend_from_slice(&[b' '; 71]);
        sample.extend_from_slice(b"Vec::new()");
        sample.extend_from_slice(&[b'.'; 64]);
        sample.extend_from_slice(b"Box::new(0xA9)");
        sample.extend_from_slice(&[b'_'; 19]);
        sample.extend_from_slice(b"panic!(\"KiB MiB GiB todo!\")");
        sample.extend_from_slice(&[b'\n'; 33]);

        let want = naive_byte_matches(BYTE_PATS, &sample);

        let mut got = Vec::new();
        BYTE_DFA.find_all(&sample, |p, pos| got.push((p, pos)));
        got.sort_unstable();
        assert_eq!(got, want);

        let mut got_scalar = Vec::new();
        BYTE_DFA.find_all_scalar(&sample, |p, pos| got_scalar.push((p, pos)));
        got_scalar.sort_unstable();
        assert_eq!(got_scalar, want);

        let mut got8 = Vec::new();
        BYTE_DFA8.find_all(&sample, |p, pos| got8.push((p, pos)));
        got8.sort_unstable();
        assert_eq!(got8, want);

        assert!(BYTE_DFA.matches_any(&sample));
        assert!(BYTE_DFA8.matches_any(&sample));
        assert!(!BYTE_DFA.matches_any(&[b' '; 256]));
        assert!(!BYTE_DFA8.matches_any(&[b' '; 256]));
    }

    #[test]
    fn teddy_handles_non_ascii_high_bytes_with_zero_false_negatives() {
        let mut buf = Vec::new();
        buf.extend_from_slice(&[0x7F; 65]);
        buf.extend_from_slice(&[0xFF, 0x80, 0xAB]);
        buf.extend_from_slice(&[0x00; 17]);
        buf.extend_from_slice(b"END");

        let mut simd_out = Vec::new();
        HB_DFA.find_all(&buf, |p, pos| simd_out.push((p, pos)));
        let mut scalar_out = Vec::new();
        HB_DFA.find_all_scalar(&buf, |p, pos| scalar_out.push((p, pos)));
        assert_eq!(simd_out, scalar_out);
        assert_eq!(simd_out, [(0, 67), (1, 87)]);
    }

    const OVERLAP_PATS: [TokenPattern; 8] = [
        TokenPattern::of(&[0, 1]),
        TokenPattern::of(&[0, 0, 1]),
        TokenPattern::of(&[0, 1, 2]),
        TokenPattern::of(&[1, 0]),
        TokenPattern::of(&[2]),
        TokenPattern::of(&[0, 1]),
        TokenPattern::of(&[3, 3, 3]),
        TokenPattern::of(&[0, 1, 2, 0, 1, 2, 0, 1]),
    ];
    const OVERLAP_DIMS: TokenDfaDims = token_dfa_dims::<8>(&OVERLAP_PATS);
    const OVERLAP_CLASSES: usize = OVERLAP_DIMS.classes;
    const OVERLAP_STATES: usize = OVERLAP_DIMS.states;
    const OVERLAP_INTERIOR: usize = OVERLAP_DIMS.interior;
    const OVERLAP_COMB: usize = OVERLAP_DIMS.comb;
    static OVERLAP_DFA: TokenDfa<8, OVERLAP_CLASSES, OVERLAP_STATES, OVERLAP_INTERIOR, OVERLAP_COMB, 8> =
        compile_token_dfa(&OVERLAP_PATS);

    fn naive_token_matches(patterns: &[TokenPattern], syms: &[u8]) -> Vec<(u16, usize, usize)> {
        let mut out = Vec::new();
        for (row, pat) in (0u16..).zip(patterns) {
            let p = pat.as_slice();
            for start in 0..syms.len() {
                if syms[start..].starts_with(p) {
                    out.push((row, start, start + p.len() - 1));
                }
            }
        }
        out.sort_unstable();
        out
    }

    #[test]
    fn token_dfa_preserves_packed_layout() {
        // Equal-degree rows keep insertion order. The duplicate prepends to the match list.
        const DFA: TokenDfa<4, 4, 6, 4, 5, 5> = compile_token_dfa(&[
            TokenPattern::of(&[2, 1]),
            TokenPattern::of(&[0, 1]),
            TokenPattern::of(&[2]),
            TokenPattern::of(&[2, 1]),
            TokenPattern::of(&[0, 1, 2]),
        ]);
        assert_eq!(DFA.class_map, [2, 1, 3, 0]);
        assert_eq!(DFA.starter_start, 2);
        assert_eq!(DFA.root, [0, 0, 2, 1]);
        assert_eq!(DFA.base, [0, 0, 1, 0]);
        assert_eq!(DFA.check, [DEAD_STATE, 1, 2, 3, DEAD_STATE]);
        assert_eq!(DFA.next, [0, 4, 3, 5, 0]);
        assert_eq!(DFA.fail, [0, 0, 0, 0, 0, 1]);
        assert_eq!(DFA.out_link, [0, 0, 0, 0, 0, 1]);
        assert_eq!(DFA.match_head, [0, 1, 0, 3, 4, 5]);
        assert_eq!(DFA.first_match, [NO_MATCH, 2, NO_MATCH, 1, 3, 4]);
        assert_eq!(DFA.next_match, [NO_MATCH, NO_MATCH, NO_MATCH, 0, NO_MATCH]);
    }

    #[test]
    fn token_dfa_merges_unused_symbols_and_fits_l1() {
        assert!(OVERLAP_DFA.byte_size() <= 16_384);
        assert_eq!(OVERLAP_DFA.class(4), 0);
        assert_eq!(OVERLAP_DFA.class(5), 0);
        assert_eq!(OVERLAP_DFA.class(6), 0);
        assert_eq!(OVERLAP_DFA.class(7), 0);
        assert_eq!(OVERLAP_CLASSES, 5); // dead + {0, 1, 2, 3}
        // State 0 + dead symbol fast path returns 0 cleanly.
        assert_eq!(OVERLAP_DFA.step(0, 4), 0);
        assert_eq!(OVERLAP_DFA.root_of_sym(4), 0);
    }

    #[test]
    fn sim_token_dfa_equals_naive_oracle() {
        use blaze_sim::{Broke, Config, Tape};

        blaze_sim::check(Config::cases(500), |tape: &Tape| {
            let syms: Vec<u8> = tape.vec(0..=48, "symbols", |t| t.int_in(0u8..=7, "sym"));
            let want = naive_token_matches(&OVERLAP_PATS, &syms);
            let mut got = Vec::new();
            OVERLAP_DFA.scan(&syms, |pat, end| {
                let len = usize::from(OVERLAP_PATS[usize::from(pat)].len);
                got.push((pat, end + 1 - len, end));
            });
            got.sort_unstable();
            if got != want {
                return Err(Broke::Oracle(alloc::format!(
                    "TokenDfa mismatch on {syms:?}: want={want:?} got={got:?}"
                )));
            }
            Ok(())
        });
    }

    #[test]
    fn sim_byte_dfa_teddy_equals_scalar_and_naive_oracle() {
        use blaze_sim::{Broke, Config, Tape};

        // Mix pattern chars, background ASCII, and high bytes (0x80, 0xFF) across lengths
        // crossing 16B and 64B Teddy boundaries.
        const ALPHABET: &[u8] = b"panic!todo0xA9KMGibVecBox:new(_  ....\x80\xFF";
        blaze_sim::check(Config::cases(400), |tape: &Tape| {
            let bytes: Vec<u8> = tape.vec(0..=160, "idxs", |t| ALPHABET[t.index(ALPHABET.len(), "idx")]);
            let mut scalar = Vec::new();
            BYTE_DFA.find_all_scalar(&bytes, |p, pos| scalar.push((p, pos)));
            scalar.sort_unstable();

            let mut teddy = Vec::new();
            BYTE_DFA.find_all(&bytes, |p, pos| teddy.push((p, pos)));
            teddy.sort_unstable();
            if teddy != scalar {
                return Err(Broke::Oracle(alloc::format!(
                    "ByteDfa Teddy mismatch vs scalar (len={}): scalar={scalar:?} teddy={teddy:?}",
                    bytes.len()
                )));
            }

            let mut teddy8 = Vec::new();
            BYTE_DFA8.find_all(&bytes, |p, pos| teddy8.push((p, pos)));
            teddy8.sort_unstable();
            if teddy8 != scalar {
                return Err(Broke::Oracle(alloc::format!(
                    "ByteDfa8 Teddy mismatch vs scalar (len={}): scalar={scalar:?} teddy8={teddy8:?}",
                    bytes.len()
                )));
            }

            if bytes.len() <= 48 {
                let want = naive_byte_matches(BYTE_PATS, &bytes);
                if teddy != want {
                    return Err(Broke::Oracle(alloc::format!(
                        "ByteDfa mismatch vs naive: want={want:?} teddy={teddy:?}"
                    )));
                }
            }
            Ok(())
        });
    }
}
