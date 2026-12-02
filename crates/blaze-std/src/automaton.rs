//! Zero-alloc, `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO `const fn` Multi-Pattern
//! Automaton Compiler (`bstd::automaton`).
//!
//! Compiles composable pattern sets at compile time into flat, L1-cache-resident deterministic
//! finite automata (`<= 16 KB` for typical rule sets) with zero heap allocations and zero
//! runtime construction cost:
//!
//! - **Composable byte/regex-subset patterns ([`Pat`], [`compile_byte_dfa`], [`ByteDfa`],
//!   [`ByteDfa8`])**: Glushkov NFA -> subset-constructed DFA with **256-byte equivalence-class
//!   compression** (`class_map: [u8; 256]`) and accepting pattern bitsets (`u128` / `u64`).
//!   Supports [`Pat::Lit`], [`Pat::Seq`], [`Pat::Alt`], [`Pat::AnyOf`], and [`Pat::ByteRange`].
//! - **Multi-pattern token/symbol streams ([`TokenPattern`], [`compile_token_dfa`],
//!   [`TokenDfa`])**: Aho-Corasick DFA-DAG with **symbol equivalence-class compression**,
//!   **interior/leaf state partitioning** (accepting leaf states allocate zero transition rows),
//!   and **Tarjan-Yao First-Fit Decreasing row-displacement (comb) packing** (`base`/`check`/`next`
//!   plus direct O(1) `root` lookup). Compresses sparse multi-pattern token tables by >15x so
//!   100+ token sequence rules stay inside a few kilobytes of L1 cache with a single `u16` state.

#![forbid(unsafe_code)]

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
}

/// 256-bit byte membership set stored as 4 `u64` words.
#[derive(Clone, Copy)]
struct ByteSet {
    words: [u64; 4],
}

impl ByteSet {
    const EMPTY: Self = Self { words: [0; 4] };

    const fn insert(&mut self, b: u8) {
        self.words[(b >> 6) as usize] |= 1u64 << (b & 63);
    }

    const fn contains(&self, b: u8) -> bool {
        (self.words[(b >> 6) as usize] & (1u64 << (b & 63))) != 0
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
            let p = m.trailing_zeros() as usize;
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
                let mut b = lo as usize;
                // Bounded: at most 256 iterations.
                while b <= hi as usize {
                    set.insert(b as u8);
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
    const fn pos_mask_for_byte(&self, b: u8) -> u128 {
        let mut mask = 0u128;
        let mut i = 0;
        // Bounded: `n_pos <= 128`.
        while i < self.n_pos {
            if self.pos_bytes[i].contains(b) {
                mask |= 1u128 << i;
            }
            i += 1;
        }
        mask
    }
}

/// Intermediate subset-constructed byte DFA with final equivalence-class compression.
struct CompiledByteDfa {
    class_map: [u8; 256],
    n_classes: usize,
    n_states: usize,
    next: [[u16; 256]; MAX_BYTE_DFA_STATES],
    accept: [u128; MAX_BYTE_DFA_STATES],
}

const fn build_byte_dfa_raw(patterns: &[Pat]) -> CompiledByteDfa {
    let nfa = GlushkovNfa::build(patterns);

    // Phase 1: pre-partition the 256 byte alphabet by identical Glushkov position masks.
    // Class 0 is reserved for the dead/background byte class (mask == 0) if any byte has mask 0.
    let mut pre_map = [0u8; 256];
    let mut pre_masks = [0u128; 256];
    let mut n_pre = 0usize;

    // Seed class 0 with mask 0 so background bytes always land in class 0.
    let mut any_dead = false;
    let mut b = 0usize;
    while b < 256 {
        if nfa.pos_mask_for_byte(b as u8) == 0 {
            any_dead = true;
            break;
        }
        b += 1;
    }
    if any_dead {
        pre_masks[0] = 0;
        n_pre = 1;
    }

    let mut b = 0usize;
    // Bounded: 256 bytes.
    while b < 256 {
        let m = nfa.pos_mask_for_byte(b as u8);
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
            pre_map[b] = found as u8;
        } else {
            pre_masks[n_pre] = m;
            pre_map[b] = n_pre as u8;
            n_pre += 1;
        }
        b += 1;
    }

    // Phase 2: subset construction over pre-classes (unanchored streaming: root_first is
    // always active so matches may start at any byte offset).
    let mut state_sets = [0u128; MAX_BYTE_DFA_STATES];
    let mut raw_next = [[0u16; 256]; MAX_BYTE_DFA_STATES];
    let mut accept = [0u128; MAX_BYTE_DFA_STATES];
    let mut n_states = 1usize; // state 0 = empty active set (start state)
    state_sets[0] = 0;

    let mut s = 0usize;
    // Bounded: `n_states <= MAX_BYTE_DFA_STATES`.
    while s < n_states {
        let cur_set = state_sets[s];
        // Compute union of follow sets for all currently active positions.
        let mut follow_union = nfa.root_first;
        let mut m = cur_set;
        while m != 0 {
            let p = m.trailing_zeros() as usize;
            follow_union |= nfa.follow[p];
            m &= m - 1;
        }

        // Compute accepting pattern bitset for state `s`.
        let mut acc = 0u128;
        let mut pat = 0;
        while pat < nfa.n_pats {
            if (cur_set & nfa.pat_last[pat]) != 0 {
                acc |= 1u128 << pat;
            }
            pat += 1;
        }
        accept[s] = acc;

        // Advance along each pre-class.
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
                n_states += 1;
            }
            raw_next[s][c] = dst_id as u16;
            c += 1;
        }
        s += 1;
    }

    // Phase 3: final equivalence-class column compression across all reachable DFA states.
    let mut pre_to_final = [0u8; 256];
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
            pre_to_final[c] = found as u8;
        } else {
            final_rep[n_classes] = c;
            pre_to_final[c] = n_classes as u8;
            n_classes += 1;
        }
        c += 1;
    }

    let mut class_map = [0u8; 256];
    let mut b = 0;
    while b < 256 {
        class_map[b] = pre_to_final[pre_map[b] as usize];
        b += 1;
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

    CompiledByteDfa { class_map, n_classes, n_states, next, accept }
}

/// Computes the exact `(states, classes)` dimensions needed for [`compile_byte_dfa`] /
/// [`compile_byte_dfa8`].
pub const fn byte_dfa_dims(patterns: &[Pat]) -> ByteDfaDims {
    let raw = build_byte_dfa_raw(patterns);
    ByteDfaDims { states: raw.n_states, classes: raw.n_classes }
}

/// Flat, L1-resident equivalence-class-compressed multi-pattern byte DFA (`u16` state indices,
/// `u128` accepting pattern bitset supporting up to 128 patterns).
#[derive(Clone, Copy, Debug)]
pub struct ByteDfa<const STATES: usize, const CLASSES: usize> {
    class_map: [u8; 256],
    next: [[u16; CLASSES]; STATES],
    accept: [u128; STATES],
}

impl<const STATES: usize, const CLASSES: usize> ByteDfa<STATES, CLASSES> {
    /// Start state index (`0`).
    pub const START: u16 = 0;

    /// Equivalence class (`0..CLASSES`) of byte `b`.
    #[inline(always)]
    pub const fn class(&self, b: u8) -> u8 {
        self.class_map[b as usize]
    }

    /// Advances `state` by one input byte in O(1) (two L1 loads, branchless).
    #[inline(always)]
    pub const fn step(&self, state: u16, b: u8) -> u16 {
        self.next[state as usize][self.class_map[b as usize] as usize]
    }

    /// Bitmask of all patterns (bit `p` = pattern `p`) ending at `state`.
    #[inline(always)]
    pub const fn accepts(&self, state: u16) -> u128 {
        self.accept[state as usize]
    }

    /// Lower 64-bit accepting bitmask for `<= 64` patterns.
    #[inline(always)]
    pub const fn accepts_u64(&self, state: u16) -> u64 {
        self.accept[state as usize] as u64
    }

    /// Total in-memory footprint in bytes of this DFA table.
    pub const fn byte_size(&self) -> usize {
        core::mem::size_of::<Self>()
    }

    /// Streams through `haystack` in one linear pass with zero allocations, invoking
    /// `on_match(pattern_id, end_byte_index)` for every pattern ending at each byte position.
    #[inline]
    pub fn find_all(&self, haystack: &[u8], mut on_match: impl FnMut(u16, usize)) {
        let mut state = Self::START;
        let mut pos = 0usize;
        // Bounded: one iteration per input byte.
        while pos < haystack.len() {
            state = self.step(state, haystack[pos]);
            let mut mask = self.accept[state as usize];
            while mask != 0 {
                let pat = mask.trailing_zeros() as u16;
                on_match(pat, pos);
                mask &= mask - 1;
            }
            pos += 1;
        }
    }

    /// Returns `true` as soon as any pattern matches anywhere in `haystack`.
    #[inline]
    pub fn matches_any(&self, haystack: &[u8]) -> bool {
        let mut state = Self::START;
        let mut pos = 0usize;
        // Bounded: one iteration per input byte.
        while pos < haystack.len() {
            state = self.step(state, haystack[pos]);
            if self.accept[state as usize] != 0 {
                return true;
            }
            pos += 1;
        }
        false
    }
}

/// Compiles `patterns` at `const` time into a flat equivalence-class-compressed [`ByteDfa`].
pub const fn compile_byte_dfa<const STATES: usize, const CLASSES: usize>(
    patterns: &[Pat],
) -> ByteDfa<STATES, CLASSES> {
    let raw = build_byte_dfa_raw(patterns);
    assert!(raw.n_states == STATES, "STATES must equal byte_dfa_dims(patterns).states");
    assert!(raw.n_classes == CLASSES, "CLASSES must equal byte_dfa_dims(patterns).classes");

    let mut next = [[0u16; CLASSES]; STATES];
    let mut accept = [0u128; STATES];
    let mut s = 0;
    while s < STATES {
        accept[s] = raw.accept[s];
        let mut c = 0;
        while c < CLASSES {
            next[s][c] = raw.next[s][c];
            c += 1;
        }
        s += 1;
    }
    ByteDfa { class_map: raw.class_map, next, accept }
}

/// Compact 8-bit-state variant of [`ByteDfa`] (`u8` states, `u64` accepting bitset, half the
/// transition table footprint when `STATES <= 255` and `patterns.len() <= 64`).
#[derive(Clone, Copy, Debug)]
pub struct ByteDfa8<const STATES: usize, const CLASSES: usize> {
    class_map: [u8; 256],
    next: [[u8; CLASSES]; STATES],
    accept: [u64; STATES],
}

impl<const STATES: usize, const CLASSES: usize> ByteDfa8<STATES, CLASSES> {
    pub const START: u8 = 0;

    #[inline(always)]
    pub const fn step(&self, state: u8, b: u8) -> u8 {
        self.next[state as usize][self.class_map[b as usize] as usize]
    }

    #[inline(always)]
    pub const fn accepts(&self, state: u8) -> u64 {
        self.accept[state as usize]
    }

    pub const fn byte_size(&self) -> usize {
        core::mem::size_of::<Self>()
    }

    #[inline]
    pub fn find_all(&self, haystack: &[u8], mut on_match: impl FnMut(u16, usize)) {
        let mut state = Self::START;
        let mut pos = 0usize;
        while pos < haystack.len() {
            state = self.step(state, haystack[pos]);
            let mut mask = self.accept[state as usize];
            while mask != 0 {
                let pat = mask.trailing_zeros() as u16;
                on_match(pat, pos);
                mask &= mask - 1;
            }
            pos += 1;
        }
    }
}

/// Compiles `patterns` (`<= 64` patterns, `<= 255` states) into a compact [`ByteDfa8`].
pub const fn compile_byte_dfa8<const STATES: usize, const CLASSES: usize>(
    patterns: &[Pat],
) -> ByteDfa8<STATES, CLASSES> {
    assert!(patterns.len() <= 64, "ByteDfa8 supports at most 64 patterns");
    assert!(STATES <= u8::MAX as usize, "ByteDfa8 supports at most 255 states");
    let raw = build_byte_dfa_raw(patterns);
    assert!(raw.n_states == STATES, "STATES must equal byte_dfa_dims(patterns).states");
    assert!(raw.n_classes == CLASSES, "CLASSES must equal byte_dfa_dims(patterns).classes");

    let mut next = [[0u8; CLASSES]; STATES];
    let mut accept = [0u64; STATES];
    let mut s = 0;
    while s < STATES {
        accept[s] = raw.accept[s] as u64;
        let mut c = 0;
        while c < CLASSES {
            next[s][c] = raw.next[s][c] as u8;
            c += 1;
        }
        s += 1;
    }
    ByteDfa8 { class_map: raw.class_map, next, accept }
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
        out.len = syms.len() as u8;
        out
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.syms[..self.len as usize]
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
    sym_or_cls: u8,
    edge_start: &[u16; MAX_TOKEN_STATES],
    edge_len: &[u16; MAX_TOKEN_STATES],
    edge_key: &[u8; MAX_TOKEN_STATES],
    edge_dst: &[u16; MAX_TOKEN_STATES],
) -> u16 {
    let start = edge_start[state] as usize;
    let end = start + edge_len[state] as usize;
    let mut e = start;
    // Bounded: degree of `state` (`<= MAX_TOKEN_STATES`).
    while e < end {
        if edge_key[e] == sym_or_cls {
            return edge_dst[e];
        }
        e += 1;
    }
    DEAD_STATE
}

const fn build_token_dfa_raw(patterns: &[TokenPattern], alphabet: usize) -> CompiledTokenDfa {
    assert!(alphabet > 0 && alphabet <= 256, "ALPHABET must be in 1..=256");
    assert!(patterns.len() <= MAX_TOKEN_PATS, "too many patterns for compile_token_dfa");

    // Step 1: Build raw trie as a flat edge list (at most `MAX_TOKEN_STATES - 1` edges).
    // A tree with N nodes has exactly N - 1 edges, so we never allocate an N * ALPHABET matrix.
    let mut edge_src = [0u16; MAX_TOKEN_STATES];
    let mut edge_sym = [0u8; MAX_TOKEN_STATES];
    let mut edge_dst = [0u16; MAX_TOKEN_STATES];
    let mut n_edges = 0usize;
    let mut n_raw_nodes = 1usize;
    let mut has_child = [false; MAX_TOKEN_STATES];
    let mut sym_used = [false; 256];

    let mut raw_first_match = [NO_MATCH; MAX_TOKEN_STATES];
    let mut next_match = [NO_MATCH; MAX_TOKEN_PATS];

    let mut p = 0;
    // Bounded: one turn per pattern.
    while p < patterns.len() {
        let pat = patterns[p];
        assert!(pat.len > 0 && pat.len as usize <= MAX_TOKEN_PAT_LEN, "invalid TokenPattern length");
        let mut node = 0u16;
        let mut k = 0;
        while k < pat.len as usize {
            let sym = pat.syms[k];
            assert!((sym as usize) < alphabet, "pattern symbol exceeds ALPHABET");
            sym_used[sym as usize] = true;

            // Search existing edges from `node` on `sym`.
            let mut found = DEAD_STATE;
            let mut e = 0;
            while e < n_edges {
                if edge_src[e] == node && edge_sym[e] == sym {
                    found = edge_dst[e];
                    break;
                }
                e += 1;
            }
            if found == DEAD_STATE {
                assert!(n_raw_nodes < MAX_TOKEN_STATES, "TokenDfa exceeds MAX_TOKEN_STATES");
                let child = n_raw_nodes as u16;
                n_raw_nodes += 1;
                edge_src[n_edges] = node;
                edge_sym[n_edges] = sym;
                edge_dst[n_edges] = child;
                n_edges += 1;
                has_child[node as usize] = true;
                node = child;
            } else {
                node = found;
            }
            k += 1;
        }
        next_match[p] = raw_first_match[node as usize];
        raw_first_match[node as usize] = p as u16;
        p += 1;
    }

    // Step 2: Partition states so `0` = root, `1..n_interior` = non-root interior states,
    // `n_interior..n_states` = leaf states (zero outgoing edges -> zero comb rows!).
    let mut old_to_new = [0u16; MAX_TOKEN_STATES];
    old_to_new[0] = 0;
    let mut next_id = 1u16;
    let mut u = 1;
    while u < n_raw_nodes {
        if has_child[u] {
            old_to_new[u] = next_id;
            next_id += 1;
        }
        u += 1;
    }
    let n_interior = next_id as usize;
    let mut u = 1;
    while u < n_raw_nodes {
        if !has_child[u] {
            old_to_new[u] = next_id;
            next_id += 1;
        }
        u += 1;
    }
    let n_states = next_id as usize;
    assert!(n_states == n_raw_nodes, "partition covers every node");

    // Remap match heads and edges to the partitioned state numbering.
    let mut first_match = [NO_MATCH; MAX_TOKEN_STATES];
    let mut u = 0;
    while u < n_raw_nodes {
        first_match[old_to_new[u] as usize] = raw_first_match[u];
        u += 1;
    }
    let mut e = 0;
    while e < n_edges {
        edge_src[e] = old_to_new[edge_src[e] as usize];
        edge_dst[e] = old_to_new[edge_dst[e] as usize];
        e += 1;
    }

    // Step 3: Equivalence-class compression on `0..alphabet`.
    // Class 0 is always the dead class (all symbols unused in every pattern).
    // Two used symbols share a class iff they have identical `(src, dst)` edges across all states.
    let mut sym_edge_count = [0u16; 256];
    let mut sym_first_edge = [0u16; 256];
    let mut e = 0;
    while e < n_edges {
        let s = edge_sym[e] as usize;
        if sym_edge_count[s] == 0 {
            sym_first_edge[s] = e as u16;
        }
        sym_edge_count[s] += 1;
        e += 1;
    }

    let mut class_map = [0u8; 256];
    let mut class_rep_sym = [0u8; MAX_TOKEN_CLASSES];
    let mut n_classes = 1usize; // class 0 = dead symbols

    let mut s = 0;
    // Bounded: `alphabet <= 256`.
    while s < alphabet {
        if !sym_used[s] {
            class_map[s] = 0;
            s += 1;
            continue;
        }
        let deg_s = sym_edge_count[s];
        let first_s = sym_first_edge[s] as usize;
        let mut matched_cls = usize::MAX;

        // Check existing active classes `1..n_classes` for identical transition column.
        let mut c = 1;
        while c < n_classes {
            let rep = class_rep_sym[c] as usize;
            if sym_edge_count[rep] == deg_s
                && edge_src[first_s] == edge_src[sym_first_edge[rep] as usize]
                && edge_dst[first_s] == edge_dst[sym_first_edge[rep] as usize]
            {
                // Verify every edge of `s` has a matching `(src, dst)` edge in `rep`.
                let mut all_eq = true;
                let mut e1 = first_s;
                while e1 < n_edges {
                    if edge_sym[e1] as usize == s {
                        let mut found_edge = false;
                        let mut e2 = sym_first_edge[rep] as usize;
                        while e2 < n_edges {
                            if edge_sym[e2] as usize == rep
                                && edge_src[e2] == edge_src[e1]
                                && edge_dst[e2] == edge_dst[e1]
                            {
                                found_edge = true;
                                break;
                            }
                            e2 += 1;
                        }
                        if !found_edge {
                            all_eq = false;
                            break;
                        }
                    }
                    e1 += 1;
                }
                if all_eq {
                    matched_cls = c;
                    break;
                }
            }
            c += 1;
        }

        if matched_cls != usize::MAX {
            class_map[s] = matched_cls as u8;
        } else {
            assert!(n_classes < MAX_TOKEN_CLASSES, "too many symbol equivalence classes");
            class_rep_sym[n_classes] = s as u8;
            class_map[s] = n_classes as u8;
            n_classes += 1;
        }
        s += 1;
    }

    // Build CSR of deduplicated `(state, class) -> dst` edges over interior states `0..n_interior`.
    let mut csr_len = [0u16; MAX_TOKEN_STATES];
    let mut e = 0;
    while e < n_edges {
        // Only count edges whose symbol is its class representative (deduplicating merged columns).
        let sym = edge_sym[e];
        let cls = class_map[sym as usize];
        if class_rep_sym[cls as usize] == sym {
            csr_len[edge_src[e] as usize] += 1;
        }
        e += 1;
    }
    let mut csr_start = [0u16; MAX_TOKEN_STATES];
    let mut total_csr = 0u16;
    let mut st = 0;
    while st < n_interior {
        csr_start[st] = total_csr;
        total_csr += csr_len[st];
        st += 1;
    }
    let mut csr_fill = [0u16; MAX_TOKEN_STATES];
    let mut csr_cls = [0u8; MAX_TOKEN_STATES];
    let mut csr_dst = [0u16; MAX_TOKEN_STATES];
    let mut e = 0;
    while e < n_edges {
        let sym = edge_sym[e];
        let cls = class_map[sym as usize];
        if class_rep_sym[cls as usize] == sym {
            let src = edge_src[e] as usize;
            let pos = (csr_start[src] + csr_fill[src]) as usize;
            csr_cls[pos] = cls;
            csr_dst[pos] = edge_dst[e];
            csr_fill[src] += 1;
        }
        e += 1;
    }

    // Step 4: Direct root transition table `root[cls]` (0 = back to root on miss).
    let mut root = [0u16; MAX_TOKEN_CLASSES];
    let mut e = csr_start[0] as usize;
    let root_end = e + csr_len[0] as usize;
    while e < root_end {
        root[csr_cls[e] as usize] = csr_dst[e];
        e += 1;
    }

    // Step 5: Aho-Corasick BFS for `fail[state]` and dictionary suffix links `out_link[state]`.
    let mut fail = [0u16; MAX_TOKEN_STATES];
    let mut out_link = [0u16; MAX_TOKEN_STATES];
    let mut queue = [0u16; MAX_TOKEN_STATES];
    let mut q_head = 0usize;
    let mut q_tail = 0usize;

    let mut e = csr_start[0] as usize;
    while e < root_end {
        let child = csr_dst[e];
        fail[child as usize] = 0;
        out_link[child as usize] = 0;
        queue[q_tail] = child;
        q_tail += 1;
        e += 1;
    }

    // Bounded: every state enters the queue at most once (`q_tail <= n_states`).
    while q_head < q_tail {
        let u = queue[q_head] as usize;
        q_head += 1;
        if u >= n_interior {
            continue;
        }
        let mut e = csr_start[u] as usize;
        let end = e + csr_len[u] as usize;
        while e < end {
            let cls = csr_cls[e];
            let v = csr_dst[e] as usize;

            let mut f = fail[u];
            let mut target = DEAD_STATE;
            // Bounded: failure link depth strictly decreases to 0.
            while f != 0 {
                if (f as usize) < n_interior {
                    let hit = csr_lookup(f as usize, cls, &csr_start, &csr_len, &csr_cls, &csr_dst);
                    if hit != DEAD_STATE {
                        target = hit;
                        break;
                    }
                }
                f = fail[f as usize];
            }
            if target == DEAD_STATE {
                target = root[cls as usize];
            }
            fail[v] = target;
            out_link[v] = if first_match[target as usize] != NO_MATCH {
                target
            } else {
                out_link[target as usize]
            };

            queue[q_tail] = v as u16;
            q_tail += 1;
            e += 1;
        }
    }

    // Precompute `match_head[s]` so hot-path match detection is one compare (`!= 0`).
    let mut match_head = [0u16; MAX_TOKEN_STATES];
    let mut st = 1;
    while st < n_states {
        match_head[st] = if first_match[st] != NO_MATCH {
            st as u16
        } else {
            out_link[st]
        };
        st += 1;
    }

    // Step 6: Tarjan-Yao First-Fit Decreasing comb packing for non-root interior states `1..n_interior`.
    let mut order = [0u16; MAX_TOKEN_STATES];
    let n_pack = if n_interior > 1 { n_interior - 1 } else { 0 };
    let mut idx = 0;
    while idx < n_pack {
        order[idx] = (idx + 1) as u16;
        idx += 1;
    }
    // Insertion sort by degree descending so high-degree states claim tight slots first.
    let mut i = 1;
    while i < n_pack {
        let key = order[i];
        let key_deg = csr_len[key as usize];
        let mut j = i;
        while j > 0 && csr_len[order[j - 1] as usize] < key_deg {
            order[j] = order[j - 1];
            j -= 1;
        }
        order[j] = key;
        i += 1;
    }

    let mut base = [0u16; MAX_TOKEN_STATES];
    let mut check = [DEAD_STATE; MAX_COMB_SLOTS];
    let mut next = [0u16; MAX_COMB_SLOTS];
    let mut max_base = 0usize;

    let mut idx = 0;
    // Bounded: `n_pack < MAX_TOKEN_STATES`.
    while idx < n_pack {
        let st = order[idx] as usize;
        let start = csr_start[st] as usize;
        let end = start + csr_len[st] as usize;

        let mut b = 0usize;
        // Bounded: terminates within `MAX_COMB_SLOTS - n_classes`.
        loop {
            assert!(b + n_classes <= MAX_COMB_SLOTS, "comb table exceeded MAX_COMB_SLOTS");
            let mut fits = true;
            let mut e = start;
            while e < end {
                if check[b + csr_cls[e] as usize] != DEAD_STATE {
                    fits = false;
                    break;
                }
                e += 1;
            }
            if fits {
                base[st] = b as u16;
                if b > max_base {
                    max_base = b;
                }
                let mut e = start;
                while e < end {
                    let slot = b + csr_cls[e] as usize;
                    check[slot] = st as u16;
                    next[slot] = csr_dst[e];
                    e += 1;
                }
                break;
            }
            b += 1;
        }
        idx += 1;
    }

    // Pad `comb_len` to `max_base + n_classes` (or at least 1 when empty) so `base[s] + cls`
    // is always strictly in bounds for every interior state `s` and every class `cls < n_classes`.
    let comb_len = if n_pack == 0 { 1 } else { max_base + n_classes };

    CompiledTokenDfa {
        class_map,
        n_classes,
        n_states,
        n_interior,
        comb_len,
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

    /// Equivalence class (`0` = dead/unreferenced symbol, `1..CLASSES` = active).
    #[inline(always)]
    pub const fn class(&self, sym: u8) -> u8 {
        if (sym as usize) < ALPHABET {
            self.class_map[sym as usize]
        } else {
            0
        }
    }

    /// Direct O(1) root transition for `sym` (`0` if `sym` cannot start any pattern).
    #[inline(always)]
    pub const fn root_of_sym(&self, sym: u8) -> u16 {
        let cls = self.class(sym) as usize;
        if cls == 0 {
            0
        } else {
            self.root[cls]
        }
    }

    /// Advances the automaton by one symbol `sym` from `state` in O(1) amortized time.
    #[inline(always)]
    pub fn step(&self, mut state: u16, sym: u8) -> u16 {
        let cls = self.class(sym) as usize;
        if cls == 0 {
            return 0;
        }
        if state == 0 {
            return self.root[cls];
        }
        // Bounded: each fallback strictly reduces state depth until reaching root `0`.
        loop {
            if (state as usize) < INTERIOR {
                let slot = self.base[state as usize] as usize + cls;
                if self.check[slot] == state {
                    return self.next[slot];
                }
            }
            state = self.fail[state as usize];
            if state == 0 {
                return self.root[cls];
            }
        }
    }

    /// Returns `true` iff at least one pattern ends at `state` (or a suffix of `state`).
    #[inline(always)]
    pub const fn has_match(&self, state: u16) -> bool {
        self.match_head[state as usize] != 0
    }

    /// Invokes `on_match(pattern_id)` for every pattern ending at `state`, longest suffix first.
    #[inline(always)]
    pub fn for_each_match(&self, state: u16, mut on_match: impl FnMut(u16)) {
        let mut m_state = self.match_head[state as usize];
        // Bounded: dictionary suffix chain strictly decreases depth toward `0`.
        while m_state != 0 {
            let mut pat = self.first_match[m_state as usize];
            while pat != NO_MATCH {
                on_match(pat);
                pat = self.next_match[pat as usize];
            }
            m_state = self.out_link[m_state as usize];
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
    use alloc::vec::Vec;

    use super::*;

    const BYTE_PATS: &[Pat] = &[
        Pat::lit(b"panic!"),
        Pat::lit(b"todo!"),
        Pat::seq(&[Pat::lit(b"0x"), Pat::any_of(b"0123456789abcdefABCDEF"), Pat::range(b'0', b'9')]),
        Pat::alt(&[Pat::lit(b"KiB"), Pat::lit(b"MiB"), Pat::lit(b"GiB")]),
        Pat::seq(&[Pat::alt(&[Pat::lit(b"Vec"), Pat::lit(b"Box")]), Pat::lit(b"::new(")]),
    ];
    const BYTE_DIMS: ByteDfaDims = byte_dfa_dims(BYTE_PATS);
    const BYTE_STATES: usize = BYTE_DIMS.states;
    const BYTE_CLASSES: usize = BYTE_DIMS.classes;
    static BYTE_DFA: ByteDfa<BYTE_STATES, BYTE_CLASSES> = compile_byte_dfa(BYTE_PATS);
    static BYTE_DFA8: ByteDfa8<BYTE_STATES, BYTE_CLASSES> = compile_byte_dfa8(BYTE_PATS);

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
                    if let Some(&b) = haystack.get(pos)
                        && bytes.contains(&b)
                    {
                        out_ends.push(pos + 1);
                    }
                }
                Pat::ByteRange(lo, hi) => {
                    if let Some(&b) = haystack.get(pos)
                        && (lo..=hi).contains(&b)
                    {
                        out_ends.push(pos + 1);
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
            for (p, pat) in patterns.iter().enumerate() {
                if pat_matches_at_end(pat, haystack, pos) {
                    out.push((p as u16, pos));
                }
            }
        }
        out.sort_unstable();
        out
    }

    #[test]
    fn byte_dfa_combinators_match_naive_and_fit_l1() {
        assert!(BYTE_DFA.byte_size() <= 16_384, "ByteDfa size {} exceeds 16 KB L1 budget", BYTE_DFA.byte_size());
        assert!(BYTE_DFA8.byte_size() < BYTE_DFA.byte_size(), "ByteDfa8 must be smaller than ByteDfa");
        assert!(BYTE_CLASSES < 64, "equivalence classes {} should compress 256-byte alphabet", BYTE_CLASSES);

        let sample = b"fn f() { let _ = Vec::new(); let _ = Box::new(0xA9); panic!(\"KiB MiB GiB todo!\"); }";
        let want = naive_byte_matches(BYTE_PATS, sample);

        let mut got = Vec::new();
        BYTE_DFA.find_all(sample, |p, pos| got.push((p, pos)));
        got.sort_unstable();
        assert_eq!(got, want);

        let mut got8 = Vec::new();
        BYTE_DFA8.find_all(sample, |p, pos| got8.push((p, pos)));
        got8.sort_unstable();
        assert_eq!(got8, want);

        assert!(BYTE_DFA.matches_any(sample));
        assert!(!BYTE_DFA.matches_any(b"plain rust code without triggers"));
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
        for (row, pat) in patterns.iter().enumerate() {
            let p = pat.as_slice();
            for start in 0..syms.len() {
                if syms[start..].starts_with(p) {
                    out.push((row as u16, start, start + p.len() - 1));
                }
            }
        }
        out.sort_unstable();
        out
    }

    #[test]
    fn token_dfa_merges_unused_symbols_and_fits_l1() {
        assert!(OVERLAP_DFA.byte_size() <= 16_384);
        // Symbols 4, 5, 6, 7 are unused and all collapse into equivalence class 0.
        assert_eq!(OVERLAP_DFA.class(4), 0);
        assert_eq!(OVERLAP_DFA.class(5), 0);
        assert_eq!(OVERLAP_DFA.class(6), 0);
        assert_eq!(OVERLAP_DFA.class(7), 0);
        assert_eq!(OVERLAP_CLASSES, 5); // dead + {0, 1, 2, 3}
    }

    #[test]
    fn sim_token_dfa_equals_naive_oracle() {
        use blaze_sim::{Broke, Config, Tape};

        blaze_sim::check(Config::cases(500), |tape: &Tape| {
            let syms: Vec<u8> = tape.vec(0..=48, "symbols", |t| t.int_in(0u8..=7, "sym"));
            let want = naive_token_matches(&OVERLAP_PATS, &syms);
            let mut got = Vec::new();
            OVERLAP_DFA.scan(&syms, |pat, end| {
                let len = OVERLAP_PATS[pat as usize].len as usize;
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
    fn sim_byte_dfa_equals_naive_oracle() {
        use blaze_sim::{Broke, Config, Tape};

        const ALPHABET: &[u8] = b"panic!todo0xA9KMGibVecBox:new(_ ";
        blaze_sim::check(Config::cases(300), |tape: &Tape| {
            let idxs: Vec<u8> = tape.vec(0..=40, "idxs", |t| t.below(ALPHABET.len() as u64, "idx") as u8);
            let mut bytes = Vec::with_capacity(idxs.len());
            for idx in idxs {
                bytes.push(ALPHABET[idx as usize]);
            }
            let want = naive_byte_matches(BYTE_PATS, &bytes);
            let mut got = Vec::new();
            BYTE_DFA.find_all(&bytes, |p, pos| got.push((p, pos)));
            got.sort_unstable();
            if got != want {
                return Err(Broke::Oracle(alloc::format!(
                    "ByteDfa mismatch on {bytes:?}: want={want:?} got={got:?}"
                )));
            }
            let mut got8 = Vec::new();
            BYTE_DFA8.find_all(&bytes, |p, pos| got8.push((p, pos)));
            got8.sort_unstable();
            if got8 != want {
                return Err(Broke::Oracle(alloc::format!(
                    "ByteDfa8 mismatch on {bytes:?}: want={want:?} got={got8:?}"
                )));
            }
            Ok(())
        });
    }
}
