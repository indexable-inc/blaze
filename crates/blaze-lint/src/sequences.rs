//! The words the rules read and the token sequences they look for, as tables fixed when the
//! crate compiles:
//! - The word table is a split short (`len <= 8`) / long (`len > 8`) multiplicative perfect hash:
//!   for the 75%+ common short-identifier path (`len <= 8`), one 8-byte load, one multiply, one
//!   4 KiB L1 slot lookup, early empty-slot rejection, and a packed word check (zero `memcmp`, zero
//!   second load, zero length table load).
//! - Sequence-participating words occupy `WORDS[0..SEQ_WORD_COUNT]` so `SEQ_DFA`'s `u8` alphabet
//!   stays compact (`<= 130` symbols) while `WORDS` uses nine-bit IDs packed
//!   with seven lex-time context flag bits inside the same 12-byte `Tok`.
//! - The sequences compile at `const` time via [`bstd::automaton::compile_token_dfa`] into one
//!   L1-resident equivalence-class + comb-compressed Aho-Corasick [`bstd::automaton::TokenDfa`]
//!   (`<= 16 KB`), stepped inside the single streaming walk pass.

use bstd::automaton::{TokenDfa, TokenDfaDims, TokenPattern, compile_token_dfa, token_dfa_dims};

use crate::{RENAMES, Template};

/// Longest sequence pattern length in symbols (re-exported for differential tests).
pub(crate) const LIVE: usize = 8;

/// The seventh context flag shares the packed field with the nine-bit word index.
pub(crate) const WORD_MASK: u16 = 0x01FF;

/// A token that is no word of [`WORDS`].
pub(crate) const NO_WORD: u16 = WORD_MASK;

/// Every word referenced by [`SEQS`] MUST appear in `WORDS[..SEQ_WORD_COUNT]`, keeping
/// `SEQ_DFA`'s `u8` symbol alphabet compact (~120 symbols) while allowing `WORDS` to grow up to
/// the sentinel limit below.
///
/// Kept as a plain literal slice (not a computed `const` block) so const-eval indexing is O(1).
pub(crate) const SEQ_WORD_COUNT: usize = 106;

pub(crate) const WORDS: &[&str] = &[
    // ---- SEQ_WORDS (0..SEQ_WORD_COUNT = 106): words participating in SEQS ----
    // stops (4)
    "panic", "unreachable", "todo", "unimplemented",
    // format-macro (8)
    "format", "format_args", "write", "writeln", "print", "println", "eprint", "eprintln",
    // ambient-heap (26)
    "Alloc", "global", "SharedAlloc", "Heap", "process", "testing", "heap",
    "Vec", "new", "with_capacity", "Box", "String", "from", "Rc", "Arc", "vec",
    "to_string", "to_owned", "to_vec", "BTreeMap", "BTreeSet", "VecDeque", "BinaryHeap",
    "pin", "into_boxed_slice", "into_boxed_str",
    // no-async (5)
    "async", "fn", "unsafe", "move", "await",
    // ambient-read (14)
    "Instant", "now", "SystemTime", "env", "var", "vars", "args", "current_dir", "thread_rng",
    "HashMap", "default", "HashSet", "RandomState", "exit", "id",
    // left-undone (1)
    "dbg",
    // unbounded-wait (5)
    "recv", "join", "wait", "lock", "loop",
    // ambient-hasher (19)
    "collections", "hash_map", "hash", "hashbrown", "DefaultHasher", "new_in", "with_capacity_in",
    "from_iter_in", "IndexMap", "IndexSet", "ByHash", "ByHashSet", "rustc_hash", "FxHashMap",
    "FxHashSet", "ahash", "AHashMap", "AHashSet", "foldhash",
    // raw-sync (11)
    "sync", "Mutex", "RwLock", "Condvar", "Barrier", "parking_lot", "dashmap", "DashMap", "mpsc",
    "channel", "sync_channel",
    // blocking-on-pool (9)
    "thread", "sleep", "spawn", "scope", "yield_now", "park", "available_parallelism", "hint",
    "spin_loop",
    // transmute (3)
    "mem", "transmute", "transmute_copy",

    // ---- EXTRA_WORDS (SEQ_WORD_COUNT..): dispatch, fused module rules, triggers, lex flags ----
    // Engine dispatch & keywords
    "use", "as", "clone", "Global", "type", "impl", "trait", "mod", "for", "self", "unwrap",
    "expect", "std", "alloc", "struct", "enum", "union",
    // Renamed methods (`RENAMES`)
    "insert", "remove", "swap_remove", "insert_many", "try_insert_many", "contains", "position",
    // `process-static` & `sans-io-core`
    "static", "thread_local", "fs", "net", "io", "os", "File", "TcpStream", "TcpListener",
    "UdpSocket", "libc", "rustix", "block_on",
    // `lock-without-reason`
    "Lock", "ReadLock", "RankedLock", "SharedMap",
    // `workspace-unsafe` & `seqcst-unexplained`
    "extern", "Ordering", "SeqCst",
    // `mut-ref` & `mut-for-uniq-borrow`
    "mut", "ref", "let", "uniq",
    // `magic-slice-len` & `manual-slice-idioms` & `test-ambient-leak`
    "get", "starts_with", "Some", "is_some_and", "try_into", "len", "find", "in", "crate", "true",
    "false",
    // Unified `saw`-pass triggers
    "Io", "leak", "while", "StdVec",
    // Unified formerly-`NO_WORD` dispatch checks in `Pass::on_word`
    "match", "proc_macro", "proc_macro_derive", "proc_macro_attribute", "blaze_sys", "no_mangle",
    "export_name", "link_section", "asm", "global_asm", "naked_asm",
    // Fused module rule dispatch & trigger words (`rules/*.rs`)
    // `discarded_error`
    "ok", "_", "Err", "if", "is_ok", "is_err", "unwrap_or_else", "map_or_else", "or_else",
    "try_from", "parse", "from_str_radix", "from_utf8",
    // `host_target_fact`
    "cfg", "cfg_attr",
    // `core_assert_eq`
    "assert_eq", "assert_ne", "debug_assert_eq", "debug_assert_ne",
    // `query_option`
    "query",
    // `thread_bound_cache`
    "RefCell", "Cell", "UnsafeCell",
    // `freestanding_bound`
    "Frame", "SharedBump", "Root", "Duration", "const",
    "wait_timeout", "timeout", "recv_timeout", "park_timeout",
    // `raw_key_bytes`
    "Hasher", "ContentId", "blake3", "Digest",
    "update", "part", "to_le_bytes", "to_ne_bytes", "as_bytes", "MAX",
    // `capability_shadowed`
    "Cx", "Fs", "Dir", "Clock", "Env", "Net", "Rng", "Out", "Allocator",
    // `parallel_maps`
    "Map", "Set", "OrderMap", "OrderSet",
    "UnmanagedMap", "FrameMap", "UnmanagedSet", "FrameSet",
    // `parallel_buckets`
    "SVec",
    // `no_expect_many_args`
    "too_many_arguments",
    // `path_by_spelling`
    "matches", "ends_with", "strip_prefix", "strip_suffix",
    // `linear_in_loop`
    "insert_shift", "remove_shift", "insert_slice_shift", "try_insert_slice_shift", "rposition",
    "any", "scan_for", "try_insert_shift", "rfind", "find_map", "all",
    // `pointer_chasing_collection`
    "LinkedList",
    // Fast-path lex/attribute/fmt-idiom/loop triggers (eliminates string checks on hot paths)
    "is_ascii_control", "test", "constant_time", "lock_exception", "implicit_allocator", "allow",
    "iter", "iter_mut", "into_iter", "break", "return", "else", "pub", "min",
    // New FP & perf lints (`zip_truncating`, `compile_in_loop`, `collect_then_iter`, `shared_lock`)
    "zip", "collect", "Pattern", "Regex", "RegexSet", "Glob", "Finder", "AhoCorasick",
    "try_lock", "read", "try_read", "try_write",
    // Wave 2 syntax lints
    "option_env", "MaybeUninit", "replace", "from_mode", "splitn", "step_by", "skip",
    "resize", "OpenOptions",
    // Error provenance and key builders.
    "map_err", "ignored", "Source",
];

pub(crate) const fn byte_index(byte: u8) -> usize {
    usize::from_le_bytes(crate::zero_extend([byte]))
}

// WORDS is bounded by the nine-bit sentinel below.
const fn word_id(index: usize) -> u16 {
    let [lo, hi, ..] = index.to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

const _: () = {
    let limit = usize::from_le_bytes(crate::zero_extend(NO_WORD.to_le_bytes()));
    assert!(WORDS.len() < limit, "word numbers fit in 9 bits below NO_WORD");
    assert!(bytes_eq(WORDS[SEQ_WORD_COUNT - 1].as_bytes(), b"transmute_copy"), "SEQ_WORD_COUNT matches last SEQ word");
    assert!(bytes_eq(WORDS[SEQ_WORD_COUNT].as_bytes(), b"use"), "SEQ_WORD_COUNT matches first EXTRA word");
};

/// Maximum byte length of any word in [`WORDS`].
pub(crate) const MAX_WORD_LEN: usize = {
    let mut max = 0;
    let mut at = 0;
    while at < WORDS.len() {
        if WORDS[at].len() > max {
            max = WORDS[at].len();
        }
        at += 1;
    }
    max
};

const _: () = assert!(MAX_WORD_LEN <= 24, "3 overlapping 8-byte windows cover up to 24 bytes");

const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[inline(always)]
const fn window_short(bytes: &[u8]) -> u64 {
    let mut buf = [0u8; 8];
    let mut i = 0;
    while i < bytes.len() {
        buf[i] = bytes[i];
        i += 1;
    }
    u64::from_le_bytes(buf)
}

#[inline(always)]
const fn read_u64_le_const(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes([
        bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3],
        bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7],
    ])
}

#[inline(always)]
const fn long_windows_const(bytes: &[u8]) -> (u64, u64, u64) {
    let len = bytes.len();
    if len <= 16 {
        (read_u64_le_const(bytes, 0), read_u64_le_const(bytes, len - 8), 0)
    } else {
        (read_u64_le_const(bytes, 0), read_u64_le_const(bytes, len - 8), read_u64_le_const(bytes, 8))
    }
}

// ---- Split Short (`len <= 8`) / Long (`len > 8`) Multiplicative PHF ------------------------

const SHORT_COUNT: usize = {
    let mut n = 0;
    let mut i = 0;
    while i < WORDS.len() {
        if WORDS[i].len() <= 8 {
            n += 1;
        }
        i += 1;
    }
    n
};

const LONG_COUNT: usize = WORDS.len() - SHORT_COUNT;

const _: () = {
    assert!(SHORT_COUNT < byte_index(u8::MAX), "short words fit in u8 slot index");
    assert!(LONG_COUNT < byte_index(u8::MAX), "long words fit in u8 slot index");
};

const EMPTY_SLOT: u8 = u8::MAX;

const SHORT_SLOTS_LEN: usize = 4096;
const SHORT_SLOT_SHIFT: u32 = 64 - SHORT_SLOTS_LEN.trailing_zeros();

// Both multiplier searches and slot tables run at compile time. The shifts
// leave at most two bytes, so zero-extension preserves the entire index.
const _: () = assert!(SHORT_SLOT_SHIFT >= 48 && LONG_SLOT_SHIFT >= 48);

#[inline(always)]
const fn slot_index(slot: u64) -> usize {
    let [lo, hi, ..] = slot.to_le_bytes();
    usize::from_le_bytes(crate::zero_extend([lo, hi]))
}

#[inline(always)]
const fn short_slot(w0: u64, multiplier: u64) -> usize {
    slot_index(w0.wrapping_mul(multiplier) >> SHORT_SLOT_SHIFT)
}

static SHORT_W0: [u64; SHORT_COUNT] = SHORT_W0_CONST;

static SHORT_ID: [u16; SHORT_COUNT] = {
    let mut out = [NO_WORD; SHORT_COUNT];
    let mut i = 0;
    let mut s = 0usize;
    while i < WORDS.len() {
        if WORDS[i].len() <= 8 {
            out[s] = word_id(i);
            s += 1;
        }
        i += 1;
    }
    out
};

const SHORT_W0_CONST: [u64; SHORT_COUNT] = {
    let mut out = [0u64; SHORT_COUNT];
    let mut i = 0;
    let mut s = 0usize;
    while i < WORDS.len() {
        let bytes = WORDS[i].as_bytes();
        if bytes.len() <= 8 {
            assert!(!matches!(bytes.last(), None | Some(0)), "short words must end in a nonzero byte");
            out[s] = window_short(bytes);
            s += 1;
        }
        i += 1;
    }
    out
};

#[expect(
    blaze::retry,
    reason = "not a retry: `tries` bounds a compile-time search over multipliers, and the bound's assert fails the build"
)]
const SHORT_MULTIPLIER: u64 = {
    let mut multiplier: u64 = 0xf4b0_84ea_5d03_6d45;
    let mut tries = 0;
    loop {
        assert!(tries < 200_000, "no perfect multiplier for short WORDS");
        let mut taken = [0u64; SHORT_SLOTS_LEN / 64];
        let mut s = 0;
        let mut ok = true;
        while s < SHORT_COUNT {
            let slot = short_slot(SHORT_W0_CONST[s], multiplier);
            let bit = 1u64 << (slot & 63);
            if (taken[slot >> 6] & bit) != 0 {
                ok = false;
                break;
            }
            taken[slot >> 6] |= bit;
            s += 1;
        }
        if ok {
            break multiplier;
        }
        multiplier = multiplier
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407)
            | 1;
        tries += 1;
    }
};

static SHORT_SLOTS: [u8; SHORT_SLOTS_LEN] = {
    let mut slots = [EMPTY_SLOT; SHORT_SLOTS_LEN];
    let mut s = 0usize;
    while s < SHORT_COUNT {
        slots[short_slot(SHORT_W0_CONST[s], SHORT_MULTIPLIER)] = s.to_le_bytes()[0];
        s += 1;
    }
    slots
};

const LONG_SLOTS_LEN: usize = 2048;
const LONG_SLOT_SHIFT: u32 = 64 - LONG_SLOTS_LEN.trailing_zeros();

#[inline(always)]
const fn long_slot(w0: u64, w1: u64, len: usize, multiplier: u64) -> usize {
    let len = u64::from_le_bytes(crate::zero_extend(len.to_le_bytes()));
    slot_index((w0 ^ w1.rotate_left(13) ^ len).wrapping_mul(multiplier) >> LONG_SLOT_SHIFT)
}

#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct LongEntry {
    w0: u64,
    w1: u64,
    w2: u64,
    id: u16,
    len: u8,
    _pad: [u8; 5],
}

const LONG_ENTRIES_CONST: [LongEntry; LONG_COUNT] = {
    let mut out = [LongEntry { w0: 0, w1: 0, w2: 0, id: NO_WORD, len: 0, _pad: [0; 5] }; LONG_COUNT];
    let mut i = 0;
    let mut s = 0usize;
    while i < WORDS.len() {
        let bytes = WORDS[i].as_bytes();
        if bytes.len() > 8 {
            let (w0, w1, w2) = long_windows_const(bytes);
            out[s] = LongEntry { w0, w1, w2, id: word_id(i), len: bytes.len().to_le_bytes()[0], _pad: [0; 5] };
            s += 1;
        }
        i += 1;
    }
    out
};

static LONG_ENTRIES: [LongEntry; LONG_COUNT] = LONG_ENTRIES_CONST;

#[expect(
    blaze::retry,
    reason = "not a retry: `tries` bounds a compile-time search over multipliers, and the bound's assert fails the build"
)]
const LONG_MULTIPLIER: u64 = {
    let mut multiplier: u64 = 0x4764_1fbb_eead_3efd;
    let mut tries = 0;
    loop {
        assert!(tries < 200_000, "no perfect multiplier for long WORDS");
        let mut taken = [0u64; LONG_SLOTS_LEN / 64];
        let mut s = 0;
        let mut ok = true;
        while s < LONG_COUNT {
            let e = LONG_ENTRIES_CONST[s];
            let slot = long_slot(e.w0, e.w1, byte_index(e.len), multiplier);
            let bit = 1u64 << (slot & 63);
            if (taken[slot >> 6] & bit) != 0 {
                ok = false;
                break;
            }
            taken[slot >> 6] |= bit;
            s += 1;
        }
        if ok {
            break multiplier;
        }
        multiplier = multiplier
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407)
            | 1;
        tries += 1;
    }
};

static LONG_SLOTS: [u8; LONG_SLOTS_LEN] = {
    let mut slots = [EMPTY_SLOT; LONG_SLOTS_LEN];
    let mut s = 0usize;
    while s < LONG_COUNT {
        let e = LONG_ENTRIES_CONST[s];
        slots[long_slot(e.w0, e.w1, byte_index(e.len), LONG_MULTIPLIER)] = s.to_le_bytes()[0];
        s += 1;
    }
    slots
};

/// Fast split short/long multiplicative perfect-hash lookup of `bytes[start..start + len]` in
/// [`WORDS`].
///
/// - `len <= 8` (75%+ of identifiers): ONE 8-byte load, ONE multiply, 4 KiB L1 slot table lookup,
///   early empty-slot rejection, and packed word verification (zero `w1`, zero `len` table, zero `memcmp`).
/// - `len > 8`: TWO 8-byte loads, 2 KiB L1 slot table lookup, early empty-slot rejection, and
///   register verification (plus third 8-byte load only for `len > 16`).
#[inline]
pub(crate) fn lookup_word_in(bytes: &[u8], start: usize, len: usize) -> u16 {
    if len == 0 || len > MAX_WORD_LEN {
        return NO_WORD;
    }
    if len <= 8 {
        let Some(rest) = bytes.get(start..) else { return NO_WORD };
        let w0 = if rest.len() >= 8 {
            read_u64_le_const(rest, 0) & (u64::MAX >> ((8 - len) << 3))
        } else if let Some(tail) = rest.get(..len) {
            window_short(tail)
        } else {
            return NO_WORD;
        };
        let slot = SHORT_SLOTS[short_slot(w0, SHORT_MULTIPLIER)];
        if slot == EMPTY_SLOT {
            return NO_WORD;
        }
        let s = usize::from(slot);
        // Zero padding preserves length exactly when the last requested byte is nonzero.
        // Both load paths clear every higher byte, and len is in 1..=8.
        if SHORT_W0[s] == w0 && w0 >> ((len - 1) << 3) != 0 {
            return SHORT_ID[s];
        }
        return NO_WORD;
    }
    // Long path (`9 <= len <= MAX_WORD_LEN`).
    let Some(word) = bytes.get(start..).and_then(|rest| rest.get(..len)) else {
        return NO_WORD;
    };
    let w0 = read_u64_le_const(word, 0);
    let w1 = read_u64_le_const(word, len - 8);
    let slot = LONG_SLOTS[long_slot(w0, w1, len, LONG_MULTIPLIER)];
    if slot == EMPTY_SLOT {
        return NO_WORD;
    }
    let entry = LONG_ENTRIES[usize::from(slot)];
    if (entry.w0 == w0) & (entry.w1 == w1) & (usize::from(entry.len) == len) {
        if len <= 16 {
            return entry.id;
        }
        if read_u64_le_const(word, 8) == entry.w2 {
            return entry.id;
        }
    }
    NO_WORD
}

/// The number of `word` in [`WORDS`]. Panics, a compile error in a `const`, when it is not there.
pub(crate) const fn word_index(word: &str) -> usize {
    let mut at = 0;
    // Bounded: one turn per word of the table.
    while at < WORDS.len() {
        if bytes_eq(WORDS[at].as_bytes(), word.as_bytes()) {
            return at;
        }
        at += 1;
    }
    panic!("a word the rules compare is missing from WORDS")
}

pub(crate) const fn word(name: &str) -> u16 {
    word_id(word_index(name))
}

/// Bitmask classes for O(1) dispatch in `Pass::on_word` (`WORD_CLASS[t.word() as usize]`).
pub(crate) const WC_DEFINING: u64 = 1 << 0;
pub(crate) const WC_COLLECTION: u64 = 1 << 1;
pub(crate) const WC_RENAME: u64 = 1 << 2;
pub(crate) const WC_STATIC: u64 = 1 << 3;
pub(crate) const WC_SANS_IO: u64 = 1 << 4;
pub(crate) const WC_LOCK_TYPE: u64 = 1 << 5;
pub(crate) const WC_DISPATCHED: u64 = 1 << 6;
pub(crate) const WC_IO_MODULE: u64 = 1 << 7;
pub(crate) const WC_IO_TYPE: u64 = 1 << 8;
pub(crate) const WC_PRINT_MACRO: u64 = 1 << 9;
pub(crate) const WC_MOD_DISCARDED: u64 = 1 << 10;
pub(crate) const WC_MOD_HOST_TARGET: u64 = 1 << 11;
pub(crate) const WC_MOD_CORE_ASSERT: u64 = 1 << 12;
pub(crate) const WC_MOD_SPELLING_METHOD: u64 = 1 << 13;
pub(crate) const WC_MOD_SPELLING_KW: u64 = 1 << 14;
pub(crate) const WC_MOD_FREESTANDING: u64 = 1 << 15;
pub(crate) const WC_MOD_SHARED_LOCK: u64 = 1 << 16;
pub(crate) const WC_MOD_ALLOC_LOOP: u64 = 1 << 17;
pub(crate) const WC_MOD_PTR_CHASE: u64 = 1 << 18;
pub(crate) const WC_MOD_COMPILE_PAT: u64 = 1 << 19;
pub(crate) const WC_MOD_ZIP: u64 = 1 << 20;
pub(crate) const WC_MOD_COLLECT: u64 = 1 << 21;
pub(crate) const WC_DECL_INTRO: u64 = 1 << 22;
pub(crate) const WC_MOD_SWALLOWED_ERROR: u64 = 1 << 24;
pub(crate) const WC_MOD_STORE_DROP: u64 = 1 << 25;
pub(crate) const WC_MOD_ANY: u64 = WC_MOD_DISCARDED
    | WC_MOD_HOST_TARGET
    | WC_MOD_CORE_ASSERT
    | WC_MOD_SPELLING_METHOD
    | WC_MOD_SPELLING_KW
    | WC_MOD_FREESTANDING
    | WC_MOD_SHARED_LOCK
    | WC_MOD_ALLOC_LOOP
    | WC_MOD_PTR_CHASE
    | WC_MOD_COMPILE_PAT
    | WC_MOD_ZIP
    | WC_MOD_COLLECT
    | WC_MOD_SWALLOWED_ERROR
    | WC_MOD_STORE_DROP;

/// Bitmask of trigger tokens observed during `Pass::lex_run` (64 bits), allowing optional passes
/// and fused checks to skip in O(1) when their trigger token never appeared in the unit.
pub(crate) const SAW_IO: u64 = 1 << 0;
pub(crate) const SAW_USE: u64 = 1 << 1;
pub(crate) const SAW_MUT: u64 = 1 << 2;
pub(crate) const SAW_LEAK: u64 = 1 << 3;
pub(crate) const SAW_VEC: u64 = 1 << 4;
pub(crate) const SAW_SEQ: u64 = 1 << 5;
pub(crate) const SAW_LOOP: u64 = 1 << 6;
pub(crate) const SAW_LIT: u64 = 1 << 7;
pub(crate) const SAW_FN: u64 = 1 << 8;
pub(crate) const SAW_STRUCT: u64 = 1 << 9;
pub(crate) const SAW_TRAIT: u64 = 1 << 10;
pub(crate) const SAW_MATCH: u64 = 1 << 11;
pub(crate) const SAW_HASH: u64 = 1 << 12;
pub(crate) const SAW_CAPABILITY: u64 = 1 << 13;
pub(crate) const SAW_QUERY: u64 = 1 << 14;
pub(crate) const SAW_CELL: u64 = 1 << 15;
pub(crate) const SAW_ROOT_CTOR: u64 = 1 << 16;
pub(crate) const SAW_CONST: u64 = 1 << 17;
pub(crate) const SAW_DURATION: u64 = 1 << 18;
pub(crate) const SAW_DIGEST: u64 = 1 << 19;
pub(crate) const SAW_MAP_SET: u64 = 1 << 20;
pub(crate) const SAW_BUCKET_VEC: u64 = 1 << 21;
pub(crate) const BUCKET_VEC_TYPES: &[&str] = &["Vec", "SVec"];
pub(crate) const SAW_TOO_MANY_ARGS: u64 = 1 << 22;
pub(crate) const SAW_LINEAR_OP: u64 = 1 << 23;
pub(crate) const SAW_FMT_MAGIC: u64 = 1 << 24;
pub(crate) const SAW_SHARED_LOCK: u64 = 1 << 25;
pub(crate) const SAW_ALLOC_LOOP: u64 = 1 << 26;
pub(crate) const SAW_POINTER_CHASE: u64 = 1 << 27;
pub(crate) const SAW_CLONE: u64 = 1 << 28;
pub(crate) const SAW_LEN: u64 = 1 << 29;
pub(crate) const SAW_AMP: u64 = 1 << 30;
pub(crate) const SAW_ATTR_SPECIAL: u64 = 1 << 31;
pub(crate) const SAW_ZIP: u64 = 1 << 32;
pub(crate) const SAW_COMPILE_PAT: u64 = 1 << 33;
pub(crate) const SAW_COLLECT: u64 = 1 << 34;
pub(crate) const SAW_KEY_BUILDER: u64 = 1 << 36;

/// Word indices in [`WORDS`] for O(1) integer dispatch without string comparisons.
pub(crate) const W_USE: u16 = word("use");
pub(crate) const W_AS: u16 = word("as");
pub(crate) const W_CLONE: u16 = word("clone");
pub(crate) const W_GLOBAL: u16 = word("Global");
pub(crate) const W_FN: u16 = word("fn");
pub(crate) const W_TYPE: u16 = word("type");
pub(crate) const W_IMPL: u16 = word("impl");
pub(crate) const W_TRAIT: u16 = word("trait");
pub(crate) const W_MOD: u16 = word("mod");
pub(crate) const W_FOR: u16 = word("for");
pub(crate) const W_WHILE: u16 = word("while");
pub(crate) const W_SELF: u16 = word("self");
pub(crate) const W_UNWRAP: u16 = word("unwrap");
pub(crate) const W_EXPECT: u16 = word("expect");
pub(crate) const W_ALLOW: u16 = word("allow");
pub(crate) const W_STD: u16 = word("std");
pub(crate) const W_ALLOC: u16 = word("alloc");
pub(crate) const W_UNSAFE: u16 = word("unsafe");
pub(crate) const W_STRUCT: u16 = word("struct");
pub(crate) const W_ENUM: u16 = word("enum");
pub(crate) const W_UNION: u16 = word("union");
pub(crate) const W_EXTERN: u16 = word("extern");
pub(crate) const W_ORDERING: u16 = word("Ordering");
pub(crate) const W_SEQCST: u16 = word("SeqCst");
pub(crate) const W_STRING: u16 = word("String");
pub(crate) const W_VEC: u16 = word("Vec");
pub(crate) const W_STD_VEC: u16 = word("StdVec");
pub(crate) const W_ARC: u16 = word("Arc");
pub(crate) const W_STATIC: u16 = word("static");
pub(crate) const W_THREAD_LOCAL: u16 = word("thread_local");
pub(crate) const W_FILE: u16 = word("File");
pub(crate) const W_RECV: u16 = word("recv");
pub(crate) const W_JOIN: u16 = word("join");
pub(crate) const W_LOCK: u16 = word("lock");
pub(crate) const W_LOOP: u16 = word("loop");
pub(crate) const W_WAIT: u16 = word("wait");
pub(crate) const W_BLOCK_ON: u16 = word("block_on");
pub(crate) const W_INSTANT: u16 = word("Instant");
pub(crate) const W_SYSTEM_TIME: u16 = word("SystemTime");
pub(crate) const W_LIBC: u16 = word("libc");
pub(crate) const W_RUSTIX: u16 = word("rustix");
pub(crate) const W_MUT: u16 = word("mut");
pub(crate) const W_REF: u16 = word("ref");
pub(crate) const W_LET: u16 = word("let");
pub(crate) const W_UNIQ: u16 = word("uniq");
pub(crate) const W_GET: u16 = word("get");
pub(crate) const W_STARTS_WITH: u16 = word("starts_with");
pub(crate) const W_SOME: u16 = word("Some");
pub(crate) const W_IS_SOME_AND: u16 = word("is_some_and");
pub(crate) const W_TRY_INTO: u16 = word("try_into");
pub(crate) const W_LEN: u16 = word("len");
pub(crate) const W_FIND: u16 = word("find");
pub(crate) const W_IN: u16 = word("in");
pub(crate) const W_CRATE: u16 = word("crate");
pub(crate) const W_TRUE: u16 = word("true");
pub(crate) const W_FALSE: u16 = word("false");
pub(crate) const W_ALLOC_TYPE: u16 = word("Alloc");
pub(crate) const W_GLOBAL_FN: u16 = word("global");
pub(crate) const W_LEAK: u16 = word("leak");
pub(crate) const W_MATCH: u16 = word("match");
pub(crate) const W_PROC_MACRO: u16 = word("proc_macro");
pub(crate) const W_PROC_MACRO_DERIVE: u16 = word("proc_macro_derive");
pub(crate) const W_PROC_MACRO_ATTRIBUTE: u16 = word("proc_macro_attribute");
pub(crate) const W_BLAZE_SYS: u16 = word("blaze_sys");
pub(crate) const W_NO_MANGLE: u16 = word("no_mangle");
pub(crate) const W_EXPORT_NAME: u16 = word("export_name");
pub(crate) const W_LINK_SECTION: u16 = word("link_section");
pub(crate) const W_ASM: u16 = word("asm");
pub(crate) const W_GLOBAL_ASM: u16 = word("global_asm");
pub(crate) const W_NAKED_ASM: u16 = word("naked_asm");
pub(crate) const W_OK: u16 = word("ok");
pub(crate) const W_UNDERSCORE: u16 = word("_");
pub(crate) const W_ERR: u16 = word("Err");
pub(crate) const W_MAP_ERR: u16 = word("map_err");
pub(crate) const W_IF: u16 = word("if");
pub(crate) const W_IS_OK: u16 = word("is_ok");
pub(crate) const W_IS_ERR: u16 = word("is_err");
pub(crate) const W_UNWRAP_OR_ELSE: u16 = word("unwrap_or_else");
pub(crate) const W_MAP_OR_ELSE: u16 = word("map_or_else");
pub(crate) const W_OR_ELSE: u16 = word("or_else");
pub(crate) const W_TRY_FROM: u16 = word("try_from");
pub(crate) const W_PARSE: u16 = word("parse");
pub(crate) const W_FROM_STR_RADIX: u16 = word("from_str_radix");
pub(crate) const W_FROM_UTF8: u16 = word("from_utf8");
pub(crate) const W_CFG: u16 = word("cfg");
pub(crate) const W_CFG_ATTR: u16 = word("cfg_attr");
pub(crate) const W_FRAME: u16 = word("Frame");
pub(crate) const W_SHARED_BUMP: u16 = word("SharedBump");
pub(crate) const W_ROOT: u16 = word("Root");
pub(crate) const W_CONST: u16 = word("const");
pub(crate) const W_MATCHES: u16 = word("matches");
pub(crate) const W_LOCK_TYPE: u16 = word("Lock");
pub(crate) const W_TRY_LOCK: u16 = word("try_lock");
pub(crate) const W_READ: u16 = word("read");
pub(crate) const W_TRY_READ: u16 = word("try_read");
pub(crate) const W_WRITE: u16 = word("write");
pub(crate) const W_TRY_WRITE: u16 = word("try_write");
pub(crate) const W_LINKED_LIST: u16 = word("LinkedList");
pub(crate) const W_BOX: u16 = word("Box");
pub(crate) const W_FORMAT: u16 = word("format");
pub(crate) const W_TO_STRING: u16 = word("to_string");
pub(crate) const W_TO_OWNED: u16 = word("to_owned");
pub(crate) const W_TO_VEC: u16 = word("to_vec");
pub(crate) const W_NEW: u16 = word("new");
pub(crate) const W_NEW_IN: u16 = word("new_in");
pub(crate) const W_WITH_CAPACITY: u16 = word("with_capacity");
pub(crate) const W_ITER: u16 = word("iter");
pub(crate) const W_ITER_MUT: u16 = word("iter_mut");
pub(crate) const W_INTO_ITER: u16 = word("into_iter");
pub(crate) const W_BREAK: u16 = word("break");
pub(crate) const W_RETURN: u16 = word("return");
pub(crate) const W_PUB: u16 = word("pub");
pub(crate) const W_MIN: u16 = word("min");

const fn mark_all(table: &mut [u64; WORDS.len()], words: &[&str], bit: u64) {
    let mut at = 0;
    // Bounded: one turn per word given.
    while at < words.len() {
        table[word_index(words[at])] |= bit;
        at += 1;
    }
}

/// Compile-time class bitmask for every word in [`WORDS`]. Also verifies that every word in the
/// engine's dispatch and rule tables is present in [`WORDS`].
pub(crate) const WORD_CLASS: [u64; WORDS.len()] = {
    let mut table = [0u64; WORDS.len()];
    mark_all(&mut table, &crate::engine::DEFINING, WC_DEFINING);
    mark_all(&mut table, &crate::engine::COLLECTIONS, WC_COLLECTION);
    mark_all(&mut table, &crate::engine::STATIC_WORDS, WC_STATIC);
    mark_all(&mut table, &crate::engine::SANS_IO_WORDS, WC_SANS_IO);
    mark_all(&mut table, &crate::engine::LOCK_TYPES, WC_LOCK_TYPE);
    mark_all(&mut table, &crate::engine::DISPATCHED, WC_DISPATCHED);
    mark_all(&mut table, &crate::engine::IO_MODULES, WC_IO_MODULE);
    mark_all(&mut table, &crate::engine::IO_TYPES, WC_IO_TYPE);
    mark_all(&mut table, &crate::engine::PRINT_MACROS, WC_PRINT_MACRO);
    mark_all(
        &mut table,
        &["struct", "enum", "union", "trait", "mod", "fn", "type", "as"],
        WC_DECL_INTRO,
    );
    mark_all(
        &mut table,
        &[
            "ok", "let", "_", "Err", "if", "is_ok", "is_err", "unwrap_or_else", "map_or_else", "or_else",
            "try_from", "try_into", "parse", "from_str_radix", "from_utf8",
        ],
        WC_MOD_DISCARDED,
    );
    mark_all(&mut table, &["cfg", "cfg_attr"], WC_MOD_HOST_TARGET);
    mark_all(&mut table, &["assert_eq", "assert_ne", "debug_assert_eq", "debug_assert_ne"], WC_MOD_CORE_ASSERT);
    mark_all(
        &mut table,
        &["starts_with", "ends_with", "contains", "strip_prefix", "strip_suffix"],
        WC_MOD_SPELLING_METHOD,
    );
    mark_all(&mut table, &["matches", "match", "const", "static"], WC_MOD_SPELLING_KW);
    mark_all(&mut table, &["Frame", "SharedBump", "Root", "const"], WC_MOD_FREESTANDING);
    mark_all(
        &mut table,
        &[
            "Mutex", "RwLock", "Condvar", "Lock", "ReadLock", "RankedLock",
            "lock", "try_lock", "read", "try_read", "write", "try_write",
        ],
        WC_MOD_SHARED_LOCK,
    );
    mark_all(
        &mut table,
        &[
            "Vec", "String", "HashMap", "BTreeMap", "HashSet", "BTreeSet", "VecDeque",
            "Map", "Set", "OrderMap", "OrderSet",
            "format", "to_string", "to_owned", "to_vec",
        ],
        WC_MOD_ALLOC_LOOP,
    );
    mark_all(&mut table, &["LinkedList", "Box"], WC_MOD_PTR_CHASE);
    mark_all(
        &mut table,
        &["Pattern", "Regex", "RegexSet", "Glob", "Finder", "AhoCorasick"],
        WC_MOD_COMPILE_PAT,
    );
    mark_all(&mut table, &["zip"], WC_MOD_ZIP);
    mark_all(&mut table, &["collect"], WC_MOD_COLLECT);
    mark_all(&mut table, &["map_err", "Err"], WC_MOD_SWALLOWED_ERROR);
    mark_all(&mut table, &["ok", "_", "Err", "ignored"], WC_MOD_STORE_DROP);
    let mut at = 0;
    while at < RENAMES.len() {
        table[word_index(RENAMES[at].old)] |= WC_RENAME;
        at += 1;
    }
    table
};

// Wave 1 uses the same lex-time word IDs, with separate activation bits.
pub(crate) use crate::wave1::CLASS_LINT_MASK;

/// Compile-time `SAW_*` trigger bitmask for every word in [`WORDS`]. Computed once while lexing
/// (`self.saw |= WORD_TRIGGERS[w as usize]`) with zero branch chains.
pub(crate) const WORD_TRIGGERS: [u64; WORDS.len()] = {
    let mut table = [0u64; WORDS.len()];
    mark_all(&mut table, &["Io"], SAW_IO);
    mark_all(&mut table, &["use"], SAW_USE);
    mark_all(&mut table, &["mut"], SAW_MUT);
    mark_all(&mut table, &["leak"], SAW_LEAK);
    mark_all(&mut table, &["Vec", "StdVec"], SAW_VEC);
    mark_all(&mut table, &["for", "while", "loop"], SAW_LOOP);
    mark_all(&mut table, &["fn"], SAW_FN);
    mark_all(&mut table, &["struct"], SAW_STRUCT);
    mark_all(&mut table, &["trait"], SAW_TRAIT);
    mark_all(&mut table, &["match"], SAW_MATCH);
    mark_all(
        &mut table,
        &["Alloc", "Cx", "Heap", "Frame", "Fs", "Dir", "Clock", "Env", "Net", "Rng", "Out", "Allocator"],
        SAW_CAPABILITY,
    );
    mark_all(&mut table, &["query"], SAW_QUERY);
    mark_all(&mut table, &["RefCell", "Cell", "UnsafeCell"], SAW_CELL);
    mark_all(&mut table, &["Frame", "SharedBump", "Root"], SAW_ROOT_CTOR);
    mark_all(&mut table, &["const"], SAW_CONST);
    mark_all(&mut table, &["Duration"], SAW_DURATION);
    mark_all(&mut table, &["Hasher", "ContentId", "blake3", "Digest"], SAW_DIGEST);
    mark_all(&mut table, &["Hasher", "ContentId", "Source"], SAW_KEY_BUILDER);
    mark_all(&mut table, crate::rules::parallel_maps::MAP_SET_TYPES, SAW_MAP_SET);
    mark_all(&mut table, BUCKET_VEC_TYPES, SAW_BUCKET_VEC);
    mark_all(&mut table, &["too_many_arguments"], SAW_TOO_MANY_ARGS);
    mark_all(
        &mut table,
        &[
            "insert", "remove", "contains", "find", "position", "insert_shift", "remove_shift",
            "insert_slice_shift", "try_insert_slice_shift", "rposition", "any", "scan_for",
            "try_insert_shift", "rfind", "find_map", "all",
        ],
        SAW_LINEAR_OP,
    );
    mark_all(&mut table, &["is_ascii_control"], SAW_FMT_MAGIC);
    mark_all(
        &mut table,
        &[
            "Mutex", "RwLock", "Condvar", "Lock", "ReadLock", "RankedLock",
            "lock", "try_lock", "read", "try_read", "write", "try_write",
        ],
        SAW_SHARED_LOCK,
    );
    mark_all(&mut table, &["new", "with_capacity", "format", "to_string", "to_owned"], SAW_ALLOC_LOOP);
    mark_all(&mut table, &["LinkedList", "Box"], SAW_POINTER_CHASE);
    mark_all(&mut table, &["clone"], SAW_CLONE);
    mark_all(&mut table, &["len"], SAW_LEN);
    mark_all(&mut table, &["test", "constant_time", "lock_exception", "implicit_allocator"], SAW_ATTR_SPECIAL);
    mark_all(&mut table, &["zip"], SAW_ZIP);
    mark_all(
        &mut table,
        &["Pattern", "Regex", "RegexSet", "Glob", "Finder", "AhoCorasick"],
        SAW_COMPILE_PAT,
    );
    mark_all(&mut table, &["collect"], SAW_COLLECT);
    // Any word that starts a sequence pattern sets `SAW_SEQ`.
    let mut k = 0;
    while k < SEQS.len() {
        if let E::W(name) = SEQS[k].elems[0] {
            table[word_index(name)] |= SAW_SEQ;
        }
        k += 1;
    }
    table
};

/// Every word of `words` is one of [`WORDS`] (a compile error otherwise).
const fn all_in(words: &[&str]) -> bool {
    let mut at = 0;
    // Bounded: one turn per word given.
    while at < words.len() {
        word(words[at]);
        at += 1;
    }
    true
}

const _: () = assert!(all_in(&crate::engine::FORMAT_MACROS));

const W: u8 = SEQ_WORD_COUNT.to_le_bytes()[0];
/// `::`.
pub(crate) const SEP: u8 = W;
/// `.`, not part of `..`.
pub(crate) const DOT: u8 = W + 1;
/// `..` (and the first two dots of `...` or `..=`).
pub(crate) const DOTDOT: u8 = W + 2;
pub(crate) const OPEN: u8 = W + 3;
pub(crate) const CLOSE: u8 = W + 4;
/// `!`, not part of `!=`.
pub(crate) const BANG: u8 = W + 5;
/// `!=`.
pub(crate) const NE: u8 = W + 6;
pub(crate) const BRACE: u8 = W + 7;
pub(crate) const BAR: u8 = W + 8;
/// `<` (for turbofish `::<` sequences such as `mem::transmute::<`).
pub(crate) const LT: u8 = W + 9;
/// Any other token, a word no rule reads, and a hole: no sequence has it, so it ends every match.
pub(crate) const OTHER: u8 = W + 10;
/// The size of the compact `SEQ_DFA` alphabet (`SEQ_WORD_COUNT + 11 <= 255`).
pub(crate) const SYMS: usize = byte_index(OTHER) + 1;

const _: () = assert!(SEQ_WORD_COUNT + 11 <= byte_index(u8::MAX), "SEQ_DFA symbols fit in a u8");

/// One element of a sequence as it is written in the table.
#[derive(Clone, Copy, Debug)]
pub(crate) enum E {
    /// A word of [`SEQ_WORDS`].
    W(&'static str),
    /// A punctuation symbol ([`SEP`], [`DOT`], [`OPEN`], ..).
    P(u8),
}

/// What must hold around a matched sequence besides its tokens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Guard {
    /// Reject constructors resolved to capability collection bindings.
    GlobalHeap,
    None,
    /// The first token is not a method's name (after a `.` that is not `..`), nor a function's
    /// being declared (after `fn`).
    NotMethod,
    /// `loop {` whose braces hold no `break`, `return` or `?` (child items left out).
    Unbounded,
}

/// Where a finding's range starts and ends within the matched tokens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cut {
    /// From the first token to the last.
    Whole,
    /// Without the last token (the `(` of a call, the `{` of a loop, the word after `async`).
    DropLast,
    /// Without the first token (a method's `.`).
    DropFirst,
    /// Without the first and the last (a method's `.` and its call's `(`).
    Inner,
    /// Without a trailing `::<` turbofish opener (three tokens: `:`, `:`, `<`).
    DropTurbo,
}

/// The argument a finding of a sequence carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArgOf {
    None,
    /// The row of [`SEQS`]: the message reads its `instead`.
    Row,
    /// The first token's range (a macro's name).
    FirstToken,
}

/// One sequence some rule looks for, and what its finding is.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Seq {
    pub(crate) elems: &'static [E],
    /// The finding's template, which names its rule: a sequence of a rule not enabled is read
    /// past.
    pub(crate) template: Template,
    pub(crate) guard: Guard,
    pub(crate) cut: Cut,
    pub(crate) arg: ArgOf,
    /// What to write instead, set in the message after the matched text (`bstd::cap::Vec::from_slice(values)`).
    pub(crate) instead: &'static str,
}

const fn s(elems: &'static [E], template: Template, guard: Guard, cut: Cut, arg: ArgOf, instead: &'static str) -> Seq {
    Seq { elems, template, guard, cut, arg, instead }
}

use ArgOf::{FirstToken, Row};
use Cut::{DropFirst, DropLast, DropTurbo, Inner, Whole};
use E::{P, W as Wd};
use Guard::{NotMethod, Unbounded};

/// No guard: the tokens decide (`Guard::None`, named apart from `ArgOf::None`).
const fn none() -> Guard {
    Guard::None
}

/// Every sequence of every sequence rule. The order is the rows' numbers (an [`ArgOf::Row`]
/// argument), so a row is only ever added at the end; a change to a row's tokens raises its
/// rule's version.
pub(crate) const SEQS: &[Seq] = &[
    // ---- stops: the macros that stop the program (`.unwrap()`, `.expect(` and `[i]` stay in the pass).
    s(&[Wd("panic"), P(BANG)], Template::StopPanic, NotMethod, Whole, ArgOf::None, ""),
    s(&[Wd("unreachable"), P(BANG)], Template::StopUnreachable, NotMethod, Whole, ArgOf::None, ""),
    s(&[Wd("todo"), P(BANG)], Template::StopTodo, NotMethod, Whole, ArgOf::None, ""),
    s(&[Wd("unimplemented"), P(BANG)], Template::StopUnimplemented, NotMethod, Whole, ArgOf::None, ""),
    // ---- format-macro.
    s(&[Wd("format"), P(BANG)], Template::FormatMacro, NotMethod, Whole, FirstToken, ""),
    s(&[Wd("format_args"), P(BANG)], Template::FormatMacro, NotMethod, Whole, FirstToken, ""),
    s(&[Wd("write"), P(BANG)], Template::FormatMacro, NotMethod, Whole, FirstToken, ""),
    s(&[Wd("writeln"), P(BANG)], Template::FormatMacro, NotMethod, Whole, FirstToken, ""),
    s(&[Wd("print"), P(BANG)], Template::FormatMacro, NotMethod, Whole, FirstToken, ""),
    s(&[Wd("println"), P(BANG)], Template::FormatMacro, NotMethod, Whole, FirstToken, ""),
    s(&[Wd("eprint"), P(BANG)], Template::FormatMacro, NotMethod, Whole, FirstToken, ""),
    s(&[Wd("eprintln"), P(BANG)], Template::FormatMacro, NotMethod, Whole, FirstToken, ""),
    // ---- ambient-heap: the process's heap reached for.
    s(&[Wd("Alloc"), P(SEP), Wd("global"), P(OPEN)], Template::HeapReach, none(), DropLast, Row, "`using alloc: Alloc<'_>` supplied by the entry"),
    s(&[Wd("SharedAlloc"), P(SEP), Wd("global"), P(OPEN)], Template::HeapReach, none(), DropLast, Row, "a `SharedAlloc<'_>` parameter handed down from the entry"),
    s(&[Wd("Heap"), P(SEP), Wd("process"), P(OPEN)], Template::HeapReach, none(), DropLast, Row, "`using alloc: Alloc<'_>` supplied by the entry"),
    s(&[Wd("testing"), P(SEP), Wd("heap"), P(OPEN)], Template::HeapReach, none(), DropLast, Row, "`using alloc: Alloc<'_>` outside test code"),
    // ---- ambient-heap: std's heap with no allocator named.
    s(&[Wd("Vec"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("Vec"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("Box"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("String"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("String"), P(SEP), Wd("from"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("Rc"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("Arc"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("vec"), P(BANG)], Template::HeapMacro, NotMethod, Whole, Row, "`bstd::cap::Vec::from_slice(values)` or `Vec::from_elem(value, n)` with `using alloc: Alloc<'_>`"),
    s(&[Wd("format"), P(BANG)], Template::HeapMacro, NotMethod, Whole, Row, "`blaze_own::format_into!` with the caller's output buffer"),
    s(&[P(DOT), Wd("to_string"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "`blaze_own::format_into!` with the caller's output buffer or `bstd::cap::String::from_str(text)` for text"),
    s(&[P(DOT), Wd("to_owned"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "`bstd::cap::String::from_str(text)` or `bstd::cap::Vec::from_slice(values)` with `using alloc: Alloc<'_>`"),
    s(&[P(DOT), Wd("to_vec"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "`bstd::cap::Vec::from_slice(values)` with `using alloc: Alloc<'_>`"),
    // ---- no-async.
    s(&[Wd("async"), Wd("fn")], Template::Async, none(), DropLast, ArgOf::None, ""),
    s(&[Wd("async"), Wd("unsafe")], Template::Async, none(), DropLast, ArgOf::None, ""),
    s(&[Wd("async"), Wd("move")], Template::Async, none(), DropLast, ArgOf::None, ""),
    s(&[Wd("async"), P(BRACE)], Template::Async, none(), DropLast, ArgOf::None, ""),
    s(&[Wd("async"), P(BAR)], Template::Async, none(), DropLast, ArgOf::None, ""),
    s(&[P(DOT), Wd("await")], Template::Await, none(), DropFirst, ArgOf::None, ""),
    // ---- ambient-read.
    s(&[Wd("Instant"), P(SEP), Wd("now"), P(OPEN)], Template::ReadClock, none(), DropLast, Row, "a clock passed in"),
    s(&[Wd("SystemTime"), P(SEP), Wd("now"), P(OPEN)], Template::ReadClock, none(), DropLast, Row, "a clock passed in"),
    s(&[Wd("env"), P(SEP), Wd("var"), P(OPEN)], Template::ReadEnv, none(), DropLast, Row, "the environment read once at the entry and passed in"),
    s(&[Wd("env"), P(SEP), Wd("vars"), P(OPEN)], Template::ReadEnv, none(), DropLast, Row, "the environment read once at the entry and passed in"),
    s(&[Wd("env"), P(SEP), Wd("args"), P(OPEN)], Template::ReadEnv, none(), DropLast, Row, "the arguments parsed at the entry and passed in"),
    s(&[Wd("env"), P(SEP), Wd("current_dir"), P(OPEN)], Template::ReadEnv, none(), DropLast, Row, "a directory passed in"),
    s(&[Wd("thread_rng"), P(OPEN)], Template::ReadRandom, NotMethod, DropLast, Row, "a seeded generator passed in"),
    s(&[Wd("HashMap"), P(SEP), Wd("new"), P(OPEN)], Template::ReadHashSeed, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Map::with_hasher(hasher)` with a caller-supplied hasher"),
    s(&[Wd("HashMap"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::ReadHashSeed, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Map::with_hasher(hasher)` with a caller-supplied hasher"),
    s(&[Wd("HashMap"), P(SEP), Wd("default"), P(OPEN)], Template::ReadHashSeed, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Map::with_hasher(hasher)` with a caller-supplied hasher"),
    s(&[Wd("HashSet"), P(SEP), Wd("new"), P(OPEN)], Template::ReadHashSeed, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Set::with_hasher(hasher)` with a caller-supplied hasher"),
    s(&[Wd("HashSet"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::ReadHashSeed, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Set::with_hasher(hasher)` with a caller-supplied hasher"),
    s(&[Wd("HashSet"), P(SEP), Wd("default"), P(OPEN)], Template::ReadHashSeed, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Set::with_hasher(hasher)` with a caller-supplied hasher"),
    s(&[Wd("RandomState"), P(SEP), Wd("new"), P(OPEN)], Template::ReadHashSeed, none(), DropLast, Row, "a seed passed in"),
    s(&[Wd("RandomState"), P(SEP), Wd("default"), P(OPEN)], Template::ReadHashSeed, none(), DropLast, Row, "a seed passed in"),
    s(&[Wd("process"), P(SEP), Wd("exit"), P(OPEN)], Template::ReadProcess, none(), DropLast, Row, "an exit status returned to the entry"),
    s(&[Wd("process"), P(SEP), Wd("id"), P(OPEN)], Template::ReadProcess, none(), DropLast, Row, "the process's facts passed in from the entry"),
    // ---- left-undone.
    s(&[Wd("todo"), P(BANG)], Template::UndoneTodo, NotMethod, Whole, ArgOf::None, ""),
    s(&[Wd("unimplemented"), P(BANG)], Template::UndoneUnimplemented, NotMethod, Whole, ArgOf::None, ""),
    s(&[Wd("dbg"), P(BANG)], Template::UndoneDbg, NotMethod, Whole, ArgOf::None, ""),
    s(&[Wd("unreachable"), P(BANG), P(OPEN), P(CLOSE)], Template::UndoneUnreachable, NotMethod, Whole, ArgOf::None, ""),
    // ---- unbounded-wait.
    s(&[P(DOT), Wd("recv"), P(OPEN), P(CLOSE)], Template::WaitCall, none(), DropFirst, Row, "`recv_timeout` or a wait through `blaze_core::wait` with a deadline"),
    s(&[P(DOT), Wd("join"), P(OPEN), P(CLOSE)], Template::WaitCall, none(), DropFirst, Row, "a join with a deadline"),
    s(&[P(DOT), Wd("wait"), P(OPEN), P(CLOSE)], Template::WaitCall, none(), DropFirst, Row, "a wait with a deadline (`blaze_core::wait`)"),
    s(&[P(DOT), Wd("lock"), P(OPEN), P(CLOSE)], Template::WaitCall, none(), DropFirst, Row, "`bstd::sync::Lock::lock` with a deadline-bound `Cx`"),
    s(&[Wd("loop"), P(BRACE)], Template::WaitLoop, Unbounded, DropLast, ArgOf::None, ""),
    // ---- ambient-hasher (D125, D126): std's tables and hashers, whose hasher is not written.
    s(&[Wd("collections"), P(SEP), Wd("HashMap")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Map::with_hasher(FixedState)`"),
    s(&[Wd("collections"), P(SEP), Wd("HashSet")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Set::with_hasher(FixedState)`"),
    s(&[Wd("hash_map"), P(SEP), Wd("RandomState")], Template::HasherStd, none(), Whole, Row, "`FixedState`, or a `SipKey` from `Io::sip_key` for keys an outsider picks"),
    s(&[Wd("hash_map"), P(SEP), Wd("DefaultHasher")], Template::HasherStd, none(), Whole, Row, "`FixedState`, or a `SipKey` from `Io::sip_key` for keys an outsider picks"),
    s(&[Wd("hash"), P(SEP), Wd("RandomState")], Template::HasherStd, none(), Whole, Row, "`FixedState`, or a `SipKey` from `Io::sip_key` for keys an outsider picks"),
    s(&[Wd("hash"), P(SEP), Wd("DefaultHasher")], Template::HasherStd, none(), Whole, Row, "`FixedState`, or a `SipKey` from `Io::sip_key` for keys an outsider picks"),
    s(&[Wd("hashbrown"), P(SEP), Wd("HashMap")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Map::with_hasher(FixedState)`"),
    s(&[Wd("hashbrown"), P(SEP), Wd("HashSet")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Set::with_hasher(FixedState)`"),
    // ---- ambient-hasher: the constructors that build the hasher from `Default`.
    s(&[Wd("HashMap"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Map::with_hasher(FixedState)`"),
    s(&[Wd("HashMap"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Map::with_capacity_and_hasher(n, FixedState)`"),
    s(&[Wd("HashMap"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Map::with_hasher(FixedState)`, then `insert` each entry"),
    s(&[Wd("HashSet"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Set::with_hasher(FixedState)`"),
    s(&[Wd("HashSet"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Set::with_capacity_and_hasher(n, FixedState)`"),
    s(&[Wd("HashSet"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Set::with_hasher(FixedState)`, then `insert` each entry"),
    s(&[Wd("IndexMap"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::OrderMap::with_hasher(FixedState)`"),
    s(&[Wd("IndexMap"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::OrderMap::with_capacity_and_hasher(n, FixedState)`"),
    s(&[Wd("IndexMap"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::OrderMap::with_hasher(FixedState)`, then `insert` each entry"),
    s(&[Wd("IndexSet"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::OrderSet::with_hasher(FixedState)`"),
    s(&[Wd("IndexSet"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::OrderSet::with_capacity_and_hasher(n, FixedState)`"),
    s(&[Wd("IndexSet"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::OrderSet::with_hasher(FixedState)`, then `insert` each entry"),
    s(&[Wd("ByHash"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Map::with_hasher(BuildKeyHasher::default())`"),
    s(&[Wd("ByHash"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Map::with_capacity_and_hasher(n, BuildKeyHasher::default())`"),
    s(&[Wd("ByHash"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Map::with_hasher(BuildKeyHasher::default())`, then `insert` each entry"),
    s(&[Wd("ByHashSet"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Set::with_hasher(BuildKeyHasher::default())`"),
    s(&[Wd("ByHashSet"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Set::with_capacity_and_hasher(n, BuildKeyHasher::default())`"),
    s(&[Wd("ByHashSet"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`bstd::cap::Set::with_hasher(BuildKeyHasher::default())`, then `insert` each entry"),
    // ---- ambient-hasher (strengthened): third-party default-hasher maps/sets and bare constructors.
    s(&[Wd("rustc_hash"), P(SEP), Wd("FxHashMap")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Map::with_hasher(FixedState)`"),
    s(&[Wd("rustc_hash"), P(SEP), Wd("FxHashSet")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Set::with_hasher(FixedState)`"),
    s(&[Wd("ahash"), P(SEP), Wd("AHashMap")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Map::with_hasher(FixedState)`"),
    s(&[Wd("ahash"), P(SEP), Wd("AHashSet")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Set::with_hasher(FixedState)`"),
    s(&[Wd("foldhash"), P(SEP), Wd("HashMap")], Template::HasherStd, none(), Whole, Row, "`bstd::cap::Map::with_hasher(FixedState)`"),
    s(&[Wd("HashMap"), P(SEP), Wd("new"), P(OPEN)], Template::HasherDefault, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Map::with_hasher(FixedState)`"),
    s(&[Wd("HashSet"), P(SEP), Wd("new"), P(OPEN)], Template::HasherDefault, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Set::with_hasher(FixedState)`"),
    s(&[Wd("HashMap"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HasherDefault, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Map::with_capacity_and_hasher(n, FixedState)`"),
    // ---- ambient-heap (strengthened): additional std constructors and allocating methods.
    s(&[Wd("BTreeMap"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("BTreeSet"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("VecDeque"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("VecDeque"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("BinaryHeap"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("String"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("Box"), P(SEP), Wd("pin"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[P(DOT), Wd("into_boxed_slice"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "a slice owned in the caller's allocator"),
    s(&[P(DOT), Wd("into_boxed_str"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "a string owned in the caller's allocator"),
    // ---- raw-sync: std / parking_lot / dashmap / mpsc primitives.
    s(&[Wd("sync"), P(SEP), Wd("Mutex")], Template::RawSync, none(), Whole, Row, "partitioned ownership or a ranked `bstd::sync::RankedLock`"),
    s(&[Wd("sync"), P(SEP), Wd("RwLock")], Template::RawSync, none(), Whole, Row, "`bstd::sync::Swap` for read-mostly snapshots"),
    s(&[Wd("sync"), P(SEP), Wd("Condvar")], Template::RawSync, none(), Whole, Row, "a deadline-bounded wait (`blaze_core::wait`)"),
    s(&[Wd("sync"), P(SEP), Wd("Barrier")], Template::RawSync, none(), Whole, Row, "`bstd::sync::Barrier` with task deadlines"),
    s(&[Wd("parking_lot"), P(SEP), Wd("Mutex")], Template::RawSync, none(), Whole, Row, "partitioned ownership or a ranked `bstd::sync::RankedLock`"),
    s(&[Wd("parking_lot"), P(SEP), Wd("RwLock")], Template::RawSync, none(), Whole, Row, "`bstd::sync::Swap` for read-mostly snapshots"),
    s(&[Wd("parking_lot"), P(SEP), Wd("Condvar")], Template::RawSync, none(), Whole, Row, "a deadline-bounded wait (`blaze_core::wait`)"),
    s(&[Wd("dashmap"), P(SEP), Wd("DashMap")], Template::RawSync, none(), Whole, Row, "partitioned ownership or a named `SharedMap` with a D179 reason"),
    s(&[Wd("mpsc"), P(SEP), Wd("channel"), P(OPEN)], Template::RawSync, none(), DropLast, Row, "a bounded channel (`bstd::sync::chan::bounded`)"),
    s(&[Wd("mpsc"), P(SEP), Wd("sync_channel"), P(OPEN)], Template::RawSync, none(), DropLast, Row, "a bounded channel (`bstd::sync::chan::bounded`)"),
    // ---- blocking-on-pool: OS thread blocking / spawning / spinning on a pool.
    s(&[Wd("thread"), P(SEP), Wd("sleep"), P(OPEN)], Template::BlockingOnPool, none(), DropLast, Row, "a deadline or timer on the driver rather than blocking a pool thread"),
    s(&[Wd("thread"), P(SEP), Wd("spawn"), P(OPEN)], Template::BlockingOnPool, none(), DropLast, Row, "work submitted to the scheduler pool rather than spawning an OS thread"),
    s(&[Wd("thread"), P(SEP), Wd("scope"), P(OPEN)], Template::BlockingOnPool, none(), DropLast, Row, "structured work on the scheduler pool rather than OS-thread scoping"),
    s(&[Wd("thread"), P(SEP), Wd("yield_now"), P(OPEN)], Template::BlockingOnPool, none(), DropLast, Row, "returning to the scheduler rather than yielding the OS thread"),
    s(&[Wd("thread"), P(SEP), Wd("park"), P(OPEN)], Template::BlockingOnPool, none(), DropLast, Row, "a bounded wait through the scheduler rather than parking the OS thread"),
    s(&[Wd("thread"), P(SEP), Wd("available_parallelism"), P(OPEN)], Template::BlockingOnPool, none(), DropLast, Row, "the pool's configured worker count passed in"),
    s(&[Wd("hint"), P(SEP), Wd("spin_loop"), P(OPEN)], Template::BlockingOnPool, none(), DropLast, Row, "a bounded wait rather than busy-spinning on a pool thread"),
    // ---- transmute: raw bit reinterpretation.
    s(&[Wd("mem"), P(SEP), Wd("transmute"), P(OPEN)], Template::Transmute, none(), DropLast, Row, "a safe `bstd::pod` / `blaze_own::pod` conversion (`pod::cast`, `pod::cast_slice`, `pod::bytes_of`, `pod::from_bytes`, `CheckedBitPattern`) or `from_ne_bytes`/`to_bits`"),
    s(&[Wd("mem"), P(SEP), Wd("transmute"), P(SEP), P(LT)], Template::Transmute, none(), DropTurbo, Row, "a safe `bstd::pod` / `blaze_own::pod` conversion (`pod::cast`, `pod::cast_slice`, `pod::bytes_of`, `pod::from_bytes`, `CheckedBitPattern`) or `from_ne_bytes`/`to_bits`"),
    s(&[Wd("mem"), P(SEP), Wd("transmute_copy"), P(OPEN)], Template::Transmute, none(), DropLast, Row, "a safe `bstd::pod` / `blaze_own::pod` conversion (`pod::pod_read_unaligned`, `pod::cast`, `CheckedBitPattern`) or `from_ne_bytes`"),
    s(&[Wd("mem"), P(SEP), Wd("transmute_copy"), P(SEP), P(LT)], Template::Transmute, none(), DropTurbo, Row, "a safe `bstd::pod` / `blaze_own::pod` conversion (`pod::pod_read_unaligned`, `pod::cast`, `CheckedBitPattern`) or `from_ne_bytes`"),
    // Hash constructors also match the seed and hasher rules, which can run independently.
    s(&[Wd("HashSet"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("HashSet"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("HashSet"), P(SEP), Wd("default"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("HashMap"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("HashMap"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("HashMap"), P(SEP), Wd("default"), P(OPEN)], Template::HeapConstructor, Guard::GlobalHeap, DropLast, ArgOf::None, ""),
    s(&[Wd("HashSet"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HasherDefault, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Set::with_capacity_and_hasher(n, FixedState)`"),
    s(&[Wd("HashSet"), P(SEP), Wd("default"), P(OPEN)], Template::HasherDefault, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Set::with_hasher(FixedState)`"),
    s(&[Wd("HashMap"), P(SEP), Wd("default"), P(OPEN)], Template::HasherDefault, Guard::GlobalHeap, DropLast, Row, "`bstd::cap::Map::with_hasher(FixedState)`"),
];

/// The symbols of `seq`.
const fn pattern(seq: &Seq) -> TokenPattern {
    assert!(!seq.elems.is_empty() && seq.elems.len() <= LIVE, "a sequence of 1 to LIVE symbols");
    let mut out = TokenPattern::EMPTY;
    let mut at = 0;
    // Bounded: one turn per element, LIVE at most.
    while at < seq.elems.len() {
        out.syms[at] = match seq.elems[at] {
            E::W(name) => {
                let w = word_index(name);
                assert!(w < SEQ_WORD_COUNT, "sequence word must reside in SEQ_WORDS");
                w.to_le_bytes()[0]
            }
            E::P(sym) => {
                assert!(sym >= SEP && sym < OTHER, "a punctuation symbol");
                sym
            }
        };
        at += 1;
    }
    out.len = seq.elems.len().to_le_bytes()[0];
    out
}

pub(crate) const N_SEQS: usize = SEQS.len();

/// [`SEQS`] as symbols, row for row.
pub(crate) const PATTERNS: [TokenPattern; N_SEQS] = {
    let mut out = [TokenPattern::EMPTY; N_SEQS];
    let mut at = 0;
    // Bounded: one turn per row.
    while at < N_SEQS {
        out[at] = pattern(&SEQS[at]);
        at += 1;
    }
    out
};

/// Exact token span length of each sequence in [`SEQS`] (`::`, `..`, and `!=` span 2 tokens each,
/// every other element spans 1 token), allowing single-state Aho-Corasick matching to recover
/// the start token index in O(1) (`first = last + 1 - SEQ_TOK_LEN[row]`).
pub(crate) const SEQ_TOK_LEN: [u8; N_SEQS] = {
    let mut out = [0u8; N_SEQS];
    let mut k = 0;
    // Bounded: one turn per row.
    while k < N_SEQS {
        let elems = SEQS[k].elems;
        let mut len = 0u8;
        let mut e = 0;
        while e < elems.len() {
            len += match elems[e] {
                E::P(sym) if sym == SEP || sym == DOTDOT || sym == NE => 2,
                E::W(_) | E::P(_) => 1,
            };
            e += 1;
        }
        out[k] = len;
        k += 1;
    }
    out
};

const DFA_DIMS: TokenDfaDims = token_dfa_dims::<SYMS>(&PATTERNS);
pub(crate) const DFA_CLASSES: usize = DFA_DIMS.classes;
pub(crate) const DFA_STATES: usize = DFA_DIMS.states;
pub(crate) const DFA_INTERIOR: usize = DFA_DIMS.interior;
pub(crate) const DFA_COMB: usize = DFA_DIMS.comb;

/// The one L1-resident equivalence-class + Tarjan-Yao comb-compressed Aho-Corasick DFA of every
/// sequence rule, compiled at `const` time via `bstd::automaton::compile_token_dfa`.
pub(crate) static SEQ_DFA: TokenDfa<SYMS, DFA_CLASSES, DFA_STATES, DFA_INTERIOR, DFA_COMB, N_SEQS> =
    compile_token_dfa(&PATTERNS);

pub(crate) const WAVE1_SEQUENCE_MASK: [u128; N_SEQS] = {
    let mut masks = [0; N_SEQS];
    let mut row = 0;
    while row < N_SEQS {
        if matches!(SEQS[row].template, Template::FormatMacro) {
            masks[row] = crate::wave1::FORMAT_SEQUENCE_MASK;
        }
        row += 1;
    }
    masks
};

const _: () = assert!(
    core::mem::size_of::<TokenDfa<SYMS, DFA_CLASSES, DFA_STATES, DFA_INTERIOR, DFA_COMB, N_SEQS>>() <= 16_384,
    "SEQ_DFA must fit within the 16 KB L1 cache budget"
);

/// Compile-time proof that `Pass::sequences` and `Pass::lex_run` only need to treat `K::Ident`
/// words and `K::P(b'.')` as sequence starters when no match is live.
const _: () = {
    let mut i = 0;
    while i < SEQS.len() {
        if let E::P(sym) = SEQS[i].elems[0] {
            assert!(sym == DOT, "only DOT punctuation may start a sequence pattern");
        }
        i += 1;
    }
};
