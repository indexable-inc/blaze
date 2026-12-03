//! The words the rules read and the token sequences they look for, as tables fixed when the
//! crate compiles: the word table is a branchless 2-word multiplicative perfect hash (two
//! 8-byte register loads, one multiply, and one register compare — zero `memcmp` loop), so an
//! identifier's word number costs one probe while lexing; the sequences compile at `const` time
//! via [`bstd::automaton::compile_token_dfa`] into one L1-resident equivalence-class +
//! comb-compressed Aho-Corasick [`bstd::automaton::TokenDfa`] (`<= 16 KB`), stepped inside the
//! single streaming walk pass.
//!
//! A symbol is a word's number (its index in [`WORDS`]), or one of the punctuation symbols after
//! them. `::`, `..` and `!=` are one symbol each, so `. await` never matches `..await` and
//! `todo !` never matches `todo != x`. Whitespace and comments are not tokens, so a sequence
//! matches across them; a child item (a hole) is [`OTHER`], so no sequence matches across one.

use bstd::automaton::{TokenDfa, TokenDfaDims, TokenPattern, compile_token_dfa, token_dfa_dims};

use crate::{RENAMES, Template};

/// Longest sequence pattern length in symbols (re-exported for differential tests).
pub(crate) const LIVE: usize = 8;

/// Every word a rule compares a token with: the words the pass dispatches on (`fn`, `impl`,
/// `unsafe`, ..), the rules' word tables (collections, formatting macros, renamed methods),
/// the words of the sequences, and every fused module / pass trigger word. A word not here is
/// no rule's: the pass reads it only as a possible recursive call (`Pass::on_word`). The checks
/// below make leaving one out a compile error.
pub(crate) const WORDS: &[&str] = &[
    // The pass's own dispatch (engine.rs `on_word`).
    "use", "as", "clone", "Global", "fn", "type", "impl", "trait", "mod", "for", "self", "unwrap", "expect", "panic",
    "unreachable", "todo", "unimplemented", "std", "alloc", "unsafe", "struct", "enum", "union",
    // Collections (`COLLECTIONS`), formatting macros (`FORMAT_MACROS`).
    "Vec", "Box", "String", "Rc", "Arc", "BTreeMap", "BTreeSet", "VecDeque", "BinaryHeap", "HashMap", "HashSet", "format",
    "format_args", "write", "writeln", "print", "println", "eprint", "eprintln",
    // Renamed methods (`RENAMES`).
    "insert", "remove", "swap_remove", "insert_many", "try_insert_many", "contains", "position",
    // The sequences.
    "Alloc", "global", "SharedAlloc", "Heap", "process", "testing", "heap", "new", "with_capacity", "from", "vec",
    "to_string", "to_owned", "to_vec", "async", "move", "await", "Instant", "now", "SystemTime", "env", "var", "vars",
    "args", "current_dir", "thread_rng", "RandomState", "default", "exit", "id", "dbg", "recv", "join", "wait", "lock",
    "loop", "collections", "hash_map", "hash", "hashbrown", "DefaultHasher", "new_in", "with_capacity_in",
    "from_iter_in", "IndexMap", "IndexSet", "ByHash", "ByHashSet",
    // `process-static` (engine.rs `STATIC_WORDS`) and `sans-io-core` (`SANS_IO_WORDS`), which
    // the pass dispatches on; their other words are above.
    "static", "thread_local", "fs", "net", "io", "os", "thread", "File", "TcpStream", "TcpListener", "UdpSocket", "libc",
    "rustix", "block_on",
    // `lock-without-reason` (engine.rs `LOCK_TYPES`): its constructors' words are compared as
    // text after the type and `::`, and `new` and `new_in` are above.
    "Lock", "ReadLock", "RwLock", "RankedLock", "SharedMap",
    // `workspace-unsafe` and `seqcst-unexplained`.
    "extern", "Ordering", "SeqCst",
    // `raw-sync`.
    "sync", "Mutex", "Condvar", "Barrier", "parking_lot", "dashmap", "DashMap", "mpsc", "channel", "sync_channel",
    // `blocking-on-pool`.
    "sleep", "spawn", "scope", "yield_now", "park", "available_parallelism", "hint", "spin_loop",
    // `transmute`.
    "mem", "transmute", "transmute_copy",
    // Strengthened `ambient-hasher` and `ambient-heap`.
    "rustc_hash", "FxHashMap", "FxHashSet", "ahash", "AHashMap", "AHashSet", "foldhash", "pin", "into_boxed_slice",
    "into_boxed_str",
    // `mut-ref` (`&mut` / `ref mut` -> `&uniq` / `ref uniq`) and `mut-for-uniq-borrow` (`let mut`).
    "mut", "ref", "let", "uniq",
    // `magic-slice-len` (`.get(0..3) == Some(..)`, `.get(at..at + 2)`, `.starts_with(..)` + advance).
    "get", "starts_with", "Some", "is_some_and", "try_into",
    // `manual-slice-idioms` (`.len() == 0`, `for i in 0..xs.len()`, `.find(..)` + slice) and `test-ambient-leak`.
    "len", "find", "in", "crate", "true", "false",
    // Unified `saw`-pass triggers (`io_ref`, `heap_leak`, `parallel_vecs`, `linear_in_loop`).
    "Io", "leak", "AVec", "while", "StdVec",
    // Unified formerly-`NO_WORD` dispatch checks in `Pass::on_word`.
    "match", "proc_macro", "proc_macro_derive", "proc_macro_attribute", "blaze_sys",
    "no_mangle", "export_name", "link_section", "asm", "global_asm", "naked_asm",
    // Fused module rule dispatch & trigger words (`rules/*.rs`).
    // `discarded_error` (`let` and `try_into` above).
    "ok", "_", "Err", "if", "is_ok", "is_err", "unwrap_or_else", "map_or_else", "or_else",
    "try_from", "parse", "from_str_radix", "from_utf8",
    // `host_target_fact`.
    "cfg", "cfg_attr",
    // `core_assert_eq`.
    "assert_eq", "assert_ne", "debug_assert_eq", "debug_assert_ne",
    // `query_option` (`trait` above).
    "query",
    // `thread_bound_cache` (`struct` above).
    "RefCell", "Cell", "UnsafeCell",
    // `freestanding_bound` (`Frame` shared with `capability_shadowed`).
    "Frame", "SharedBump", "Root", "Duration", "const",
    // `raw_key_bytes`.
    "Hasher", "ContentId", "blake3", "Digest",
    // `capability_shadowed` (`Alloc`, `Heap`, `Frame` above).
    "Cx", "Fs", "Dir", "Clock", "Env", "Net", "Rng", "Out", "Allocator",
    // `parallel_maps` (`ByHash`, `HashMap`, `BTreeMap`, `HashSet` above).
    "UnmanagedMap", "FrameMap", "UnmanagedSet", "FrameSet",
    // `parallel_buckets` (`Vec`, `AVec` above).
    "UnmanagedVec", "FrameVec", "SVec",
    // `no_expect_many_args`.
    "too_many_arguments",
    // `path_by_spelling` (`match`, `const`, `static`, `starts_with`, `contains` above).
    "matches", "ends_with", "strip_prefix", "strip_suffix",
    // `linear_in_loop` (`insert`, `remove`, `contains`, `find`, `position` above).
    "insert_shift", "remove_shift", "insert_slice_shift", "try_insert_slice_shift",
    "rposition", "any", "scan_for",
    // `pointer_chasing_collection` (`Box` above).
    "LinkedList",
];

/// A token that is no word of [`WORDS`].
pub(crate) const NO_WORD: u8 = u8::MAX;

/// Sentinel index in [`WORD_ENTRIES`] for empty slots in [`WORD_SLOTS`] (`len == 0`, which no
/// looked-up identifier ever has, so empty slots reject without branching).
const EMPTY_WORD_ENTRY: u8 = WORDS.len() as u8;

const _: () = assert!(WORDS.len() < NO_WORD as usize, "word numbers fit a byte below NO_WORD");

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
    let mut w = 0u64;
    let mut i = 0;
    while i < bytes.len() {
        w |= (bytes[i] as u64) << (8 * i);
        i += 1;
    }
    w
}

#[inline(always)]
const fn read_u64_le_const(bytes: &[u8], at: usize) -> u64 {
    (bytes[at] as u64)
        | ((bytes[at + 1] as u64) << 8)
        | ((bytes[at + 2] as u64) << 16)
        | ((bytes[at + 3] as u64) << 24)
        | ((bytes[at + 4] as u64) << 32)
        | ((bytes[at + 5] as u64) << 40)
        | ((bytes[at + 6] as u64) << 48)
        | ((bytes[at + 7] as u64) << 56)
}

#[inline(always)]
const fn word_windows_const(bytes: &[u8]) -> (u64, u64, u64) {
    let len = bytes.len();
    if len <= 8 {
        (window_short(bytes), 0, 0)
    } else if len <= 16 {
        (read_u64_le_const(bytes, 0), read_u64_le_const(bytes, len - 8), 0)
    } else {
        (read_u64_le_const(bytes, 0), read_u64_le_const(bytes, len - 8), read_u64_le_const(bytes, 8))
    }
}

const WORD_SLOTS_LEN: usize = 4096;
const WORD_SLOT_SHIFT: u32 = 64 - WORD_SLOTS_LEN.trailing_zeros();

#[inline(always)]
const fn word_slot(w0: u64, w1: u64, len: usize, multiplier: u64) -> usize {
    ((w0 ^ w1.rotate_left(13) ^ (len as u64)).wrapping_mul(multiplier) >> WORD_SLOT_SHIFT) as usize
}

/// First odd multiplier in a fixed LCG sequence that sends every word of [`WORDS`] to its own
/// slot in [`WORD_SLOTS`].
#[expect(
    blaze::retry,
    reason = "not a retry: `tries` bounds a compile-time search over multipliers, and the bound's assert fails the build"
)]
const WORD_MULTIPLIER: u64 = {
    let mut multiplier: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut tries = 0;
    loop {
        assert!(tries < 100_000, "no perfect multiplier for WORDS");
        let mut taken = [false; WORD_SLOTS_LEN];
        let mut i = 0;
        while i < WORDS.len() {
            let bytes = WORDS[i].as_bytes();
            let (w0, w1, _) = word_windows_const(bytes);
            let slot = word_slot(w0, w1, bytes.len(), multiplier);
            if taken[slot] {
                break;
            }
            taken[slot] = true;
            i += 1;
        }
        if i == WORDS.len() {
            break multiplier;
        }
        multiplier = multiplier
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407)
            | 1;
        tries += 1;
    }
};

#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct WordEntry {
    w0: u64,
    w1: u64,
}

static WORD_SLOTS: [u8; WORD_SLOTS_LEN] = {
    let mut slots = [EMPTY_WORD_ENTRY; WORD_SLOTS_LEN];
    let mut i = 0;
    while i < WORDS.len() {
        let bytes = WORDS[i].as_bytes();
        let (w0, w1, _) = word_windows_const(bytes);
        slots[word_slot(w0, w1, bytes.len(), WORD_MULTIPLIER)] = i as u8;
        i += 1;
    }
    slots
};

static WORD_ENTRIES: [WordEntry; WORDS.len() + 1] = {
    let mut entries = [WordEntry { w0: 0, w1: 0 }; WORDS.len() + 1];
    let mut i = 0;
    while i < WORDS.len() {
        let (w0, w1, _) = word_windows_const(WORDS[i].as_bytes());
        entries[i] = WordEntry { w0, w1 };
        i += 1;
    }
    entries
};

static WORD_LEN: [u8; WORDS.len() + 1] = {
    let mut lens = [0u8; WORDS.len() + 1];
    let mut i = 0;
    while i < WORDS.len() {
        lens[i] = WORDS[i].len() as u8;
        i += 1;
    }
    lens
};

static WORD_W2: [u64; WORDS.len() + 1] = {
    let mut w2s = [0u64; WORDS.len() + 1];
    let mut i = 0;
    while i < WORDS.len() {
        let (_, _, w2) = word_windows_const(WORDS[i].as_bytes());
        w2s[i] = w2;
        i += 1;
    }
    w2s
};

/// Branchless 2-word multiplicative perfect-hash lookup of `bytes[start..start + len]` in
/// [`WORDS`]. Reads two 8-byte little-endian windows, performs one multiply + shift, and verifies
/// with one register comparison (plus a third 8-byte word only when `len > 16`) — zero `memcmp`.
#[inline]
pub(crate) fn lookup_word_in(bytes: &[u8], start: usize, len: usize) -> u8 {
    if len == 0 || len > MAX_WORD_LEN {
        return NO_WORD;
    }
    let tail_at = start + len.saturating_sub(8);
    let (w0, w1) = if start + 8 <= bytes.len() && tail_at + 8 <= bytes.len() {
        let first8 = match bytes[start..].first_chunk::<8>() {
            Some(c) => *c,
            None => return NO_WORD,
        };
        let last8 = match bytes[tail_at..].first_chunk::<8>() {
            Some(c) => *c,
            None => return NO_WORD,
        };
        let w0 = u64::from_le_bytes(first8) & (u64::MAX >> (8usize.saturating_sub(len) << 3));
        let w1 = if len > 8 { u64::from_le_bytes(last8) } else { 0 };
        (w0, w1)
    } else if let Some(end) = start.checked_add(len)
        && let Some(tail) = bytes.get(start..end)
    {
        (window_short(tail), 0)
    } else {
        return NO_WORD;
    };
    let idx = WORD_SLOTS[word_slot(w0, w1, len, WORD_MULTIPLIER)] as usize;
    let entry = WORD_ENTRIES[idx];
    if ((entry.w0 ^ w0) | (entry.w1 ^ w1) | ((WORD_LEN[idx] as u64) ^ (len as u64))) == 0 {
        if len <= 16 {
            return idx as u8;
        }
        if let Some(mid8) = bytes[start + 8..].first_chunk::<8>()
            && u64::from_le_bytes(*mid8) == WORD_W2[idx]
        {
            return idx as u8;
        }
    }
    NO_WORD
}

/// The number of `word` in [`WORDS`]. Panics, a compile error in a `const`, when it is not there.
pub(crate) const fn word(word: &str) -> u8 {
    let mut at = 0;
    // Bounded: one turn per word of the table.
    while at < WORDS.len() {
        if bytes_eq(WORDS[at].as_bytes(), word.as_bytes()) {
            return at as u8;
        }
        at += 1;
    }
    panic!("a word the rules compare is missing from WORDS")
}

/// Bitmask classes for O(1) dispatch in `Pass::on_word` (`WORD_CLASS[t.word as usize]`).
pub(crate) const WC_DEFINING: u32 = 1 << 0;
pub(crate) const WC_COLLECTION: u32 = 1 << 1;
pub(crate) const WC_RENAME: u32 = 1 << 2;
pub(crate) const WC_STATIC: u32 = 1 << 3;
pub(crate) const WC_SANS_IO: u32 = 1 << 4;
pub(crate) const WC_LOCK_TYPE: u32 = 1 << 5;
pub(crate) const WC_DISPATCHED: u32 = 1 << 6;
pub(crate) const WC_IO_MODULE: u32 = 1 << 7;
pub(crate) const WC_IO_TYPE: u32 = 1 << 8;
pub(crate) const WC_PRINT_MACRO: u32 = 1 << 9;
pub(crate) const WC_MOD_DISCARDED: u32 = 1 << 10;
pub(crate) const WC_MOD_HOST_TARGET: u32 = 1 << 11;
pub(crate) const WC_MOD_CORE_ASSERT: u32 = 1 << 12;
pub(crate) const WC_MOD_SPELLING_METHOD: u32 = 1 << 13;
pub(crate) const WC_MOD_SPELLING_KW: u32 = 1 << 14;
pub(crate) const WC_MOD_FREESTANDING: u32 = 1 << 15;
pub(crate) const WC_MOD_ANY: u32 = WC_MOD_DISCARDED
    | WC_MOD_HOST_TARGET
    | WC_MOD_CORE_ASSERT
    | WC_MOD_SPELLING_METHOD
    | WC_MOD_SPELLING_KW
    | WC_MOD_FREESTANDING;

/// Bitmask of trigger tokens observed during `Pass::lex_run`, allowing optional passes and
/// fused module checks to skip in O(1) when their trigger token never appeared in the unit.
pub(crate) const SAW_IO: u32 = 1 << 0;
pub(crate) const SAW_USE: u32 = 1 << 1;
pub(crate) const SAW_MUT: u32 = 1 << 2;
pub(crate) const SAW_LEAK: u32 = 1 << 3;
pub(crate) const SAW_VEC: u32 = 1 << 4;
pub(crate) const SAW_SEQ: u32 = 1 << 5;
pub(crate) const SAW_LOOP: u32 = 1 << 6;
pub(crate) const SAW_LIT: u32 = 1 << 7;
pub(crate) const SAW_FN: u32 = 1 << 8;
pub(crate) const SAW_STRUCT: u32 = 1 << 9;
pub(crate) const SAW_TRAIT: u32 = 1 << 10;
pub(crate) const SAW_MATCH: u32 = 1 << 11;
pub(crate) const SAW_HASH: u32 = 1 << 12;
pub(crate) const SAW_CAPABILITY: u32 = 1 << 13;
pub(crate) const SAW_QUERY: u32 = 1 << 14;
pub(crate) const SAW_CELL: u32 = 1 << 15;
pub(crate) const SAW_ROOT_CTOR: u32 = 1 << 16;
pub(crate) const SAW_CONST: u32 = 1 << 17;
pub(crate) const SAW_DURATION: u32 = 1 << 18;
pub(crate) const SAW_DIGEST: u32 = 1 << 19;
pub(crate) const SAW_MAP_SET: u32 = 1 << 20;
pub(crate) const SAW_BUCKET_VEC: u32 = 1 << 21;
pub(crate) const SAW_TOO_MANY_ARGS: u32 = 1 << 22;
pub(crate) const SAW_LINEAR_OP: u32 = 1 << 23;
pub(crate) const SAW_FMT_MAGIC: u32 = 1 << 24;
pub(crate) const SAW_SHARED_LOCK: u32 = 1 << 25;
pub(crate) const SAW_ALLOC_LOOP: u32 = 1 << 26;
pub(crate) const SAW_POINTER_CHASE: u32 = 1 << 27;
pub(crate) const SAW_CLONE: u32 = 1 << 28;
pub(crate) const SAW_LEN: u32 = 1 << 29;

/// Word indices in [`WORDS`] for O(1) integer dispatch without string comparisons.
pub(crate) const W_USE: u8 = word("use");
pub(crate) const W_AS: u8 = word("as");
pub(crate) const W_CLONE: u8 = word("clone");
pub(crate) const W_GLOBAL: u8 = word("Global");
pub(crate) const W_FN: u8 = word("fn");
pub(crate) const W_TYPE: u8 = word("type");
pub(crate) const W_IMPL: u8 = word("impl");
pub(crate) const W_TRAIT: u8 = word("trait");
pub(crate) const W_MOD: u8 = word("mod");
pub(crate) const W_FOR: u8 = word("for");
pub(crate) const W_SELF: u8 = word("self");
pub(crate) const W_UNWRAP: u8 = word("unwrap");
pub(crate) const W_EXPECT: u8 = word("expect");
pub(crate) const W_STD: u8 = word("std");
pub(crate) const W_ALLOC: u8 = word("alloc");
pub(crate) const W_UNSAFE: u8 = word("unsafe");
pub(crate) const W_STRUCT: u8 = word("struct");
pub(crate) const W_EXTERN: u8 = word("extern");
pub(crate) const W_ORDERING: u8 = word("Ordering");
pub(crate) const W_SEQCST: u8 = word("SeqCst");
pub(crate) const W_STRING: u8 = word("String");
pub(crate) const W_VEC: u8 = word("Vec");
pub(crate) const W_AVEC: u8 = word("AVec");
pub(crate) const W_STD_VEC: u8 = word("StdVec");
pub(crate) const W_ARC: u8 = word("Arc");
pub(crate) const W_STATIC: u8 = word("static");
pub(crate) const W_THREAD_LOCAL: u8 = word("thread_local");
pub(crate) const W_FILE: u8 = word("File");
pub(crate) const W_RECV: u8 = word("recv");
pub(crate) const W_JOIN: u8 = word("join");
pub(crate) const W_LOCK: u8 = word("lock");
pub(crate) const W_LOOP: u8 = word("loop");
pub(crate) const W_WAIT: u8 = word("wait");
pub(crate) const W_BLOCK_ON: u8 = word("block_on");
pub(crate) const W_INSTANT: u8 = word("Instant");
pub(crate) const W_SYSTEM_TIME: u8 = word("SystemTime");
pub(crate) const W_LIBC: u8 = word("libc");
pub(crate) const W_RUSTIX: u8 = word("rustix");
pub(crate) const W_MUT: u8 = word("mut");
pub(crate) const W_REF: u8 = word("ref");
pub(crate) const W_LET: u8 = word("let");
pub(crate) const W_UNIQ: u8 = word("uniq");
pub(crate) const W_GET: u8 = word("get");
pub(crate) const W_STARTS_WITH: u8 = word("starts_with");
pub(crate) const W_SOME: u8 = word("Some");
pub(crate) const W_IS_SOME_AND: u8 = word("is_some_and");
pub(crate) const W_TRY_INTO: u8 = word("try_into");
pub(crate) const W_LEN: u8 = word("len");
pub(crate) const W_FIND: u8 = word("find");
pub(crate) const W_IN: u8 = word("in");
pub(crate) const W_CRATE: u8 = word("crate");
pub(crate) const W_TRUE: u8 = word("true");
pub(crate) const W_FALSE: u8 = word("false");
pub(crate) const W_ALLOC_TYPE: u8 = word("Alloc");
pub(crate) const W_GLOBAL_FN: u8 = word("global");
// Formerly-`NO_WORD` dispatch words & fused pass/module triggers.
pub(crate) const W_LEAK: u8 = word("leak");
pub(crate) const W_MATCH: u8 = word("match");
pub(crate) const W_PROC_MACRO: u8 = word("proc_macro");
pub(crate) const W_PROC_MACRO_DERIVE: u8 = word("proc_macro_derive");
pub(crate) const W_PROC_MACRO_ATTRIBUTE: u8 = word("proc_macro_attribute");
pub(crate) const W_BLAZE_SYS: u8 = word("blaze_sys");
pub(crate) const W_NO_MANGLE: u8 = word("no_mangle");
pub(crate) const W_EXPORT_NAME: u8 = word("export_name");
pub(crate) const W_LINK_SECTION: u8 = word("link_section");
pub(crate) const W_ASM: u8 = word("asm");
pub(crate) const W_GLOBAL_ASM: u8 = word("global_asm");
pub(crate) const W_NAKED_ASM: u8 = word("naked_asm");
pub(crate) const W_OK: u8 = word("ok");
pub(crate) const W_UNDERSCORE: u8 = word("_");
pub(crate) const W_ERR: u8 = word("Err");
pub(crate) const W_IF: u8 = word("if");
pub(crate) const W_IS_OK: u8 = word("is_ok");
pub(crate) const W_IS_ERR: u8 = word("is_err");
pub(crate) const W_UNWRAP_OR_ELSE: u8 = word("unwrap_or_else");
pub(crate) const W_MAP_OR_ELSE: u8 = word("map_or_else");
pub(crate) const W_OR_ELSE: u8 = word("or_else");
pub(crate) const W_TRY_FROM: u8 = word("try_from");
pub(crate) const W_PARSE: u8 = word("parse");
pub(crate) const W_FROM_STR_RADIX: u8 = word("from_str_radix");
pub(crate) const W_FROM_UTF8: u8 = word("from_utf8");
pub(crate) const W_CFG: u8 = word("cfg");
pub(crate) const W_CFG_ATTR: u8 = word("cfg_attr");
pub(crate) const W_FRAME: u8 = word("Frame");
pub(crate) const W_SHARED_BUMP: u8 = word("SharedBump");
pub(crate) const W_ROOT: u8 = word("Root");
pub(crate) const W_CONST: u8 = word("const");
pub(crate) const W_MATCHES: u8 = word("matches");

const fn mark_all(table: &mut [u32; WORDS.len()], words: &[&str], bit: u32) {
    let mut at = 0;
    // Bounded: one turn per word given.
    while at < words.len() {
        table[word(words[at]) as usize] |= bit;
        at += 1;
    }
}

/// Compile-time class bitmask for every word in [`WORDS`]. Also verifies that every word in the
/// engine's dispatch and rule tables is present in [`WORDS`].
pub(crate) const WORD_CLASS: [u32; WORDS.len()] = {
    let mut table = [0u32; WORDS.len()];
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
    let mut at = 0;
    while at < RENAMES.len() {
        table[word(RENAMES[at].old) as usize] |= WC_RENAME;
        at += 1;
    }
    table
};

/// Compile-time `SAW_*` trigger bitmask for every word in [`WORDS`]. Computed once while lexing
/// (`self.saw |= WORD_TRIGGERS[w as usize]`) with zero branch chains.
pub(crate) const WORD_TRIGGERS: [u32; WORDS.len()] = {
    let mut table = [0u32; WORDS.len()];
    mark_all(&mut table, &["Io"], SAW_IO);
    mark_all(&mut table, &["use"], SAW_USE);
    mark_all(&mut table, &["mut"], SAW_MUT);
    mark_all(&mut table, &["leak"], SAW_LEAK);
    mark_all(&mut table, &["Vec", "AVec", "StdVec"], SAW_VEC);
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
    mark_all(
        &mut table,
        &["ByHash", "HashMap", "BTreeMap", "UnmanagedMap", "FrameMap", "HashSet", "UnmanagedSet", "FrameSet"],
        SAW_MAP_SET,
    );
    mark_all(&mut table, &["Vec", "AVec", "UnmanagedVec", "FrameVec", "SVec"], SAW_BUCKET_VEC);
    mark_all(&mut table, &["too_many_arguments"], SAW_TOO_MANY_ARGS);
    mark_all(
        &mut table,
        &[
            "insert", "remove", "contains", "find", "position", "insert_shift", "remove_shift",
            "insert_slice_shift", "try_insert_slice_shift", "rposition", "any", "scan_for",
        ],
        SAW_LINEAR_OP,
    );
    mark_all(&mut table, &["Mutex", "RwLock"], SAW_SHARED_LOCK);
    mark_all(&mut table, &["new", "with_capacity", "format", "to_string", "to_owned"], SAW_ALLOC_LOOP);
    mark_all(&mut table, &["LinkedList", "Box"], SAW_POINTER_CHASE);
    mark_all(&mut table, &["clone"], SAW_CLONE);
    mark_all(&mut table, &["len"], SAW_LEN);
    // Any word that starts a sequence pattern sets `SAW_SEQ`.
    let mut k = 0;
    while k < SEQS.len() {
        if let E::W(name) = SEQS[k].elems[0] {
            table[word(name) as usize] |= SAW_SEQ;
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

const W: u8 = WORDS.len() as u8;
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
/// The size of the alphabet.
pub(crate) const SYMS: usize = OTHER as usize + 1;

const _: () = assert!(SYMS <= u8::MAX as usize, "symbols fit in a u8");

/// One element of a sequence as it is written in the table.
#[derive(Clone, Copy, Debug)]
pub(crate) enum E {
    /// A word of [`WORDS`].
    W(&'static str),
    /// A punctuation symbol ([`SEP`], [`DOT`], [`OPEN`], ..).
    P(u8),
}

/// What must hold around a matched sequence besides its tokens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Guard {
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
    /// What to write instead, set in the message after the matched text (`new_in(alloc)`).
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
    s(&[Wd("Alloc"), P(SEP), Wd("global"), P(OPEN)], Template::HeapReach, none(), DropLast, Row, "an `Alloc<'_>` parameter handed down from the entry"),
    s(&[Wd("SharedAlloc"), P(SEP), Wd("global"), P(OPEN)], Template::HeapReach, none(), DropLast, Row, "a `SharedAlloc<'_>` parameter handed down from the entry"),
    s(&[Wd("Heap"), P(SEP), Wd("process"), P(OPEN)], Template::HeapReach, none(), DropLast, Row, "the heap the entry made, passed down as an allocator"),
    s(&[Wd("testing"), P(SEP), Wd("heap"), P(OPEN)], Template::HeapReach, none(), DropLast, Row, "an allocator parameter; the testing heap is for test code"),
    // ---- ambient-heap: std's heap with no allocator named.
    s(&[Wd("Vec"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`Vec::new_in(alloc)`"),
    s(&[Wd("Vec"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`Vec::with_capacity_in(n, alloc)`"),
    s(&[Wd("Box"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`Box::new_in(value, alloc)`"),
    s(&[Wd("String"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`String::new_in(alloc)`"),
    s(&[Wd("String"), P(SEP), Wd("from"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`String::from_str_in(text, alloc)`"),
    s(&[Wd("Rc"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`Rc::new_in(value, alloc)`"),
    s(&[Wd("Arc"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`Arc::new_in(value, alloc)`"),
    s(&[Wd("vec"), P(BANG)], Template::HeapMacro, NotMethod, Whole, Row, "`vec_in![alloc; ..]`"),
    s(&[Wd("format"), P(BANG)], Template::HeapMacro, NotMethod, Whole, Row, "`format_in!(alloc, ..)`, or `format_into!` into the caller's buffer"),
    s(&[P(DOT), Wd("to_string"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "a string made in the caller's allocator (`format_in!`, `String::from_str_in`)"),
    s(&[P(DOT), Wd("to_owned"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "`to_owned_in(alloc)`"),
    s(&[P(DOT), Wd("to_vec"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "`to_owned_in(alloc)`, or `Vec::from_slice_in`-style copy into the caller's allocator"),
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
    s(&[Wd("HashMap"), P(SEP), Wd("new"), P(OPEN)], Template::ReadHashSeed, none(), DropLast, Row, "a blaze_hash map with a seed passed in"),
    s(&[Wd("HashMap"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::ReadHashSeed, none(), DropLast, Row, "a blaze_hash map with a seed passed in"),
    s(&[Wd("HashMap"), P(SEP), Wd("default"), P(OPEN)], Template::ReadHashSeed, none(), DropLast, Row, "a blaze_hash map with a seed passed in"),
    s(&[Wd("HashSet"), P(SEP), Wd("new"), P(OPEN)], Template::ReadHashSeed, none(), DropLast, Row, "a blaze_hash set with a seed passed in"),
    s(&[Wd("HashSet"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::ReadHashSeed, none(), DropLast, Row, "a blaze_hash set with a seed passed in"),
    s(&[Wd("HashSet"), P(SEP), Wd("default"), P(OPEN)], Template::ReadHashSeed, none(), DropLast, Row, "a blaze_hash set with a seed passed in"),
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
    s(&[P(DOT), Wd("lock"), P(OPEN), P(CLOSE)], Template::WaitCall, none(), DropFirst, Row, "a named `blaze_core::lock` lock, whose wait has a deadline"),
    s(&[Wd("loop"), P(BRACE)], Template::WaitLoop, Unbounded, DropLast, ArgOf::None, ""),
    // ---- ambient-hasher (D125, D126): std's tables and hashers, whose hasher is not written.
    s(&[Wd("collections"), P(SEP), Wd("HashMap")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Map<K, V, FixedState, A>`, made by `Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("collections"), P(SEP), Wd("HashSet")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Set<T, FixedState, A>`, made by `Set::new(SetOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("hash_map"), P(SEP), Wd("RandomState")], Template::HasherStd, none(), Whole, Row, "`FixedState`, or a `SipKey` from `Io::sip_key` for keys an outsider picks"),
    s(&[Wd("hash_map"), P(SEP), Wd("DefaultHasher")], Template::HasherStd, none(), Whole, Row, "`FixedState`, or a `SipKey` from `Io::sip_key` for keys an outsider picks"),
    s(&[Wd("hash"), P(SEP), Wd("RandomState")], Template::HasherStd, none(), Whole, Row, "`FixedState`, or a `SipKey` from `Io::sip_key` for keys an outsider picks"),
    s(&[Wd("hash"), P(SEP), Wd("DefaultHasher")], Template::HasherStd, none(), Whole, Row, "`FixedState`, or a `SipKey` from `Io::sip_key` for keys an outsider picks"),
    s(&[Wd("hashbrown"), P(SEP), Wd("HashMap")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Map<K, V, FixedState, A>`, made by `Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("hashbrown"), P(SEP), Wd("HashSet")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Set<T, FixedState, A>`, made by `Set::new(SetOpts { hasher: FixedState, alloc, capacity: None })`"),
    // ---- ambient-hasher: the constructors that build the hasher from `Default`.
    s(&[Wd("HashMap"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("HashMap"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(n) })`"),
    s(&[Wd("HashMap"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })`, then `extend`"),
    s(&[Wd("HashSet"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Set::new(SetOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("HashSet"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(n) })`"),
    s(&[Wd("HashSet"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Set::new(SetOpts { hasher: FixedState, alloc, capacity: None })`, then `extend`"),
    s(&[Wd("IndexMap"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("IndexMap"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: Some(n) })`"),
    s(&[Wd("IndexMap"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: None })`, then `extend`"),
    s(&[Wd("IndexSet"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`OrderSet::new(OrderSetOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("IndexSet"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`OrderSet::new(OrderSetOpts { hasher: FixedState, alloc, capacity: Some(n) })`"),
    s(&[Wd("IndexSet"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`OrderSet::new(OrderSetOpts { hasher: FixedState, alloc, capacity: None })`, then `extend`"),
    s(&[Wd("ByHash"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None })`"),
    s(&[Wd("ByHash"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: Some(n) })`"),
    s(&[Wd("ByHash"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None })`, then `extend`"),
    s(&[Wd("ByHashSet"), P(SEP), Wd("new_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None })`"),
    s(&[Wd("ByHashSet"), P(SEP), Wd("with_capacity_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: Some(n) })`"),
    s(&[Wd("ByHashSet"), P(SEP), Wd("from_iter_in"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None })`, then `extend`"),
    // ---- ambient-hasher (strengthened): third-party default-hasher maps/sets and bare constructors.
    s(&[Wd("rustc_hash"), P(SEP), Wd("FxHashMap")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Map<K, V, FixedState, A>`, made by `Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("rustc_hash"), P(SEP), Wd("FxHashSet")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Set<T, FixedState, A>`, made by `Set::new(SetOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("ahash"), P(SEP), Wd("AHashMap")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Map<K, V, FixedState, A>`, made by `Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("ahash"), P(SEP), Wd("AHashSet")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Set<T, FixedState, A>`, made by `Set::new(SetOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("foldhash"), P(SEP), Wd("HashMap")], Template::HasherStd, none(), Whole, Row, "`blaze_hash::Map<K, V, FixedState, A>`, made by `Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("HashMap"), P(SEP), Wd("new"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("HashSet"), P(SEP), Wd("new"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Set::new(SetOpts { hasher: FixedState, alloc, capacity: None })`"),
    s(&[Wd("HashMap"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HasherDefault, none(), DropLast, Row, "`Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(n) })`"),
    // ---- ambient-heap (strengthened): additional std constructors and allocating methods.
    s(&[Wd("BTreeMap"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`BTreeMap::new_in(alloc)`"),
    s(&[Wd("BTreeSet"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`BTreeSet::new_in(alloc)`"),
    s(&[Wd("VecDeque"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`VecDeque::new_in(alloc)`"),
    s(&[Wd("VecDeque"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`VecDeque::with_capacity_in(n, alloc)`"),
    s(&[Wd("BinaryHeap"), P(SEP), Wd("new"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`BinaryHeap::new_in(alloc)`"),
    s(&[Wd("String"), P(SEP), Wd("with_capacity"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`String::with_capacity_in(n, alloc)`"),
    s(&[Wd("Box"), P(SEP), Wd("pin"), P(OPEN)], Template::HeapConstructor, none(), DropLast, Row, "`Box::pin_in(value, alloc)`"),
    s(&[P(DOT), Wd("into_boxed_slice"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "a slice owned in the caller's allocator"),
    s(&[P(DOT), Wd("into_boxed_str"), P(OPEN)], Template::HeapMethod, none(), Inner, Row, "a string owned in the caller's allocator"),
    // ---- raw-sync: std / parking_lot / dashmap / mpsc primitives.
    s(&[Wd("sync"), P(SEP), Wd("Mutex")], Template::RawSync, none(), Whole, Row, "a named `blaze_core::lock::Lock` (or a lock-free D179 shape)"),
    s(&[Wd("sync"), P(SEP), Wd("RwLock")], Template::RawSync, none(), Whole, Row, "a named `blaze_core::lock::ReadLock` (or a lock-free D179 shape)"),
    s(&[Wd("sync"), P(SEP), Wd("Condvar")], Template::RawSync, none(), Whole, Row, "a deadline-bounded wait (`blaze_core::wait`)"),
    s(&[Wd("sync"), P(SEP), Wd("Barrier")], Template::RawSync, none(), Whole, Row, "structured worker coordination through the scheduler"),
    s(&[Wd("parking_lot"), P(SEP), Wd("Mutex")], Template::RawSync, none(), Whole, Row, "a named `blaze_core::lock::Lock` (or a lock-free D179 shape)"),
    s(&[Wd("parking_lot"), P(SEP), Wd("RwLock")], Template::RawSync, none(), Whole, Row, "a named `blaze_core::lock::ReadLock` (or a lock-free D179 shape)"),
    s(&[Wd("parking_lot"), P(SEP), Wd("Condvar")], Template::RawSync, none(), Whole, Row, "a deadline-bounded wait (`blaze_core::wait`)"),
    s(&[Wd("dashmap"), P(SEP), Wd("DashMap")], Template::RawSync, none(), Whole, Row, "partitioned ownership or a named `SharedMap` with a D179 reason"),
    s(&[Wd("mpsc"), P(SEP), Wd("channel"), P(OPEN)], Template::RawSync, none(), DropLast, Row, "a bounded channel (`blaze_core::chan::bounded`)"),
    s(&[Wd("mpsc"), P(SEP), Wd("sync_channel"), P(OPEN)], Template::RawSync, none(), DropLast, Row, "a bounded channel (`blaze_core::chan::bounded`)"),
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
];

/// The symbols of `seq`.
const fn pattern(seq: &Seq) -> TokenPattern {
    assert!(!seq.elems.is_empty() && seq.elems.len() <= LIVE, "a sequence of 1 to LIVE symbols");
    let mut out = TokenPattern::EMPTY;
    let mut at = 0;
    // Bounded: one turn per element, LIVE at most.
    while at < seq.elems.len() {
        out.syms[at] = match seq.elems[at] {
            E::W(name) => word(name),
            E::P(sym) => {
                assert!(sym >= SEP && sym < OTHER, "a punctuation symbol");
                sym
            }
        };
        at += 1;
    }
    out.len = seq.elems.len() as u8;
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
                _ => 1,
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
