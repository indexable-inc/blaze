//! dups: multi-tier Rust duplication & hill-climbing engine across the workspace (exact clones,
//! local-α clones, diverged near-duplicates, sub-function duplicated blocks, duplicate `const`/
//! `static` values & cross-crate name drift, repeated string literals & maximal shared structural
//! substrings, duplicated `struct`/`enum` type definitions, and optional embedding-based semantic
//! duplicates), with persistent "not a duplicate" dismissals so you can hill-climb duplicate count
//! down to zero (AGENTS.md one-concept-one-home, rule 30).
//!
//!     blaze run -q -p scripts --bin dups -- '{"command": "summary"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "scan"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "next"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "show", "id": "<id>"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "dismiss", "id": "<id>", "reason": "..."}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "undismiss", "id": "<id>"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "prune"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "write"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "check", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "findings"}'
//!     blaze run -q -p scripts --bin dups -- selftest

const DOC: &str = r#"dups: multi-tier Rust duplication & hill-climbing engine with persistent dismissals (AGENTS.md one-concept-one-home, rule 30).

    blaze run -q -p scripts --bin dups -- '{"command": "summary"}'
    blaze run -q -p scripts --bin dups -- '{"command": "scan"}'
    blaze run -q -p scripts --bin dups -- '{"command": "next"}'
    blaze run -q -p scripts --bin dups -- '{"command": "show", "id": "<id>"}'
    blaze run -q -p scripts --bin dups -- '{"command": "dismiss", "id": "<id>", "reason": "<why>"}'
    blaze run -q -p scripts --bin dups -- '{"command": "undismiss", "id": "<id>"}'
    blaze run -q -p scripts --bin dups -- '{"command": "prune"}'
    blaze run -q -p scripts --bin dups -- '{"command": "write"}'
    blaze run -q -p scripts --bin dups -- '{"command": "check", "base": "<rev>"}'
    blaze run -q -p scripts --bin dups -- '{"command": "findings"}'
    blaze run -q -p scripts --bin dups -- selftest

    command          scan       find duplicates, exclude dismissed items/groups, rank by impact
                     summary    burndown dashboard by tier & top crates (alias: "hillclimb")
                     next       show the #1 highest-impact unreviewed duplicate with source/diff/highlights,
                                refactor hint, and the exact dismiss command for hill-climbing
                     show       inspect one group or pair by `id` with source, diff, or string highlights
                     dismiss    mark a group or pair as not a duplicate in tools/ratchets/dups-not.json
                                (requires non-empty `reason`)
                     undismiss  remove a dismissal by `id` from tools/ratchets/dups-not.json
                     prune      remove stale dismissals that no longer match in the current tree
                     write      write the per-crate ratchet list tools/ratchets/dups.txt
                     check      hold each crate's unreviewed duplicate count to tools/ratchets/dups.txt
                     vocab-write write the cross-crate closed-vocabulary ratchet tools/ratchets/vocab.txt
                     vocab-check hold cross-crate env/triple/--flag duplicates to tools/ratchets/vocab.txt
                     findings   print every unreviewed duplicate as a `blaze-findings/1` document
    root             checkout root (".")
    base             commit to compare ratchet rows against in `check`, or null
    dirs             top-level directories to scan (["crates"]; e.g. ["crates", "scripts"])
    crate            restrict output to groups involving this crate, or null
    skip             crate names to skip ([])
    include_examples include files under `examples/` directories (true)
    skip_generated   skip files under `generated/` directories, `generated.rs`, `*_generated.rs` or `*.gen.rs` (true)
    cross_crate_only only keep duplicates spanning 2+ crates (false)
    kinds            detection tiers (["exact", "alpha", "near", "block", "const", "string", "type"]; also accepts "all", "semantic")
    tier             optional shorthand to restrict to one tier ("string", "const", "type", "all", ...), or null
    item_kinds       syntax items to compare for exact/alpha/near (["fn", "macro"])
    min_lines        minimum item lines for fn/macro tiers (8)
    min_tokens       minimum normalized tokens per fn/macro item (45)
    threshold        minimum LCS token similarity for `near` (0.78)
    ident_threshold  minimum domain-identifier Jaccard for `near` (0.40)
    block_tokens     minimum matching tokens for `block` clones (60)
    block_min_lines  minimum matching lines for `block` clones (12)
    include_test_strings include string literals inside `#[cfg(test)]` / `tests/` for `string` tier (false)
    min_string_len   minimum decoded length for exact string duplicates (10)
    min_string_files minimum distinct files for exact string duplicates (3; or >= 2 distinct crates)
    min_substring_len minimum length for maximal shared structural substrings (8)
    min_substring_files minimum distinct files for shared substrings (3; or >= 2 distinct crates with >= 4 occurrences)
    type_min_fields  minimum fields/variants for `type` tier struct/enum detection (3)
    type_threshold   minimum field/variant Jaccard overlap for `type` tier (0.80)
    top              max groups shown in `scan` table (30; 0 for all)
    format           output format for `scan`/`summary`: "table" or "json" ("table")
    html_out         optional path to write a side-by-side HTML report, or null
    id               group or pair id for `show`, `dismiss`, or `undismiss`
    ids              multiple group or pair ids for batch `dismiss` or `undismiss` ([])
    reason           required explanation for `dismiss`
    include_dismissed include dismissed groups/pairs in `scan` (false)
    dismissals       path to dismissals file ("tools/ratchets/dups-not.json")
    embed_url        optional OpenAI-compatible `/v1/embeddings` URL for `semantic` tier, or null
    embed_model      model name sent to `embed_url`, or null
    embed_mode       text fed to embeddings: "raw" (default) or "alpha" (local-vars renamed)
    embed_threshold  cosine similarity threshold for `semantic` tier (0.96)
    embed_cache      embedding cache path ("target/dups/embed-cache.bin")

Tiers (no blanket identifier blanking — types, methods, fields, and paths stay intact):
  exact     identical normalized token stream (comments, whitespace, lint attrs, visibility, own name stripped)
  alpha     identical structure after consistent local-variable α-renaming ($0, $1, ...); keeps types/fields/methods
  near      diverged copy-paste found by IDF-weighted 5-gram index + exact token LCS + domain-ident overlap
  block     duplicated 60+ token / 12+ line blocks inside otherwise different functions (Winnowing + maximal extend)
  const     duplicated non-trivial `const`/`static` values & same-name constant drift across crates
  string    repeated string/byte-string literals & maximal shared structural substrings (suffix array + Kasai LCP)
  type      exact or high-overlap (>= 80% fields/variants) duplicated `struct`/`enum` type definitions
  semantic  optional embedding cosine similarity over raw code via `embed_url`
"#;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt::Write as _,
    fs,
    hash::{BuildHasherDefault, Hasher},
    path::{Path, PathBuf},
    time::Duration,
};

/// Fast non-cryptographic hasher for in-run integer maps/sets (never persisted; output is sorted).
#[derive(Default)]
struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517cc1b727220a95);
        }
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(i)).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
}

type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
type FxSet<T> = HashSet<T, BuildHasherDefault<FxHasher>>;

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_script::{
    Put, TempDir, Value, fail, fan_out,
    finding::{self, Finding},
    input::{self, Fields, Input, InputError},
    json,
    ratchet::{self, Policy, Tests},
    run_within, universal_newlines,
};
use blaze_sha256::Sha256;

const SCRIPT: &str = "dups";
const RATCHET_LIST: &str = "tools/ratchets/dups.txt";
const VOCAB_RATCHET_LIST: &str = "tools/ratchets/vocab.txt";
const VOCAB_RATCHET_HEADER: &str = "# Cross-crate repeated closed-vocabulary literals (`BLAZE_*`/`CARGO_*` env vars,\n\
                                    # target triples, and `--flag-name` flags) outside test code, by crate\n\
                                    # (AGENTS.md one-concept-one-home, rule 30).\n\
                                    # Written by scripts/src/bin/dups.rs (`{\"command\": \"vocab-write\"}`).\n\
                                    # crate\tvocab_dups\n";
const VOCAB_INSTEAD_MSG: &str = "define each env var, target triple, or CLI flag once in a `bstd::vocab!` enum or shared `pub const` and import it everywhere else";
const DEFAULT_DISMISSALS: &str = "tools/ratchets/dups-not.json";
const DISMISSALS_SCHEMA: &str = "blaze-dups-not/1";
const REPORT_SCHEMA: &str = "blaze-dups/1";
const TEST_DIRS: [&str; 4] = ["tests", "benches", "test_data", "fixtures"];
const TEST_FILES: [&str; 2] = ["tests.rs", "test.rs"];
const ROOT_FILES: [&str; 4] = ["lib.rs", "main.rs", "mod.rs", "build.rs"];
const ALL_DEFAULT_TIERS: [&str; 7] = ["exact", "alpha", "near", "block", "const", "string", "type"];
const ALLOWED_TIERS: [&str; 9] = ["all", "exact", "alpha", "near", "block", "const", "string", "type", "semantic"];
const RATCHET_HEADER: &str = "# Unreviewed duplicate code items outside test code, by crate (its directory under\n\
                              # crates/), excluding dismissed non-duplicates in tools/ratchets/dups-not.json\n\
                              # (AGENTS.md one-concept-one-home, rule 30).\n\
                              # Written by scripts/src/bin/dups.rs (`{\"command\": \"write\"}`).\n\
                              # crate\titems\n";
const RULE_MSG: &str = "AGENTS.md one-concept-one-home (rule 30): each concept has one home; merge duplicates or dismiss false positives with a reason";
const INSTEAD_MSG: &str = "extract one shared helper/type/const and delete the copy, or run `dups` with `{\"command\": \"dismiss\", \"id\": \"...\", \"reason\": \"...\"}` if distinct";

/// Generic `const`/`static` names excluded from cross-crate name-drift warnings unless values match.
const GENERIC_CONST_NAMES: [&str; 38] = [
    "DEFAULT",
    "EMPTY",
    "VERSION",
    "MAGIC",
    "LIMIT",
    "MAX_LEN",
    "MIN_LEN",
    "HEADER",
    "FOOTER",
    "PREFIX",
    "SUFFIX",
    "FORMAT",
    "SCHEMA",
    "TIMEOUT",
    "BUFFER",
    "BUFSIZE",
    "CAPACITY",
    "ENABLED",
    "DISABLED",
    "UNKNOWN",
    "INVALID",
    "CURRENT",
    "LATEST",
    "SCRIPT",
    "TARGET",
    "OUTPUT",
    "CONFIG",
    "OPTIONS",
    "SETTINGS",
    "FIELDS",
    "RATCHET_LIST",
    "RATCHET_HEADER",
    "RULE_MSG",
    "INSTEAD_MSG",
    "TEST_DIRS",
    "TEST_FILES",
    "ROOT_FILES",
    "DOC",
];

/// Rust keywords (never treated as local variables or domain identifiers).
const KEYWORDS: [&str; 53] = [
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern",
    "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub",
    "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "union",
    "unsafe", "use", "where", "while", "abstract", "become", "box", "do", "final", "macro",
    "override", "priv", "try", "typeof", "unsized", "virtual", "yield", "raw",
];

/// Very common prelude/builtin names excluded from `domain_idents` so trivial wrappers don't share high ident Jaccard.
const COMMON_PRELUDE: [&str; 24] = [
    "Option", "Some", "None", "Result", "Ok", "Err", "Vec", "String", "str", "bool", "u8", "u16",
    "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32", "f64",
];

/// Trivial outer/inner attributes stripped before comparing tokens.
const STRIP_ATTRS: [&str; 8] = [
    "inline",
    "allow",
    "expect",
    "warn",
    "deny",
    "must_use",
    "cold",
    "track_caller",
];

struct Args {
    command: String,
    root: String,
    base: Option<String>,
    dirs: Vec<String>,
    krate: Option<String>,
    skip: Vec<String>,
    include_examples: bool,
    skip_generated: bool,
    cross_crate_only: bool,
    kinds: Vec<String>,
    item_kinds: Vec<String>,
    min_lines: usize,
    min_tokens: usize,
    threshold: f64,
    ident_threshold: f64,
    block_tokens: usize,
    block_min_lines: usize,
    include_test_strings: bool,
    min_string_len: usize,
    min_string_files: usize,
    min_substring_len: usize,
    min_substring_files: usize,
    type_min_fields: usize,
    type_threshold: f64,
    top: usize,
    format: String,
    html_out: Option<String>,
    id: Option<String>,
    ids: Vec<String>,
    reason: Option<String>,
    include_dismissed: bool,
    dismissals: String,
    embed_url: Option<String>,
    embed_model: Option<String>,
    embed_mode: String,
    embed_threshold: f64,
    embed_cache: String,
}

fn expand_tiers(raw: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for k in raw {
        if k == "all" {
            for &t in &ALL_DEFAULT_TIERS {
                if !out.iter().any(|s| s == t) {
                    out.push(t.to_owned());
                }
            }
        } else if !out.iter().any(|s| s == k) {
            out.push(k.clone());
        }
    }
    out
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &[
        "command",
        "root",
        "base",
        "dirs",
        "crate",
        "skip",
        "include_examples",
        "skip_generated",
        "cross_crate_only",
        "kinds",
        "tier",
        "item_kinds",
        "min_lines",
        "min_tokens",
        "threshold",
        "ident_threshold",
        "block_tokens",
        "block_min_lines",
        "include_test_strings",
        "min_string_len",
        "min_string_files",
        "min_substring_len",
        "min_substring_files",
        "type_min_fields",
        "type_threshold",
        "top",
        "format",
        "html_out",
        "id",
        "ids",
        "reason",
        "include_dismissed",
        "dismissals",
        "embed_url",
        "embed_model",
        "embed_mode",
        "embed_threshold",
        "embed_cache",
    ];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        let non_neg = |name: &str, default: i64| -> Result<usize, InputError> {
            let v = f.int(name, Some(default))?;
            usize::try_from(v).map_err(|_| InputError(format!("{} must be >= 0, not {v}", f.at(name))))
        };
        let dirs = {
            let given = f.strs("dirs")?;
            if given.is_empty() { vec!["crates".to_owned()] } else { given }
        };
        let raw_kinds = f.ones_of("kinds", &ALLOWED_TIERS, &ALL_DEFAULT_TIERS)?;
        let tier = f.one_of_or_null("tier", &ALLOWED_TIERS)?;
        let kinds = match tier {
            Some(ref t) => expand_tiers(core::slice::from_ref(t)),
            None => expand_tiers(&raw_kinds),
        };
        let item_kinds = f.ones_of("item_kinds", &["fn", "macro", "struct", "enum"], &["fn", "macro"])?;
        let threshold = f.float("threshold", Some(0.78))?;
        let ident_threshold = f.float("ident_threshold", Some(0.40))?;
        let type_threshold = f.float("type_threshold", Some(0.80))?;
        let embed_threshold = f.float("embed_threshold", Some(0.96))?;
        if !(0.1..=1.0).contains(&threshold) {
            return Err(InputError(format!("{} must be in [0.1, 1.0], not {threshold}", f.at("threshold"))));
        }
        if !(0.0..=1.0).contains(&ident_threshold) {
            return Err(InputError(format!(
                "{} must be in [0.0, 1.0], not {ident_threshold}",
                f.at("ident_threshold")
            )));
        }
        if !(0.1..=1.0).contains(&type_threshold) {
            return Err(InputError(format!(
                "{} must be in [0.1, 1.0], not {type_threshold}",
                f.at("type_threshold")
            )));
        }
        if !(0.1..=1.0).contains(&embed_threshold) {
            return Err(InputError(format!(
                "{} must be in [0.1, 1.0], not {embed_threshold}",
                f.at("embed_threshold")
            )));
        }
        Ok(Args {
            command: f.one_of(
                "command",
                &[
                    "scan",
                    "summary",
                    "hillclimb",
                    "next",
                    "show",
                    "dismiss",
                    "undismiss",
                    "prune",
                    "write",
                    "check",
                    "vocab-write",
                    "vocab-check",
                    "findings",
                ],
                Some("scan"),
            )?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
            dirs,
            krate: f.str_or_null("crate")?,
            skip: f.strs("skip")?,
            include_examples: f.bool("include_examples", Some(true))?,
            skip_generated: f.bool("skip_generated", Some(true))?,
            cross_crate_only: f.bool("cross_crate_only", Some(false))?,
            kinds,
            item_kinds,
            min_lines: non_neg("min_lines", 8)?,
            min_tokens: non_neg("min_tokens", 45)?,
            threshold,
            ident_threshold,
            block_tokens: non_neg("block_tokens", 60)?,
            block_min_lines: non_neg("block_min_lines", 12)?,
            include_test_strings: f.bool("include_test_strings", Some(false))?,
            min_string_len: non_neg("min_string_len", 10)?,
            min_string_files: non_neg("min_string_files", 3)?,
            min_substring_len: non_neg("min_substring_len", 8)?,
            min_substring_files: non_neg("min_substring_files", 3)?,
            type_min_fields: non_neg("type_min_fields", 3)?,
            type_threshold,
            top: non_neg("top", 30)?,
            format: f.one_of("format", &["table", "json"], Some("table"))?,
            html_out: f.str_or_null("html_out")?,
            id: f.str_or_null("id")?,
            ids: f.strs("ids")?,
            reason: f.str_or_null("reason")?,
            include_dismissed: f.bool("include_dismissed", Some(false))?,
            dismissals: f.str("dismissals", Some(DEFAULT_DISMISSALS))?,
            embed_url: f.str_or_null("embed_url")?,
            embed_model: f.str_or_null("embed_model")?,
            embed_mode: f.one_of("embed_mode", &["raw", "alpha"], Some("raw"))?,
            embed_threshold,
            embed_cache: f.str("embed_cache", Some("target/dups/embed-cache.bin"))?,
        })
    }
}

/// Syntax item kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ItemKind {
    Fn,
    Macro,
    Struct,
    Enum,
    Const,
    Static,
    StringLit,
}

impl ItemKind {
    fn as_str(self) -> &'static str {
        match self {
            ItemKind::Fn => "fn",
            ItemKind::Macro => "macro",
            ItemKind::Struct => "struct",
            ItemKind::Enum => "enum",
            ItemKind::Const => "const",
            ItemKind::Static => "static",
            ItemKind::StringLit => "string",
        }
    }
}

/// Detection tier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DupTier {
    Exact,
    Alpha,
    Near,
    Block,
    Const,
    String,
    Type,
    Semantic,
}

impl DupTier {
    fn as_str(self) -> &'static str {
        match self {
            DupTier::Exact => "exact",
            DupTier::Alpha => "alpha",
            DupTier::Near => "near",
            DupTier::Block => "block",
            DupTier::Const => "const",
            DupTier::String => "string",
            DupTier::Type => "type",
            DupTier::Semantic => "semantic",
        }
    }

    fn is_group_dismissed(self) -> bool {
        matches!(self, DupTier::Const | DupTier::String | DupTier::Type)
    }

    const fn finding_kind(self) -> finding::Kind {
        const RULE: &str = "30 one-concept-one-home";
        const INSTEAD: &str = "merge into one shared helper/type/const or dismiss with reason in tools/ratchets/dups-not.json";
        match self {
            DupTier::Exact => finding::Kind {
                name: "exact",
                label: "exact duplicate items",
                rule: RULE,
                instead: INSTEAD,
                mechanical: false,
            },
            DupTier::Alpha => finding::Kind {
                name: "alpha",
                label: "alpha-renamed duplicate items",
                rule: RULE,
                instead: INSTEAD,
                mechanical: false,
            },
            DupTier::Near => finding::Kind {
                name: "near",
                label: "near-duplicate items",
                rule: RULE,
                instead: INSTEAD,
                mechanical: false,
            },
            DupTier::Block => finding::Kind {
                name: "block",
                label: "duplicated code blocks",
                rule: RULE,
                instead: INSTEAD,
                mechanical: false,
            },
            DupTier::Const => finding::Kind {
                name: "const",
                label: "duplicated const/static definitions or cross-crate name drift",
                rule: RULE,
                instead: "extract one shared `pub const` in a leaf crate or rename diverged constants",
                mechanical: false,
            },
            DupTier::String => finding::Kind {
                name: "string",
                label: "repeated string literals or maximal shared structural substrings",
                rule: RULE,
                instead: "extract a shared `const` root (e.g. in blaze-paths or a leaf crate) and register its home",
                mechanical: false,
            },
            DupTier::Type => finding::Kind {
                name: "type",
                label: "duplicated struct/enum type definitions",
                rule: RULE,
                instead: "unify into one canonical type in a shared leaf crate and delete the duplicate",
                mechanical: false,
            },
            DupTier::Semantic => finding::Kind {
                name: "semantic",
                label: "semantically similar items",
                rule: RULE,
                instead: INSTEAD,
                mechanical: false,
            },
        }
    }
}

/// One scanned source file.
struct SourceFile {
    krate: String,
    rel_path: String,
    text: String,
    /// True when the entire file is test code (only loaded when `include_test_strings` is true).
    whole_test: bool,
}

/// String/byte-string/C-string literal flavor captured during lexing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StrLitKind {
    Str,
    ByteStr,
    CStr,
    RawStr(u8),
    RawByteStr(u8),
    RawCStr(u8),
}

/// Raw non-trivia token from `blaze_lex`.
#[derive(Debug, Clone, Copy)]
struct SrcTok {
    kind: SrcTokKind,
    start: usize,
    end: usize,
    line: usize,
    col: usize,
    str_lit: Option<(StrLitKind, u32)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SrcTokKind {
    Ident,
    Literal,
    Lifetime,
    Punct,
}

/// An extracted `const`/`static` item for the `const` tier.
struct RawConst {
    krate: String,
    path: String,
    is_static: bool,
    leaf_name: String,
    qualified_name: String,
    canonical_id: String,
    start_line: usize,
    end_line: usize,
    start_byte: usize,
    end_byte: usize,
    rhs_tokens: Vec<String>,
    rhs_hash: [u8; 32],
    rhs_preview: String,
}

/// An extracted `struct`/`enum` type definition for the `type` tier.
struct RawType {
    krate: String,
    path: String,
    kind: ItemKind,
    name: String,
    canonical_id: String,
    start_line: usize,
    end_line: usize,
    start_byte: usize,
    end_byte: usize,
    /// Normalized sorted unique field/variant shape entries (`field:Type`, `Variant(Payload)`, ...).
    entries: Vec<String>,
    shape_hash: [u8; 32],
}

/// One extracted string/byte-string/C-string literal occurrence for the `string` tier.
struct StringOcc {
    krate: String,
    path: String,
    line: usize,
    col: usize,
    start_byte: usize,
    end_byte: usize,
    enclosing_item: String,
    is_const_or_static: bool,
    text: String,
}

/// All extracted artifacts from a single source file (one lex pass per file).
struct ExtractedFile {
    items: Vec<RawItem>,
    consts: Vec<RawConst>,
    types: Vec<RawType>,
    strings: Vec<StringOcc>,
}

/// An extracted item before global token interning.
struct RawItem {
    krate: String,
    path: String,
    kind: ItemKind,
    name: String,
    canonical_id: String,
    start_line: usize,
    end_line: usize,
    start_byte: usize,
    end_byte: usize,
    raw_tokens: Vec<String>,
    alpha_tokens: Vec<String>,
    /// Line number of each token in `alpha_tokens` (for mapping block matches back to exact lines).
    alpha_lines: Vec<usize>,
    /// Sorted unique domain identifiers (non-keyword, non-local, non-prelude).
    domain_idents: Vec<String>,
    raw_hash: [u8; 32],
    alpha_hash: [u8; 32],
}

/// An extracted item with interned `u32` token streams for fast comparison.
struct Item {
    krate: String,
    path: String,
    kind: ItemKind,
    name: String,
    canonical_id: String,
    start_line: usize,
    end_line: usize,
    start_byte: usize,
    end_byte: usize,
    raw_ids: Vec<u32>,
    alpha_ids: Vec<u32>,
    /// Like `alpha_ids`, but every local-variable occurrence is the single `$V` sentinel so
    /// sub-function Winnowing is invariant to earlier locals in the enclosing function;
    /// bijective α-equivalence is then verified against `raw_ids` during block extension.
    block_ids: Vec<u32>,
    alpha_lines: Vec<usize>,
    domain_ids: Vec<u32>,
    raw_hash: [u8; 32],
    alpha_hash: [u8; 32],
    /// Stable 64-bit hashes of 5-grams of `alpha` token strings (sorted unique not needed here).
    shingles: Vec<u64>,
    /// Structural diversity: unique 4-grams / total 4-grams.
    diversity: f64,
}

impl Item {
    fn lines(&self) -> usize {
        self.end_line.saturating_sub(self.start_line) + 1
    }
}

/// One matched pair of items (or sub-function blocks).
#[derive(Debug, Clone)]
struct MatchPair {
    pair_id: String,
    tier: DupTier,
    a: usize,
    b: usize,
    score: f64,
    ident_sim: f64,
    /// For `Block` matches: exact line ranges and token count.
    block: Option<BlockSpan>,
}

#[derive(Debug, Clone)]
struct BlockSpan {
    a_start_line: usize,
    a_end_line: usize,
    b_start_line: usize,
    b_end_line: usize,
    tokens: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StringDupKind {
    ExactLiteral,
    SharedSubstring,
}

impl StringDupKind {
    fn as_str(self) -> &'static str {
        match self {
            StringDupKind::ExactLiteral => "exact_literal",
            StringDupKind::SharedSubstring => "shared_substring",
        }
    }
}

#[derive(Debug, Clone)]
struct StringGroupInfo {
    kind: StringDupKind,
    text: String,
    distinct_files: usize,
    distinct_literals: usize,
    impact: usize,
    /// Per-member metadata parallel to `DupGroup::members`: `(col, enclosing_item, is_const_or_static, full_literal)`.
    occ_meta: Vec<(usize, String, bool, String)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConstDupKind {
    DuplicateValue,
    NameDrift,
}

impl ConstDupKind {
    fn as_str(self) -> &'static str {
        match self {
            ConstDupKind::DuplicateValue => "duplicate_value",
            ConstDupKind::NameDrift => "name_drift",
        }
    }
}

#[derive(Debug, Clone)]
struct ConstGroupInfo {
    kind: ConstDupKind,
    label: String,
    /// Per-member RHS preview parallel to `DupGroup::members`.
    rhs_previews: Vec<String>,
}

#[derive(Debug, Clone)]
struct TypeGroupInfo {
    kind: ItemKind,
    shared_entries: Vec<String>,
    total_union: usize,
}

#[derive(Debug, Clone)]
enum GroupMeta {
    String(StringGroupInfo),
    Const(ConstGroupInfo),
    Type(TypeGroupInfo),
}

/// One clustered duplicate group.
#[derive(Debug, Clone)]
struct DupGroup {
    group_id: String,
    tier: DupTier,
    /// Indices into `items`, sorted by (crate, path, start_line).
    members: Vec<usize>,
    /// Pairs belonging to this group.
    pairs: Vec<MatchPair>,
    crates: Vec<String>,
    score: f64,
    removable_lines: usize,
    /// For `Block` groups (always 2 members with specific line ranges).
    block: Option<BlockSpan>,
    /// Tier-specific structured metadata for `string`, `const`, and `type` groups.
    meta: Option<GroupMeta>,
}

impl DupGroup {
    fn sort_weight(&self) -> u64 {
        match &self.meta {
            Some(GroupMeta::String(info)) => (info.impact as f64 * self.score * 250.0) as u64,
            Some(GroupMeta::Const(info)) => match info.kind {
                ConstDupKind::NameDrift => (self.crates.len() as u64 * 12_000).max(12_000),
                ConstDupKind::DuplicateValue => {
                    let base = self.members.len().saturating_sub(1) * 4 + self.crates.len() * 6;
                    (base.max(self.removable_lines) as f64 * self.score * 1000.0) as u64
                }
            },
            _ => (self.removable_lines as f64 * self.score * 1000.0) as u64,
        }
    }
}

/// One dismissed pair or group recorded in `tools/ratchets/dups-not.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Dismissal {
    id: String,
    a: String,
    b: String,
    reason: String,
}

fn is_keyword(s: &str) -> bool {
    KEYWORDS.binary_search(&s).is_ok() || KEYWORDS.contains(&s)
}

fn is_prelude(s: &str) -> bool {
    COMMON_PRELUDE.contains(&s)
}

fn hex_short(digest: &[u8; 32], bytes: usize) -> String {
    blaze_hex::Hex(&digest[..bytes]).to_string()
}

fn hash_token_strings(tokens: &[String]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"blaze-dups/tokens/1\0");
    for tok in tokens {
        let len = (tok.len() as u32).to_le_bytes();
        h.update(&len);
        h.update(tok.as_bytes());
    }
    h.finish()
}

fn pair_id_for(a_id: &str, b_id: &str, extra: Option<&str>) -> String {
    let (lo, hi) = if a_id <= b_id { (a_id, b_id) } else { (b_id, a_id) };
    let mut h = Sha256::new();
    h.update(b"blaze-dups/pair/1\0");
    h.update(lo.as_bytes());
    h.update(b"\0");
    h.update(hi.as_bytes());
    if let Some(ex) = extra {
        h.update(b"\0");
        h.update(ex.as_bytes());
    }
    hex_short(&h.finish(), 6)
}

fn group_id_for(member_ids: &[&str], extra: Option<&str>) -> String {
    let mut sorted: Vec<&str> = member_ids.to_vec();
    sorted.sort_unstable();
    let mut h = Sha256::new();
    h.update(b"blaze-dups/group/1\0");
    for m in sorted {
        h.update(m.as_bytes());
        h.update(b"\0");
    }
    if let Some(ex) = extra {
        h.update(ex.as_bytes());
    }
    hex_short(&h.finish(), 6)
}

/// Deterministic 64-bit hash of a slice of interned token IDs (for in-run windowing): FNV-1a
/// with each id one word.
fn hash_u32_slice(slice: &[u32]) -> u64 {
    slice.iter().fold(blaze_hash::Fnv1a64::new(), |h, &id| h.word(u64::from(id))).get()
}

fn compute_line_starts(text: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (i, &b) in text.as_bytes().iter().enumerate() {
        if b == b'\n' {
            starts.push(i + 1);
        }
    }
    starts
}

fn line_at(line_starts: &[usize], byte: usize) -> usize {
    match line_starts.binary_search(&byte) {
        Ok(i) => i + 1,
        Err(i) => i,
    }
}

/// Tokenize source into non-trivia `SrcTok`s using `blaze-lex` (capturing string literal kinds and columns).
fn lex_source(text: &str) -> Vec<SrcTok> {
    let line_starts = compute_line_starts(text);
    let mut out = Vec::with_capacity(text.len() / 6);
    let mut offset = 0usize;
    for tok in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = tok.len as usize;
        let start = offset;
        let end = offset + len;
        offset = end;
        let (kind, str_lit) = match tok.kind {
            TokenKind::Whitespace
            | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. }
            | TokenKind::Frontmatter { .. }
            | TokenKind::Eof => continue,
            TokenKind::Ident | TokenKind::RawIdent | TokenKind::ForcedKeywordIdent => (SrcTokKind::Ident, None),
            TokenKind::Literal { kind: lk, suffix_start } => {
                let sl = match lk {
                    LiteralKind::Str { terminated: true } => Some((StrLitKind::Str, suffix_start)),
                    LiteralKind::ByteStr { terminated: true } => Some((StrLitKind::ByteStr, suffix_start)),
                    LiteralKind::CStr { terminated: true } => Some((StrLitKind::CStr, suffix_start)),
                    LiteralKind::RawStr { n_hashes: Some(n) } => Some((StrLitKind::RawStr(n), suffix_start)),
                    LiteralKind::RawByteStr { n_hashes: Some(n) } => Some((StrLitKind::RawByteStr(n), suffix_start)),
                    LiteralKind::RawCStr { n_hashes: Some(n) } => Some((StrLitKind::RawCStr(n), suffix_start)),
                    _ => None,
                };
                (SrcTokKind::Literal, sl)
            }
            TokenKind::Lifetime { .. } | TokenKind::RawLifetime => (SrcTokKind::Lifetime, None),
            _ => (SrcTokKind::Punct, None),
        };
        let line = line_at(&line_starts, start);
        let line_start = line_starts.get(line.saturating_sub(1)).copied().unwrap_or(0);
        let col = start.saturating_sub(line_start) + 1;
        out.push(SrcTok { kind, start, end, line, col, str_lit });
    }
    out
}

/// Decode a Rust string, raw string, byte string, or C string literal into its content text.
fn decode_string_literal(raw: &str, kind: StrLitKind, suffix_start: u32) -> Option<String> {
    let end = (suffix_start as usize).min(raw.len());
    if !raw.is_char_boundary(end) {
        return None;
    }
    let lit = &raw[..end];
    match kind {
        StrLitKind::RawStr(n) | StrLitKind::RawByteStr(n) | StrLitKind::RawCStr(n) => {
            let lead = if matches!(kind, StrLitKind::RawStr(_)) { 1 } else { 2 };
            let prefix = lead + n as usize + 1;
            let suffix = 1 + n as usize;
            if prefix + suffix > lit.len() {
                return None;
            }
            Some(lit[prefix..lit.len() - suffix].to_owned())
        }
        StrLitKind::Str | StrLitKind::ByteStr | StrLitKind::CStr => {
            let prefix = if matches!(kind, StrLitKind::Str) { 1 } else { 2 };
            if prefix + 1 > lit.len() {
                return None;
            }
            let inner = &lit[prefix..lit.len() - 1];
            if !inner.contains('\\') {
                return Some(inner.to_owned());
            }
            let mut out = String::with_capacity(inner.len());
            let mut chars = inner.chars().peekable();
            while let Some(ch) = chars.next() {
                if ch != '\\' {
                    out.push(ch);
                    continue;
                }
                match chars.next() {
                    Some('\\') => out.push('\\'),
                    Some('"') => out.push('"'),
                    Some('\'') => out.push('\''),
                    Some('n') => out.push('\n'),
                    Some('r') => out.push('\r'),
                    Some('t') => out.push('\t'),
                    Some('0') => out.push('\0'),
                    Some('\n') => {
                        while chars.peek().is_some_and(|c| matches!(c, ' ' | '\t' | '\n' | '\r')) {
                            chars.next();
                        }
                    }
                    Some('\r') => {
                        if chars.peek() == Some(&'\n') {
                            chars.next();
                        }
                        while chars.peek().is_some_and(|c| matches!(c, ' ' | '\t' | '\n' | '\r')) {
                            chars.next();
                        }
                    }
                    Some('x') => {
                        let a = chars.next();
                        let b = chars.next();
                        if let (Some(h1), Some(h2)) = (a, b) {
                            let hex = [h1 as u8, h2 as u8];
                            if let Ok(s) = core::str::from_utf8(&hex) {
                                if let Ok(v) = u8::from_str_radix(s, 16) {
                                    out.push(v as char);
                                    continue;
                                }
                            }
                        }
                    }
                    Some('u') if chars.peek() == Some(&'{') => {
                        chars.next();
                        let mut hex = String::new();
                        while let Some(&c) = chars.peek() {
                            chars.next();
                            if c == '}' {
                                break;
                            }
                            if c != '_' && hex.len() < 8 {
                                hex.push(c);
                            }
                        }
                        if let Ok(code) = u32::from_str_radix(&hex, 16) {
                            if let Some(decoded) = char::from_u32(code) {
                                out.push(decoded);
                            }
                        }
                    }
                    Some(other) => out.push(other),
                    None => break,
                }
            }
            Some(out)
        }
    }
}

/// If `tokens[pound_idx]` starts any outer (`#[...]`) or inner (`#![...]`) attribute, return the token index after `]`.
fn skip_any_attr(text: &str, tokens: &[SrcTok], pound_idx: usize) -> Option<usize> {
    if tok_str(text, tokens[pound_idx]) != "#" {
        return None;
    }
    let mut next = pound_idx + 1;
    if next < tokens.len() && tok_str(text, tokens[next]) == "!" {
        next += 1;
    }
    if next >= tokens.len() || tok_str(text, tokens[next]) != "[" {
        return None;
    }
    let close = match_delim(text, tokens, next)?;
    Some(close + 1)
}

fn tok_str<'a>(text: &'a str, tok: SrcTok) -> &'a str {
    &text[tok.start..tok.end]
}

/// Find the closing delimiter matching `tokens[open]` (`(`, `[`, `{`).
fn match_delim(text: &str, tokens: &[SrcTok], open: usize) -> Option<usize> {
    let open_ch = tok_str(text, tokens[open]);
    let close_ch = match open_ch {
        "(" => ")",
        "[" => "]",
        "{" => "}",
        _ => return None,
    };
    let mut depth = 0usize;
    for (i, &tok) in tokens.iter().enumerate().skip(open) {
        let s = tok_str(text, tok);
        if s == open_ch {
            depth += 1;
        } else if s == close_ch {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// Check if an attribute `#[...]` at `pound_idx` is a trivial lint/inline/doc attribute to strip.
fn is_ignorable_attr(text: &str, tokens: &[SrcTok], pound_idx: usize) -> Option<usize> {
    if tok_str(text, tokens[pound_idx]) != "#" {
        return None;
    }
    let mut next = pound_idx + 1;
    if next < tokens.len() && tok_str(text, tokens[next]) == "!" {
        next += 1;
    }
    if next >= tokens.len() || tok_str(text, tokens[next]) != "[" {
        return None;
    }
    let close = match_delim(text, tokens, next)?;
    let inner = next + 1;
    if inner < close && tokens[inner].kind == SrcTokKind::Ident {
        let name = tok_str(text, tokens[inner]);
        if name == "doc" || STRIP_ATTRS.contains(&name) {
            return Some(close + 1);
        }
        // `#[clippy::...]` or `#[blaze::...]`
        if inner + 2 < close && tok_str(text, tokens[inner + 1]) == ":" && tok_str(text, tokens[inner + 2]) == ":" {
            if name == "clippy" || name == "blaze" {
                return Some(close + 1);
            }
        }
    }
    None
}

/// Extract clean header text between `start..end` tokens (e.g. `impl Foo` -> `impl Foo`).
fn compact_header(text: &str, tokens: &[SrcTok], start: usize, end: usize) -> String {
    let mut out = String::new();
    let mut prev_ident = false;
    for &t in &tokens[start..end] {
        let s = tok_str(text, t);
        let cur_ident = t.kind == SrcTokKind::Ident || t.kind == SrcTokKind::Lifetime;
        if prev_ident && cur_ident {
            out.push(' ');
        }
        out.push_str(s);
        prev_ident = cur_ident;
    }
    if out.len() > 64 {
        let mut trunc = 64;
        while !out.is_char_boundary(trunc) && trunc > 0 {
            trunc -= 1;
        }
        out.truncate(trunc);
    }
    out
}

/// Collect local variable bindings declared in a function's parameter list and body.
fn collect_locals(text: &str, tokens: &[SrcTok], param_open: usize, param_close: usize, body_open: usize, body_close: usize) -> HashSet<String> {
    let mut locals = HashSet::new();
    let mut add_if_local = |s: &str| {
        let first = s.as_bytes().first().copied().unwrap_or(0);
        if (first.is_ascii_lowercase() || first == b'_') && s != "_" && s != "self" && !is_keyword(s) {
            locals.insert(s.to_owned());
        }
    };

    // 1. Parameters: top-level `ident :` or `mut ident :` inside `( ... )`.
    let mut depth = 0usize;
    let mut i = param_open + 1;
    while i < param_close {
        let s = tok_str(text, tokens[i]);
        match s {
            "(" | "[" | "{" | "<" => depth += 1,
            ")" | "]" | "}" | ">" => depth = depth.saturating_sub(1),
            _ => {
                if depth == 0 && tokens[i].kind == SrcTokKind::Ident && i + 1 < param_close && tok_str(text, tokens[i + 1]) == ":" {
                    let is_colons = i + 2 < param_close && tok_str(text, tokens[i + 2]) == ":";
                    if !is_colons {
                        add_if_local(s);
                    }
                }
            }
        }
        i += 1;
    }

    // 2. Body bindings: `let [mut] x`, `for x in`, `|x, y|`, `Some(x)` / `Ok(x)` / `Err(x)` in `if let` / `while let` / `match` arms.
    let mut j = body_open + 1;
    while j < body_close {
        let s = tok_str(text, tokens[j]);
        if s == "let" {
            // Scan pattern until `:` or `=` or `;` at depth 0.
            let mut k = j + 1;
            let mut pdepth = 0usize;
            while k < body_close {
                let ks = tok_str(text, tokens[k]);
                if pdepth == 0 && (ks == "=" || ks == ";" || (ks == ":" && tok_str_opt(text, tokens, k + 1) != Some(":"))) {
                    break;
                }
                match ks {
                    "(" | "[" | "{" => pdepth += 1,
                    ")" | "]" | "}" => pdepth = pdepth.saturating_sub(1),
                    _ => {
                        if tokens[k].kind == SrcTokKind::Ident {
                            let prev = tok_str_opt(text, tokens, k.wrapping_sub(1));
                            let next = tok_str_opt(text, tokens, k + 1);
                            let is_path = prev == Some(":") || next == Some(":");
                            // Skip struct field names in `Foo { field: local }` (`field` followed by `:`)
                            let is_field_key = next == Some(":") && tok_str_opt(text, tokens, k + 2) != Some(":");
                            if !is_path && !is_field_key {
                                add_if_local(ks);
                            }
                        }
                    }
                }
                k += 1;
            }
            j = k;
            continue;
        }
        if s == "for" {
            let mut k = j + 1;
            while k < body_close && tok_str(text, tokens[k]) != "in" {
                if tokens[k].kind == SrcTokKind::Ident {
                    add_if_local(tok_str(text, tokens[k]));
                }
                k += 1;
            }
            j = k;
            continue;
        }
        // Simple closure parameters `|a, b|` (heuristic: not preceded by expression-ending ident/literal/`)`/`]`/`}`).
        if s == "|" {
            let prev_is_expr = j > body_open + 1 && matches!(
                tokens[j - 1].kind,
                SrcTokKind::Ident | SrcTokKind::Literal
            ) && !is_keyword(tok_str(text, tokens[j - 1]))
                || tok_str_opt(text, tokens, j - 1).is_some_and(|p| matches!(p, ")" | "]" | "}"));
            if !prev_is_expr {
                let mut k = j + 1;
                let mut valid = true;
                let mut found = Vec::new();
                while k < body_close && tok_str(text, tokens[k]) != "|" {
                    let ks = tok_str(text, tokens[k]);
                    if matches!(ks, ";" | "{" | "}" | "=>" | "=") {
                        valid = false;
                        break;
                    }
                    if tokens[k].kind == SrcTokKind::Ident {
                        let prev = tok_str_opt(text, tokens, k.wrapping_sub(1));
                        let next = tok_str_opt(text, tokens, k + 1);
                        if prev != Some(":") && next != Some(":") {
                            found.push(ks);
                        }
                    }
                    k += 1;
                }
                if valid && k < body_close && tok_str(text, tokens[k]) == "|" && k - j <= 24 {
                    for name in found {
                        add_if_local(name);
                    }
                    j = k + 1;
                    continue;
                }
            }
        }
        j += 1;
    }
    locals
}

fn tok_str_opt<'a>(text: &'a str, tokens: &[SrcTok], idx: usize) -> Option<&'a str> {
    tokens.get(idx).map(|&t| tok_str(text, t))
}

/// Normalize a slice of tokens into `(raw_tokens, alpha_tokens, alpha_lines, domain_idents)`.
/// Strips ignorable attributes and trailing commas before closing delimiters.
fn normalize_tokens(
    text: &str,
    tokens: &[SrcTok],
    range: core::ops::Range<usize>,
    own_name_idx: Option<usize>,
    locals: &HashSet<String>,
    body_start: usize,
) -> (Vec<String>, Vec<String>, Vec<usize>, Vec<String>) {
    let mut raw = Vec::with_capacity(range.len());
    let mut alpha = Vec::with_capacity(range.len());
    let mut lines = Vec::with_capacity(range.len());
    let mut domain = BTreeSet::new();
    let mut rename: HashMap<&str, String> = HashMap::new();

    let mut i = range.start;
    while i < range.end {
        if let Some(after_attr) = is_ignorable_attr(text, tokens, i) {
            if after_attr <= range.end {
                i = after_attr;
                continue;
            }
        }
        let tok = tokens[i];
        let s = tok_str(text, tok);

        // Strip trailing comma immediately before `)`, `]`, `}`.
        if s == "," && i + 1 < range.end && matches!(tok_str(text, tokens[i + 1]), ")" | "]" | "}") {
            i += 1;
            continue;
        }

        // Replace item's own name with `$FN` so renamed copies still match as `exact`.
        if own_name_idx == Some(i) {
            raw.push("$SELF_ITEM".to_owned());
            alpha.push("$SELF_ITEM".to_owned());
            lines.push(tok.line);
            i += 1;
            continue;
        }

        raw.push(s.to_owned());

        let is_local_occ = if tok.kind == SrcTokKind::Ident && locals.contains(s) {
            let prev = if i > range.start { Some(tok_str(text, tokens[i - 1])) } else { None };
            let next = if i + 1 < range.end { Some(tok_str(text, tokens[i + 1])) } else { None };
            let next2 = if i + 2 < range.end { Some(tok_str(text, tokens[i + 2])) } else { None };
            let after_dot_or_path = matches!(prev, Some(".") | Some(":"));
            let before_path_or_macro = next == Some("!") || (next == Some(":") && next2 == Some(":"));
            // In body, `field: expr` (single colon not after `let`) is a struct field name, not a local use.
            let is_struct_field = i >= body_start
                && next == Some(":")
                && next2 != Some(":")
                && matches!(prev, Some("{") | Some(","));
            !after_dot_or_path && !before_path_or_macro && !is_struct_field
        } else {
            false
        };

        if is_local_occ {
            let next_id = rename.len();
            let mapped = rename.entry(s).or_insert_with(|| format!("${next_id}"));
            alpha.push(mapped.clone());
        } else {
            alpha.push(s.to_owned());
            if tok.kind == SrcTokKind::Ident && !is_keyword(s) && !is_prelude(s) && s.len() > 1 {
                domain.insert(s.to_owned());
            }
        }
        lines.push(tok.line);
        i += 1;
    }

    (raw, alpha, lines, domain.into_iter().collect())
}

/// Returns true when a string literal is purely format placeholders (`"{}"`, `"{:?}: {}"`),
/// punctuation, or whitespace with fewer than 3 alphanumeric characters remaining.
fn is_pure_format_or_trivial(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut alnum = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                i += 2;
                continue;
            }
            // Skip balanced `{...}` format specifier.
            i += 1;
            let mut depth = 1usize;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'{' {
                    depth += 1;
                } else if bytes[i] == b'}' {
                    depth -= 1;
                }
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'}' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
            i += 2;
            continue;
        }
        if bytes[i].is_ascii_alphanumeric() {
            alnum += 1;
            if alnum >= 3 {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// Normalize a `const`/`static` RHS expression into `(tokens, compact_preview)`.
fn normalize_const_rhs(text: &str, tokens: &[SrcTok], range: core::ops::Range<usize>) -> (Vec<String>, String) {
    let mut out = Vec::with_capacity(range.len());
    let mut preview = String::new();
    let mut prev_word = false;
    let mut i = range.start;
    while i < range.end {
        if let Some(after) = skip_any_attr(text, tokens, i) {
            if after <= range.end {
                i = after;
                continue;
            }
        }
        let tok = tokens[i];
        let s = tok_str(text, tok);
        if s == "," && i + 1 < range.end && matches!(tok_str(text, tokens[i + 1]), ")" | "]" | "}") {
            i += 1;
            continue;
        }
        out.push(s.to_owned());
        if preview.len() < 84 {
            let cur_word = matches!(tok.kind, SrcTokKind::Ident | SrcTokKind::Literal | SrcTokKind::Lifetime);
            if prev_word && cur_word {
                preview.push(' ');
            }
            preview.push_str(s);
            prev_word = cur_word;
        }
        i += 1;
    }
    if preview.len() > 80 {
        let mut cut = 77;
        while !preview.is_char_boundary(cut) && cut > 0 {
            cut -= 1;
        }
        preview.truncate(cut);
        preview.push_str("...");
    }
    (out, preview)
}

/// Compact a token slice (stripping attributes and trailing commas) for normalized type field/variant shapes.
fn compact_shape_tokens(text: &str, tokens: &[SrcTok], mut i: usize, end: usize) -> String {
    let mut out = String::new();
    let mut prev_word = false;
    while i < end {
        if let Some(after) = skip_any_attr(text, tokens, i) {
            if after <= end {
                i = after;
                continue;
            }
        }
        let tok = tokens[i];
        let s = tok_str(text, tok);
        if s == "," && i + 1 < end && matches!(tok_str(text, tokens[i + 1]), ")" | "]" | "}" | ">") {
            i += 1;
            continue;
        }
        let cur_word = matches!(tok.kind, SrcTokKind::Ident | SrcTokKind::Literal | SrcTokKind::Lifetime);
        if prev_word && cur_word {
            out.push(' ');
        }
        out.push_str(s);
        prev_word = cur_word;
        i += 1;
    }
    out
}

/// Extract normalized sorted field/variant entries from a `struct` (`{...}` or `(...)`) or `enum` (`{...}`).
fn extract_type_entries(
    text: &str,
    tokens: &[SrcTok],
    open: usize,
    close: usize,
    is_tuple: bool,
    is_enum: bool,
) -> Vec<String> {
    let mut entries = Vec::new();
    let mut i = open + 1;
    let mut tuple_idx = 0usize;
    while i < close {
        // Find end of this comma-separated entry at depth 0.
        let entry_start = i;
        let mut paren = 0usize;
        let mut brack = 0usize;
        let mut brace = 0usize;
        let mut angle = 0usize;
        while i < close {
            if paren == 0 && brack == 0 && brace == 0 && angle == 0 {
                if let Some(after) = skip_any_attr(text, tokens, i) {
                    if after <= close {
                        i = after;
                        continue;
                    }
                }
            }
            let s = tok_str(text, tokens[i]);
            match s {
                "(" => paren += 1,
                ")" => paren = paren.saturating_sub(1),
                "[" => brack += 1,
                "]" => brack = brack.saturating_sub(1),
                "{" => brace += 1,
                "}" => brace = brace.saturating_sub(1),
                "<" => angle += 1,
                ">" => {
                    let is_arrow = i > entry_start && tok_str(text, tokens[i - 1]) == "-";
                    if !is_arrow {
                        angle = angle.saturating_sub(1);
                    }
                }
                "," if paren == 0 && brack == 0 && brace == 0 && angle == 0 => break,
                _ => {}
            }
            i += 1;
        }
        let entry_end = i;
        if i < close && tok_str(text, tokens[i]) == "," {
            i += 1;
        }
        // Trim leading attributes and visibility (`pub`, `pub(...)`).
        let mut k = entry_start;
        while k < entry_end {
            if let Some(after) = skip_any_attr(text, tokens, k) {
                if after <= entry_end {
                    k = after;
                    continue;
                }
            }
            if !is_enum && tok_str(text, tokens[k]) == "pub" {
                k += 1;
                if k < entry_end && tok_str(text, tokens[k]) == "(" {
                    if let Some(vc) = match_delim(text, tokens, k) {
                        if vc < entry_end {
                            k = vc + 1;
                        }
                    }
                }
                continue;
            }
            break;
        }
        if k >= entry_end {
            continue;
        }
        let shape = compact_shape_tokens(text, tokens, k, entry_end);
        if !shape.is_empty() {
            if is_tuple {
                entries.push(format!("_{tuple_idx}:{shape}"));
                tuple_idx += 1;
            } else {
                entries.push(shape);
            }
        }
    }
    entries.sort();
    entries.dedup();
    entries
}

/// Extract all string/byte-string/C-string literals from a tokenized file, skipping attributes,
/// `extern` ABIs, and pure format placeholders, while tracking enclosing item & const/static status.
fn extract_strings(
    file: &SourceFile,
    tokens: &[SrcTok],
    test_lines: &[bool],
    include_test_strings: bool,
) -> Vec<StringOcc> {
    let mut out = Vec::new();
    let mut scopes: Vec<(usize, String)> = Vec::new();
    // Active `const`/`static` RHS span: `(semi_tok_idx, label)`.
    let mut const_span: Option<(usize, String)> = None;

    let mut i = 0usize;
    while i < tokens.len() {
        while scopes.last().is_some_and(|&(end_idx, _)| i > end_idx) {
            scopes.pop();
        }
        if const_span.as_ref().is_some_and(|(end_idx, _)| i > *end_idx) {
            const_span = None;
        }

        // Skip ALL outer/inner attributes (`#[doc = ...]`, `#[expect(..., reason = ...)]`, `#[cfg(...)]`, etc.).
        if let Some(after) = skip_any_attr(&file.text, tokens, i) {
            i = after;
            continue;
        }

        let tok = tokens[i];
        let s = tok_str(&file.text, tok);

        // Track enclosing `mod`, `impl`, `fn`, `macro_rules!`, `const`/`static` for readable diagnostics.
        if s == "mod" && i + 2 < tokens.len() && tokens[i + 1].kind == SrcTokKind::Ident && tok_str(&file.text, tokens[i + 2]) == "{" {
            if let Some(close) = match_delim(&file.text, tokens, i + 2) {
                scopes.push((close, format!("mod {}", tok_str(&file.text, tokens[i + 1]))));
                i += 3;
                continue;
            }
        } else if s == "impl" {
            let mut k = i + 1;
            let mut angle = 0usize;
            while k < tokens.len() {
                let ks = tok_str(&file.text, tokens[k]);
                if ks == "<" {
                    angle += 1;
                } else if ks == ">" {
                    angle = angle.saturating_sub(1);
                } else if ks == "{" && angle == 0 {
                    if let Some(close) = match_delim(&file.text, tokens, k) {
                        scopes.push((close, compact_header(&file.text, tokens, i, k)));
                        i = k + 1;
                    }
                    break;
                } else if ks == ";" && angle == 0 {
                    break;
                }
                k += 1;
            }
            if k < tokens.len() && i == k + 1 {
                continue;
            }
        } else if s == "fn" && i + 2 < tokens.len() && tokens[i + 1].kind == SrcTokKind::Ident {
            let fn_name = tok_str(&file.text, tokens[i + 1]);
            let mut k = i + 2;
            if k < tokens.len() && tok_str(&file.text, tokens[k]) == "<" {
                let mut angle = 0usize;
                while k < tokens.len() {
                    let ks = tok_str(&file.text, tokens[k]);
                    if ks == "<" {
                        angle += 1;
                    } else if ks == ">" {
                        angle = angle.saturating_sub(1);
                        if angle == 0 {
                            k += 1;
                            break;
                        }
                    }
                    k += 1;
                }
            }
            if k < tokens.len() && tok_str(&file.text, tokens[k]) == "(" {
                if let Some(pc) = match_delim(&file.text, tokens, k) {
                    let mut b = pc + 1;
                    while b < tokens.len() {
                        let bs = tok_str(&file.text, tokens[b]);
                        if bs == "{" {
                            if let Some(close) = match_delim(&file.text, tokens, b) {
                                scopes.push((close, format!("fn {fn_name}")));
                                i = b + 1;
                            }
                            break;
                        }
                        if bs == ";" {
                            break;
                        }
                        b += 1;
                    }
                    if b < tokens.len() && i == b + 1 {
                        continue;
                    }
                }
            }
        } else if (s == "const" || s == "static") && const_span.is_none() {
            let mut name_idx = i + 1;
            if s == "static" && name_idx < tokens.len() && tok_str(&file.text, tokens[name_idx]) == "mut" {
                name_idx += 1;
            }
            if name_idx + 1 < tokens.len()
                && tokens[name_idx].kind == SrcTokKind::Ident
                && tok_str(&file.text, tokens[name_idx + 1]) == ":"
                && tok_str_opt(&file.text, tokens, name_idx + 2) != Some(":")
            {
                let cname = tok_str(&file.text, tokens[name_idx]);
                let mut k = name_idx + 2;
                let mut depth = 0usize;
                let mut found_eq = false;
                while k < tokens.len() {
                    let ks = tok_str(&file.text, tokens[k]);
                    match ks {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" => depth = depth.saturating_sub(1),
                        "=" if depth == 0 => found_eq = true,
                        ";" if depth == 0 => {
                            if found_eq {
                                const_span = Some((k, format!("{s} {cname}")));
                            }
                            break;
                        }
                        _ => {}
                    }
                    k += 1;
                }
            }
        }

        // Capture string / byte-string / C-string literals.
        if let Some((skind, suffix_start)) = tok.str_lit {
            // Skip `extern "C"` ABI strings.
            let is_extern_abi = i > 0 && tok_str(&file.text, tokens[i - 1]) == "extern";
            if !is_extern_abi {
                let is_test = file.whole_test || test_lines.get(tok.line.saturating_sub(1)).copied().unwrap_or(false);
                if include_test_strings || !is_test {
                    if let Some(decoded) = decode_string_literal(s, skind, suffix_start) {
                        if !decoded.is_empty() && !is_pure_format_or_trivial(&decoded) {
                            let (is_const_or_static, enclosing_item) = match &const_span {
                                Some((_, label)) => (true, qualify_name(&scopes, label)),
                                None => {
                                    let enc = if scopes.is_empty() {
                                        "<top-level>".to_owned()
                                    } else {
                                        scopes.iter().map(|(_, l)| l.as_str()).collect::<Vec<_>>().join("::")
                                    };
                                    (false, enc)
                                }
                            };
                            out.push(StringOcc {
                                krate: file.krate.clone(),
                                path: file.rel_path.clone(),
                                line: tok.line,
                                col: tok.col,
                                start_byte: tok.start,
                                end_byte: tok.end,
                                enclosing_item,
                                is_const_or_static,
                                text: decoded,
                            });
                        }
                    }
                }
            }
        }

        i += 1;
    }

    out
}

/// Extract all non-test items (`fn`, `macro`, `struct`, `enum`), `const`/`static` items, `struct`/`enum`
/// type shapes, and string literals from one source file in a single lex pass.
fn extract_file(
    file: &SourceFile,
    test_lines: &[bool],
    wanted_kinds: &HashSet<ItemKind>,
    min_lines: usize,
    min_tokens: usize,
    want_consts: bool,
    want_types: bool,
    type_min_fields: usize,
    want_strings: bool,
    include_test_strings: bool,
) -> ExtractedFile {
    let tokens = lex_source(&file.text);
    let strings = if want_strings && (!file.whole_test || include_test_strings) {
        extract_strings(file, &tokens, test_lines, include_test_strings)
    } else {
        Vec::new()
    };

    if file.whole_test {
        return ExtractedFile {
            items: Vec::new(),
            consts: Vec::new(),
            types: Vec::new(),
            strings,
        };
    }

    let mut items = Vec::new();
    let mut consts = Vec::new();
    let mut types = Vec::new();
    let mut name_counts: HashMap<String, usize> = HashMap::new();
    // Scope stack: `(closing_brace_tok_idx, scope_label)`.
    let mut scopes: Vec<(usize, String)> = Vec::new();

    let mut i = 0usize;
    while i < tokens.len() {
        while scopes.last().is_some_and(|&(end_idx, _)| i > end_idx) {
            scopes.pop();
        }
        // Skip outer/inner attributes so strings/tokens inside attributes never confuse item dispatch.
        if let Some(after) = skip_any_attr(&file.text, &tokens, i) {
            i = after;
            continue;
        }
        let s = tok_str(&file.text, tokens[i]);

        // Enter `mod <name> { ... }`
        if s == "mod" && i + 2 < tokens.len() && tokens[i + 1].kind == SrcTokKind::Ident {
            if tok_str(&file.text, tokens[i + 2]) == "{" {
                if let Some(close) = match_delim(&file.text, &tokens, i + 2) {
                    let mod_name = tok_str(&file.text, tokens[i + 1]);
                    scopes.push((close, format!("mod {mod_name}")));
                    i += 3;
                    continue;
                }
            }
        }

        // Enter `impl ... { ... }`
        if s == "impl" {
            let mut k = i + 1;
            let mut angle = 0usize;
            while k < tokens.len() {
                let ks = tok_str(&file.text, tokens[k]);
                if ks == "<" {
                    angle += 1;
                } else if ks == ">" {
                    angle = angle.saturating_sub(1);
                } else if ks == "{" && angle == 0 {
                    if let Some(close) = match_delim(&file.text, &tokens, k) {
                        let label = compact_header(&file.text, &tokens, i, k);
                        scopes.push((close, label));
                        i = k + 1;
                    }
                    break;
                } else if ks == ";" && angle == 0 {
                    break;
                }
                k += 1;
            }
            if k < tokens.len() && i == k + 1 {
                continue;
            }
        }

        // Extract `fn <name>(...) ... { ... }`
        if s == "fn" && i + 2 < tokens.len() && tokens[i + 1].kind == SrcTokKind::Ident {
            // Skip `fn(...)` function pointer types (where `(` immediately follows `fn`).
            let name_idx = i + 1;
            let fn_name = tok_str(&file.text, tokens[name_idx]);
            // Find `(` for params (skipping optional generics `<...>`).
            let mut k = name_idx + 1;
            if k < tokens.len() && tok_str(&file.text, tokens[k]) == "<" {
                let mut angle = 0usize;
                while k < tokens.len() {
                    let ks = tok_str(&file.text, tokens[k]);
                    if ks == "<" {
                        angle += 1;
                    } else if ks == ">" {
                        angle = angle.saturating_sub(1);
                        if angle == 0 {
                            k += 1;
                            break;
                        }
                    }
                    k += 1;
                }
            }
            if k < tokens.len() && tok_str(&file.text, tokens[k]) == "(" {
                if let Some(param_close) = match_delim(&file.text, &tokens, k) {
                    // Find body `{` before `;`.
                    let mut b = param_close + 1;
                    let mut found_body = None;
                    while b < tokens.len() {
                        let bs = tok_str(&file.text, tokens[b]);
                        if bs == "{" {
                            found_body = Some(b);
                            break;
                        }
                        if bs == ";" {
                            break;
                        }
                        b += 1;
                    }
                    if let Some(body_open) = found_body {
                        if let Some(body_close) = match_delim(&file.text, &tokens, body_open) {
                            let start_line = tokens[i].line;
                            let end_line = tokens[body_close].line;
                            let is_test = test_lines.get(start_line.saturating_sub(1)).copied().unwrap_or(false);
                            if !is_test && wanted_kinds.contains(&ItemKind::Fn) {
                                let lines_len = end_line.saturating_sub(start_line) + 1;
                                if lines_len >= min_lines {
                                    let locals = collect_locals(&file.text, &tokens, k, param_close, body_open, body_close);
                                    let (raw_tokens, alpha_tokens, alpha_lines, domain_idents) =
                                        normalize_tokens(&file.text, &tokens, i..body_close + 1, Some(name_idx), &locals, body_open);
                                    if alpha_tokens.len() >= min_tokens {
                                        let qualified = qualify_name(&scopes, fn_name);
                                        let canonical_id = make_canonical_id(&file.rel_path, ItemKind::Fn, &qualified, &mut name_counts);
                                        let raw_hash = hash_token_strings(&raw_tokens);
                                        let alpha_hash = hash_token_strings(&alpha_tokens);
                                        items.push(RawItem {
                                            krate: file.krate.clone(),
                                            path: file.rel_path.clone(),
                                            kind: ItemKind::Fn,
                                            name: qualified,
                                            canonical_id,
                                            start_line,
                                            end_line,
                                            start_byte: tokens[i].start,
                                            end_byte: tokens[body_close].end,
                                            raw_tokens,
                                            alpha_tokens,
                                            alpha_lines,
                                            domain_idents,
                                            raw_hash,
                                            alpha_hash,
                                        });
                                    }
                                }
                            }
                            i = body_close + 1;
                            continue;
                        }
                    }
                }
            }
        }

        // Extract `macro_rules! <name> { ... }`
        if s == "macro_rules"
            && i + 3 < tokens.len()
            && tok_str(&file.text, tokens[i + 1]) == "!"
            && tokens[i + 2].kind == SrcTokKind::Ident
            && matches!(tok_str(&file.text, tokens[i + 3]), "{" | "(" | "[")
        {
            if let Some(close) = match_delim(&file.text, &tokens, i + 3) {
                let start_line = tokens[i].line;
                let end_line = tokens[close].line;
                let is_test = test_lines.get(start_line.saturating_sub(1)).copied().unwrap_or(false);
                if !is_test && wanted_kinds.contains(&ItemKind::Macro) {
                    let lines_len = end_line.saturating_sub(start_line) + 1;
                    if lines_len >= min_lines {
                        let empty = HashSet::new();
                        let (raw_tokens, alpha_tokens, alpha_lines, domain_idents) =
                            normalize_tokens(&file.text, &tokens, i..close + 1, Some(i + 2), &empty, i + 3);
                        if alpha_tokens.len() >= min_tokens {
                            let mname = tok_str(&file.text, tokens[i + 2]);
                            let qualified = qualify_name(&scopes, mname);
                            let canonical_id = make_canonical_id(&file.rel_path, ItemKind::Macro, &qualified, &mut name_counts);
                            let raw_hash = hash_token_strings(&raw_tokens);
                            let alpha_hash = hash_token_strings(&alpha_tokens);
                            items.push(RawItem {
                                krate: file.krate.clone(),
                                path: file.rel_path.clone(),
                                kind: ItemKind::Macro,
                                name: qualified,
                                canonical_id,
                                start_line,
                                end_line,
                                start_byte: tokens[i].start,
                                end_byte: tokens[close].end,
                                raw_tokens,
                                alpha_tokens,
                                alpha_lines,
                                domain_idents,
                                raw_hash,
                                alpha_hash,
                            });
                        }
                    }
                }
                i = close + 1;
                continue;
            }
        }

        // Extract `const NAME: Type = EXPR;` and `static [mut] NAME: Type = EXPR;`
        if (s == "const" || s == "static") && want_consts {
            let prev_ok = i == 0 || !matches!(tok_str(&file.text, tokens[i - 1]), "<" | "," | ":");
            let is_static = s == "static";
            let mut name_idx = i + 1;
            if is_static && name_idx < tokens.len() && tok_str(&file.text, tokens[name_idx]) == "mut" {
                name_idx += 1;
            }
            if prev_ok
                && name_idx + 2 < tokens.len()
                && tokens[name_idx].kind == SrcTokKind::Ident
                && tok_str(&file.text, tokens[name_idx]) != "_"
                && tok_str(&file.text, tokens[name_idx + 1]) == ":"
                && tok_str_opt(&file.text, &tokens, name_idx + 2) != Some(":")
            {
                let mut k = name_idx + 2;
                let mut depth = 0usize;
                let mut eq_idx = None;
                let mut semi_idx = None;
                while k < tokens.len() {
                    let ks = tok_str(&file.text, tokens[k]);
                    match ks {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" => {
                            if depth == 0 {
                                break;
                            }
                            depth -= 1;
                        }
                        "=" if depth == 0 && eq_idx.is_none() => eq_idx = Some(k),
                        ";" if depth == 0 => {
                            semi_idx = Some(k);
                            break;
                        }
                        _ => {}
                    }
                    k += 1;
                }
                if let (Some(eq), Some(semi)) = (eq_idx, semi_idx) {
                    let start_line = tokens[i].line;
                    let end_line = tokens[semi].line;
                    let is_test = test_lines.get(start_line.saturating_sub(1)).copied().unwrap_or(false);
                    if !is_test && eq + 1 < semi {
                        let (rhs_tokens, rhs_preview) = normalize_const_rhs(&file.text, &tokens, eq + 1..semi);
                        if !rhs_tokens.is_empty() {
                            let leaf_name = tok_str(&file.text, tokens[name_idx]).to_owned();
                            let qualified_name = qualify_name(&scopes, &leaf_name);
                            let kind = if is_static { ItemKind::Static } else { ItemKind::Const };
                            let canonical_id = make_canonical_id(&file.rel_path, kind, &qualified_name, &mut name_counts);
                            let rhs_hash = hash_token_strings(&rhs_tokens);
                            consts.push(RawConst {
                                krate: file.krate.clone(),
                                path: file.rel_path.clone(),
                                is_static,
                                leaf_name,
                                qualified_name,
                                canonical_id,
                                start_line,
                                end_line,
                                start_byte: tokens[i].start,
                                end_byte: tokens[semi].end,
                                rhs_tokens,
                                rhs_hash,
                                rhs_preview,
                            });
                        }
                    }
                    i = semi + 1;
                    continue;
                }
            }
        }

        // Extract `struct <Name> ...` / `enum <Name> ...` (for `type` tier and optional `item_kinds`)
        if (s == "struct" || s == "enum") && i + 2 < tokens.len() && tokens[i + 1].kind == SrcTokKind::Ident {
            let kind = if s == "struct" { ItemKind::Struct } else { ItemKind::Enum };
            let want_legacy = !want_types && wanted_kinds.contains(&kind);
            if want_types || want_legacy {
                let mut b = i + 2;
                let mut angle = 0usize;
                let mut saw_where = false;
                let mut found_body: Option<(usize, bool)> = None; // (open_idx, is_tuple)
                while b < tokens.len() {
                    let bs = tok_str(&file.text, tokens[b]);
                    if bs == "<" {
                        angle += 1;
                    } else if bs == ">" {
                        let is_arrow = b > i + 2 && tok_str(&file.text, tokens[b - 1]) == "-";
                        if !is_arrow {
                            angle = angle.saturating_sub(1);
                        }
                    } else if angle == 0 {
                        if bs == "where" {
                            saw_where = true;
                        } else if bs == "{" {
                            found_body = Some((b, false));
                            break;
                        } else if bs == "(" && kind == ItemKind::Struct && !saw_where {
                            found_body = Some((b, true));
                            break;
                        } else if bs == ";" {
                            break;
                        }
                    }
                    b += 1;
                }
                if let Some((open, is_tuple)) = found_body {
                    if let Some(close) = match_delim(&file.text, &tokens, open) {
                        let mut end_tok = close;
                        if is_tuple {
                            let mut k = close + 1;
                            while k < tokens.len() && tok_str(&file.text, tokens[k]) != ";" {
                                k += 1;
                            }
                            if k < tokens.len() {
                                end_tok = k;
                            }
                        }
                        let start_line = tokens[i].line;
                        let end_line = tokens[end_tok].line;
                        let is_test = test_lines.get(start_line.saturating_sub(1)).copied().unwrap_or(false);
                        let tname = tok_str(&file.text, tokens[i + 1]);
                        if !is_test && want_types {
                            let entries = extract_type_entries(
                                &file.text,
                                &tokens,
                                open,
                                close,
                                is_tuple,
                                kind == ItemKind::Enum,
                            );
                            if entries.len() >= type_min_fields {
                                let qualified = qualify_name(&scopes, tname);
                                let canonical_id = make_canonical_id(&file.rel_path, kind, &qualified, &mut name_counts);
                                let shape_hash = hash_token_strings(&entries);
                                types.push(RawType {
                                    krate: file.krate.clone(),
                                    path: file.rel_path.clone(),
                                    kind,
                                    name: qualified,
                                    canonical_id,
                                    start_line,
                                    end_line,
                                    start_byte: tokens[i].start,
                                    end_byte: tokens[end_tok].end,
                                    entries,
                                    shape_hash,
                                });
                            }
                        } else if !is_test && want_legacy && !is_tuple && end_line.saturating_sub(start_line) + 1 >= min_lines {
                            let empty = HashSet::new();
                            let (raw_tokens, alpha_tokens, alpha_lines, domain_idents) =
                                normalize_tokens(&file.text, &tokens, i..close + 1, Some(i + 1), &empty, open);
                            if alpha_tokens.len() >= min_tokens {
                                let qualified = qualify_name(&scopes, tname);
                                let canonical_id = make_canonical_id(&file.rel_path, kind, &qualified, &mut name_counts);
                                let raw_hash = hash_token_strings(&raw_tokens);
                                let alpha_hash = hash_token_strings(&alpha_tokens);
                                items.push(RawItem {
                                    krate: file.krate.clone(),
                                    path: file.rel_path.clone(),
                                    kind,
                                    name: qualified,
                                    canonical_id,
                                    start_line,
                                    end_line,
                                    start_byte: tokens[i].start,
                                    end_byte: tokens[close].end,
                                    raw_tokens,
                                    alpha_tokens,
                                    alpha_lines,
                                    domain_idents,
                                    raw_hash,
                                    alpha_hash,
                                });
                            }
                        }
                        i = end_tok + 1;
                        continue;
                    }
                }
            }
        }

        i += 1;
    }

    ExtractedFile { items, consts, types, strings }
}

fn qualify_name(scopes: &[(usize, String)], leaf: &str) -> String {
    if scopes.is_empty() {
        leaf.to_owned()
    } else {
        let mut out = String::new();
        for (_, label) in scopes {
            out.push_str(label);
            out.push_str("::");
        }
        out.push_str(leaf);
        out
    }
}

fn make_canonical_id(path: &str, kind: ItemKind, name: &str, counts: &mut HashMap<String, usize>) -> String {
    let base = format!("{path}::{}::{name}", kind.as_str());
    let entry = counts.entry(base.clone()).or_insert(0);
    *entry += 1;
    if *entry == 1 { base } else { format!("{base}#{}", *entry) }
}

/// Walk `dirs` under `root`, skipping test files & test modules unless `keep_test_files` is set.
fn collect_sources(
    root: &Path,
    dirs: &[String],
    skip: &HashSet<String>,
    include_examples: bool,
    skip_generated: bool,
    keep_test_files: bool,
    tests: &Tests,
) -> Vec<(SourceFile, Vec<bool>)> {
    let workspace_members = fs::read_to_string(root.join("Cargo.toml")).ok().map(|text| {
        let apps_text = fs::read_to_string(root.join(ratchet::APPS_MANIFEST)).ok();
        ratchet::Workspaces::of(&text, apps_text.as_deref())
    });
    let mut all_paths: Vec<Vec<String>> = Vec::new();
    for dir in dirs {
        let top = root.join(dir);
        if !top.is_dir() {
            fail(SCRIPT, &format!("directory {} does not exist", top.display()));
        }
        walk_rs_files(&top, &mut vec![dir.clone()], include_examples, skip_generated, keep_test_files, &mut all_paths);
    }
    all_paths.sort();

    // Filter `crates/` to workspace members when Cargo.toml lists them (honoring multi-segment globs & exclude).
    if let Some(ref members) = workspace_members {
        if !members.root.globs.is_empty() || members.apps.as_ref().is_some_and(|a| !a.globs.is_empty()) {
            all_paths.retain(|parts| {
                if parts.first().map(String::as_str) != Some("crates") || parts.len() < 2 {
                    return true;
                }
                members.holds_file(parts)
            });
        }
    }

    let known: BTreeSet<String> = all_paths.iter().map(|p| p.join("/")).collect();
    let mut manifests: BTreeMap<Vec<String>, Option<String>> = BTreeMap::new();
    let mut work: Vec<(Vec<String>, String, String, PathBuf)> = Vec::with_capacity(all_paths.len());
    for parts in all_paths {
        let rel = parts.join("/");
        let krate = crate_name_of(root, &parts, &mut manifests);
        if skip.contains(&krate) {
            continue;
        }
        let full = parts.iter().fold(root.to_path_buf(), |p, s| p.join(s));
        work.push((parts, rel, krate, full));
    }

    // Parallel file read + test-line scan across cores (`Tests::of` runs regexes per line).
    let jobs = std::thread::available_parallelism().map_or(4, core::num::NonZeroUsize::get).min(16);
    let mut test_files: BTreeSet<String> = BTreeSet::new();
    let mut children: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut loaded: Vec<(Vec<String>, String, String, Vec<bool>)> = Vec::with_capacity(work.len());

    fan_out(
        jobs,
        &work,
        |(parts, rel, krate, full)| {
            let Ok(bytes) = fs::read(full) else {
                fail(SCRIPT, &format!("{} could not be read", full.display()));
            };
            let text = universal_newlines(String::from_utf8_lossy(&bytes).into_owned());
            let found = tests.of(&text);
            (parts.clone(), rel.clone(), krate.clone(), text, found)
        },
        |(parts, rel, krate, text, found)| {
            if is_test_path(&parts) || found.whole {
                test_files.insert(rel.clone());
            }
            for (mod_name, in_test) in &found.mods {
                for target in module_files(&parts, mod_name) {
                    if !known.contains(&target) {
                        continue;
                    }
                    if *in_test {
                        test_files.insert(target.clone());
                    }
                    children.entry(rel.clone()).or_default().push(target);
                }
            }
            loaded.push((parts, krate, text, found.test));
        },
    );

    let mut todo: Vec<String> = test_files.iter().cloned().collect();
    while let Some(path) = todo.pop() {
        for child in children.get(&path).into_iter().flatten() {
            if test_files.insert(child.clone()) {
                todo.push(child.clone());
            }
        }
    }

    loaded
        .into_iter()
        .filter_map(|(parts, krate, text, tlines)| {
            let rel = parts.join("/");
            let whole_test = test_files.contains(&rel);
            if whole_test && !keep_test_files {
                None
            } else {
                Some((SourceFile { krate, rel_path: rel, text, whole_test }, tlines))
            }
        })
        .collect()
}

fn walk_rs_files(
    dir: &Path,
    prefix: &mut Vec<String>,
    include_examples: bool,
    skip_generated: bool,
    keep_test_files: bool,
    out: &mut Vec<Vec<String>>,
) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut names: Vec<String> = entries
        .filter_map(Result::ok)
        .filter_map(|e| e.file_name().into_string().ok())
        .collect();
    names.sort();
    for name in names {
        if name == "target" || name == ".git" {
            continue;
        }
        let path = dir.join(&name);
        let Ok(meta) = fs::symlink_metadata(&path) else { continue };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            if (!keep_test_files && TEST_DIRS.contains(&name.as_str()))
                || (!include_examples && name == "examples")
                || (skip_generated && name == "generated")
            {
                continue;
            }
            prefix.push(name);
            walk_rs_files(&path, prefix, include_examples, skip_generated, keep_test_files, out);
            prefix.pop();
        } else if name.ends_with(".rs") {
            if skip_generated && (name == "generated.rs" || name.ends_with("_generated.rs") || name.ends_with(".gen.rs")) {
                continue;
            }
            let mut p = prefix.clone();
            p.push(name);
            out.push(p);
        }
    }
}

fn is_test_path(parts: &[String]) -> bool {
    if parts.iter().any(|p| TEST_DIRS.contains(&p.as_str())) {
        return true;
    }
    let Some(file) = parts.last().map(String::as_str) else { return false };
    TEST_FILES.contains(&file) || file.ends_with("_tests.rs") || file.ends_with("_test.rs")
}

fn module_files(parts: &[String], name: &str) -> Vec<String> {
    let Some((file, dir)) = parts.split_last() else { return Vec::new() };
    let is_root = ROOT_FILES.contains(&file.as_str()) || dir.last().map(String::as_str) == Some("bin");
    let mut base = dir.to_vec();
    if !is_root {
        base.push(file.trim_end_matches(".rs").to_owned());
    }
    let prefix = if base.is_empty() { String::new() } else { format!("{}/", base.join("/")) };
    vec![format!("{prefix}{name}.rs"), format!("{prefix}{name}/mod.rs")]
}

fn crate_name_of(root: &Path, parts: &[String], cache: &mut BTreeMap<Vec<String>, Option<String>>) -> String {
    ratchet::package_of(root, parts, cache)
}

/// Intern tokens across all extracted items and precompute 5-gram shingles + diversity.
/// Returns `(items, local_sentinel_id, vocab)`.
fn intern_items(raw_items: Vec<RawItem>) -> (Vec<Item>, u32, Vec<String>) {
    let mut dict: HashMap<String, u32> = HashMap::new();
    let mut vocab: Vec<String> = Vec::new();
    let mut intern = |s: &str| -> u32 {
        if let Some(&id) = dict.get(s) {
            id
        } else {
            let id = vocab.len() as u32;
            vocab.push(s.to_owned());
            dict.insert(s.to_owned(), id);
            id
        }
    };
    let local_sentinel = intern("$V");

    let items = raw_items
        .into_iter()
        .map(|r| {
            let raw_ids: Vec<u32> = r.raw_tokens.iter().map(|s| intern(s)).collect();
            let alpha_ids: Vec<u32> = r.alpha_tokens.iter().map(|s| intern(s)).collect();
            let block_ids: Vec<u32> = r
                .alpha_tokens
                .iter()
                .zip(alpha_ids.iter())
                .map(|(s, &aid)| {
                    if s.starts_with('$') && s != "$SELF_ITEM" {
                        local_sentinel
                    } else {
                        aid
                    }
                })
                .collect();
            let mut domain_ids: Vec<u32> = r.domain_idents.iter().map(|s| intern(s)).collect();
            domain_ids.sort_unstable();
            domain_ids.dedup();

            // 5-gram shingles over interned `alpha_ids` (fast u32 mix; only used for in-run indexing).
            let mut shingles = Vec::new();
            if alpha_ids.len() >= 5 {
                let mut seen: FxSet<u64> = FxSet::default();
                seen.reserve(alpha_ids.len());
                for w in alpha_ids.windows(5) {
                    let h = hash_u32_slice(w);
                    if seen.insert(h) {
                        shingles.push(h);
                    }
                }
            }
            // Structural diversity: unique 4-grams / total 4-grams.
            let diversity = token_diversity(&alpha_ids);

            Item {
                krate: r.krate,
                path: r.path,
                kind: r.kind,
                name: r.name,
                canonical_id: r.canonical_id,
                start_line: r.start_line,
                end_line: r.end_line,
                start_byte: r.start_byte,
                end_byte: r.end_byte,
                raw_ids,
                alpha_ids,
                block_ids,
                alpha_lines: r.alpha_lines,
                domain_ids,
                raw_hash: r.raw_hash,
                alpha_hash: r.alpha_hash,
                shingles,
                diversity,
            }
        })
        .collect();
    (items, local_sentinel, vocab)
}

fn token_diversity(tokens: &[u32]) -> f64 {
    if tokens.len() < 4 {
        return 1.0;
    }
    let total = tokens.len() - 3;
    let mut seen: FxSet<u64> = FxSet::default();
    seen.reserve(total);
    for w in tokens.windows(4) {
        seen.insert(hash_u32_slice(w));
    }
    seen.len() as f64 / total as f64
}

fn sorted_jaccard(a: &[u32], b: &[u32]) -> f64 {
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    let (mut i, mut j, mut inter) = (0usize, 0usize, 0usize);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            core::cmp::Ordering::Less => i += 1,
            core::cmp::Ordering::Greater => j += 1,
            core::cmp::Ordering::Equal => {
                inter += 1;
                i += 1;
                j += 1;
            }
        }
    }
    let union = a.len() + b.len() - inter;
    if union == 0 { 1.0 } else { inter as f64 / union as f64 }
}

/// Exact LCS length between two interned token sequences, bounded in cost (rule 18).
/// Strips common prefix & suffix first; for very long sequences (> 900 tokens after trimming),
/// computes LCS over 3-gram hashes at stride 2 so worst-case work is strictly bounded.
fn lcs_similarity(a: &[u32], b: &[u32]) -> f64 {
    if a.is_empty() || b.is_empty() {
        return 0.0;
    }
    let total = a.len() + b.len();
    let mut pref = 0usize;
    let min_len = a.len().min(b.len());
    while pref < min_len && a[pref] == b[pref] {
        pref += 1;
    }
    let mut suff = 0usize;
    while suff < min_len - pref && a[a.len() - 1 - suff] == b[b.len() - 1 - suff] {
        suff += 1;
    }
    let ma = &a[pref..a.len() - suff];
    let mb = &b[pref..b.len() - suff];
    if ma.is_empty() || mb.is_empty() {
        return (2 * (pref + suff)) as f64 / total as f64;
    }

    let mid_lcs = if ma.len().saturating_mul(mb.len()) <= 400_000 {
        lcs_dp(ma, mb)
    } else {
        // Bounded fallback: stride-2 3-gram sequence DP (never unbounded O(N^2) on huge functions).
        let ca: Vec<u64> = ma.windows(3).step_by(2).map(hash_u32_slice).collect();
        let cb: Vec<u64> = mb.windows(3).step_by(2).map(hash_u32_slice).collect();
        let lcs_chunks = lcs_dp_u64(&ca, &cb);
        (lcs_chunks * 2).min(ma.len().min(mb.len()))
    };
    (2 * (pref + suff + mid_lcs)) as f64 / total as f64
}

fn lcs_dp(a: &[u32], b: &[u32]) -> usize {
    let (short, long) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    let mut prev = vec![0u32; short.len() + 1];
    let mut curr = vec![0u32; short.len() + 1];
    for &x in long {
        curr[0] = 0;
        for (j, &y) in short.iter().enumerate() {
            curr[j + 1] = if x == y {
                prev[j] + 1
            } else {
                prev[j + 1].max(curr[j])
            };
        }
        core::mem::swap(&mut prev, &mut curr);
    }
    prev[short.len()] as usize
}

fn lcs_dp_u64(a: &[u64], b: &[u64]) -> usize {
    let (short, long) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    let mut prev = vec![0u32; short.len() + 1];
    let mut curr = vec![0u32; short.len() + 1];
    for &x in long {
        curr[0] = 0;
        for (j, &y) in short.iter().enumerate() {
            curr[j + 1] = if x == y {
                prev[j] + 1
            } else {
                prev[j + 1].max(curr[j])
            };
        }
        core::mem::swap(&mut prev, &mut curr);
    }
    prev[short.len()] as usize
}

fn items_overlap(a: &Item, b: &Item) -> bool {
    a.path == b.path && a.start_line <= b.end_line && b.start_line <= a.end_line
}

/// Run all requested detection tiers and return all raw matched pairs.
fn detect_pairs(
    args: &Args,
    root: &Path,
    items: &[Item],
    local_sentinel: u32,
    vocab: &[String],
    sources: &HashMap<String, String>,
) -> Vec<MatchPair> {
    let want = |k: &str| args.kinds.iter().any(|s| s == k);
    let mut pairs = Vec::new();
    let mut matched_item_pairs: HashSet<(usize, usize)> = HashSet::new();

    // 1. Exact clones (Type-1)
    if want("exact") {
        let mut by_hash: BTreeMap<(ItemKind, [u8; 32]), Vec<usize>> = BTreeMap::new();
        for (idx, item) in items.iter().enumerate() {
            by_hash.entry((item.kind, item.raw_hash)).or_default().push(idx);
        }
        for members in by_hash.into_values() {
            if members.len() < 2 {
                continue;
            }
            for x in 0..members.len() {
                for y in x + 1..members.len() {
                    let (a, b) = (members[x], members[y]);
                    if items_overlap(&items[a], &items[b]) {
                        continue;
                    }
                    if matched_item_pairs.insert((a, b)) {
                        pairs.push(MatchPair {
                            pair_id: pair_id_for(&items[a].canonical_id, &items[b].canonical_id, None),
                            tier: DupTier::Exact,
                            a,
                            b,
                            score: 1.0,
                            ident_sim: 1.0,
                            block: None,
                        });
                    }
                }
            }
        }
    }

    // 2. Local-α clones (Type-2)
    if want("alpha") {
        let mut by_hash: BTreeMap<(ItemKind, [u8; 32]), Vec<usize>> = BTreeMap::new();
        for (idx, item) in items.iter().enumerate() {
            by_hash.entry((item.kind, item.alpha_hash)).or_default().push(idx);
        }
        for members in by_hash.into_values() {
            if members.len() < 2 {
                continue;
            }
            for x in 0..members.len() {
                for y in x + 1..members.len() {
                    let (a, b) = (members[x], members[y]);
                    if items_overlap(&items[a], &items[b]) || matched_item_pairs.contains(&(a, b)) {
                        continue;
                    }
                    matched_item_pairs.insert((a, b));
                    let ident_sim = sorted_jaccard(&items[a].domain_ids, &items[b].domain_ids);
                    pairs.push(MatchPair {
                        pair_id: pair_id_for(&items[a].canonical_id, &items[b].canonical_id, None),
                        tier: DupTier::Alpha,
                        a,
                        b,
                        score: 0.98,
                        ident_sim,
                        block: None,
                    });
                }
            }
        }
    }

    // 3. Near duplicates (Type-3): IDF-weighted 5-gram inverted index + exact token LCS + domain-ident overlap
    if want("near") {
        detect_near(args, items, &mut matched_item_pairs, &mut pairs);
    }

    // 4. Sub-function duplicated blocks (Winnowing + maximal bijective α-extension)
    // Skip any pair already in the same item-level duplicate component so block hits don't duplicate near/exact groups.
    if want("block") {
        let mut comp = UnionFind::new(items.len());
        for &(a, b) in &matched_item_pairs {
            comp.union(a, b);
        }
        detect_blocks(args, items, local_sentinel, &mut comp, &mut pairs);
    }

    // 5. Optional semantic duplicates via external OpenAI-compatible embedding server
    if want("semantic") || args.embed_url.is_some() {
        if let Some(ref url) = args.embed_url {
            detect_semantic(args, root, url, items, vocab, sources, &mut matched_item_pairs, &mut pairs);
        }
    }

    pairs
}

fn detect_near(
    args: &Args,
    items: &[Item],
    matched: &mut HashSet<(usize, usize)>,
    out: &mut Vec<MatchPair>,
) {
    // Partition by ItemKind so functions only compare with functions, macros with macros, etc.
    let mut by_kind: BTreeMap<ItemKind, Vec<usize>> = BTreeMap::new();
    for (idx, item) in items.iter().enumerate() {
        // Reject ultra-repetitive lookup/match tables (low 4-gram diversity) from near-dup matching.
        if item.diversity >= 0.35 && !item.shingles.is_empty() {
            by_kind.entry(item.kind).or_default().push(idx);
        }
    }

    for indices in by_kind.into_values() {
        if indices.len() < 2 {
            continue;
        }
        let n = indices.len() as f64;
        // Build inverted index over 5-gram shingles (FxMap for fast integer hashing).
        let mut postings: FxMap<u64, Vec<usize>> = FxMap::default();
        for &idx in &indices {
            for &sh in &items[idx].shingles {
                postings.entry(sh).or_default().push(idx);
            }
        }
        // Drop unique (df < 2) and ubiquitous (df > max_df) shingles to stay O(N) and kill boilerplate.
        let max_df = ((indices.len() / 50).clamp(12, 32)) as usize;
        let mut idf_map: FxMap<u64, f64> = FxMap::default();
        for (&sh, list) in &postings {
            if list.len() >= 2 && list.len() <= max_df {
                idf_map.insert(sh, (n / list.len() as f64).ln().max(0.1));
            }
        }
        let mut total_idf: FxMap<usize, f64> = FxMap::default();
        total_idf.reserve(indices.len());
        for &idx in &indices {
            let sum: f64 = items[idx].shingles.iter().filter_map(|sh| idf_map.get(sh)).sum();
            total_idf.insert(idx, sum);
        }

        // Accumulate candidate pairs.
        let mut cands: FxMap<(usize, usize), (u32, f64)> = FxMap::default();
        for (&sh, list) in &postings {
            let Some(&w) = idf_map.get(&sh) else { continue };
            for x in 0..list.len() {
                for y in x + 1..list.len() {
                    let (a, b) = if list[x] < list[y] { (list[x], list[y]) } else { (list[y], list[x]) };
                    if matched.contains(&(a, b)) {
                        continue;
                    }
                    let la = items[a].alpha_ids.len();
                    let lb = items[b].alpha_ids.len();
                    let ratio = la.min(lb) as f64 / la.max(lb) as f64;
                    if ratio < 0.55 {
                        continue;
                    }
                    let entry = cands.entry((a, b)).or_insert((0, 0.0));
                    entry.0 += 1;
                    entry.1 += w;
                }
            }
        }

        // Verify surviving candidates in parallel chunks while preserving deterministic order.
        let mut cand_list: Vec<(usize, usize)> = cands
            .into_iter()
            .filter_map(|((a, b), (cnt, shared_w))| {
                if cnt < 4 {
                    return None;
                }
                let denom = total_idf[&a] + total_idf[&b] - shared_w;
                if denom <= 0.0 {
                    return None;
                }
                let wj = shared_w / denom;
                if wj < 0.30 {
                    return None;
                }
                Some((a, b))
            })
            .collect();
        cand_list.sort_unstable();

        let chunks: Vec<&[(usize, usize)]> = cand_list.chunks(64).collect();
        let jobs = std::thread::available_parallelism().map_or(4, core::num::NonZeroUsize::get).min(16);
        let threshold = args.threshold;
        let ident_threshold = args.ident_threshold;
        let mut verified: Vec<(usize, usize, f64, f64)> = Vec::new();
        fan_out(
            jobs,
            &chunks,
            |chunk| {
                let mut local = Vec::new();
                for &(a, b) in *chunk {
                    if items_overlap(&items[a], &items[b]) {
                        continue;
                    }
                    let ident_sim = if items[a].domain_ids.len() >= 4 && items[b].domain_ids.len() >= 4 {
                        sorted_jaccard(&items[a].domain_ids, &items[b].domain_ids)
                    } else {
                        1.0
                    };
                    if ident_sim < ident_threshold {
                        continue;
                    }
                    let lcs = lcs_similarity(&items[a].alpha_ids, &items[b].alpha_ids);
                    if lcs >= threshold {
                        local.push((a, b, lcs, ident_sim));
                    }
                }
                local
            },
            |mut part| verified.append(&mut part),
        );

        for (a, b, lcs, ident_sim) in verified {
            if matched.insert((a, b)) {
                out.push(MatchPair {
                    pair_id: pair_id_for(&items[a].canonical_id, &items[b].canonical_id, None),
                    tier: DupTier::Near,
                    a,
                    b,
                    score: lcs,
                    ident_sim,
                    block: None,
                });
            }
        }
    }
}

/// Detect duplicated sub-function blocks via parallel Winnowing over `block_ids` + bijective α-extension.
fn detect_blocks(
    args: &Args,
    items: &[Item],
    local_sentinel: u32,
    item_comp: &mut UnionFind,
    out: &mut Vec<MatchPair>,
) {
    let k = args.block_tokens;
    if k < 12 {
        return;
    }
    let win = 8usize;
    let fn_indices: Vec<usize> = items
        .iter()
        .enumerate()
        .filter_map(|(idx, item)| (item.kind == ItemKind::Fn && item.block_ids.len() >= k + win).then_some(idx))
        .collect();
    let jobs = std::thread::available_parallelism().map_or(4, core::num::NonZeroUsize::get).min(16);
    let idx_chunks: Vec<&[usize]> = fn_indices.chunks(64).collect();
    let mut index: FxMap<u64, Vec<(usize, usize)>> = FxMap::default();
    fan_out(
        jobs,
        &idx_chunks,
        |chunk| {
            let mut local: Vec<(u64, usize, usize)> = Vec::new();
            for &idx in *chunk {
                let bids = &items[idx].block_ids;
                let n_hashes = bids.len() - k + 1;
                let mut hashes = Vec::with_capacity(n_hashes);
                for pos in 0..n_hashes {
                    hashes.push(hash_u32_slice(&bids[pos..pos + k]));
                }
                let mut last_picked = usize::MAX;
                for w_start in 0..=hashes.len() - win {
                    let mut best_pos = w_start;
                    let mut best_h = hashes[w_start];
                    for p in w_start + 1..w_start + win {
                        if hashes[p] <= best_h {
                            best_h = hashes[p];
                            best_pos = p;
                        }
                    }
                    if best_pos != last_picked {
                        local.push((best_h, idx, best_pos));
                        last_picked = best_pos;
                    }
                }
            }
            local
        },
        |part| {
            for (h, idx, pos) in part {
                index.entry(h).or_default().push((idx, pos));
            }
        },
    );

    // Extend matching windows maximally with bijective local-variable check and deduplicate per (a, b).
    let mut seen_runs: HashMap<(usize, usize), Vec<(usize, usize, usize, usize)>> = HashMap::new();
    let mut hits: Vec<((usize, usize), usize, usize)> = Vec::new();
    for list in index.values() {
        if list.len() < 2 || list.len() > 16 {
            continue;
        }
        for x in 0..list.len() {
            for y in x + 1..list.len() {
                let (mut a, mut pa) = list[x];
                let (mut b, mut pb) = list[y];
                if a > b || (a == b && pa > pb) {
                    core::mem::swap(&mut a, &mut b);
                    core::mem::swap(&mut pa, &mut pb);
                }
                if a == b || item_comp.find(a) == item_comp.find(b) || items_overlap(&items[a], &items[b]) {
                    continue;
                }
                hits.push(((a, b), pa, pb));
            }
        }
    }
    hits.sort_unstable();

    for ((a, b), pa, pb) in hits {
        let ba = &items[a].block_ids;
        let bb = &items[b].block_ids;
        let ra_raw = &items[a].raw_ids;
        let rb_raw = &items[b].raw_ids;
        if ba[pa..pa + k] != bb[pb..pb + k] {
            continue;
        }
        // Check if already covered by an extended run for (a, b).
        if let Some(runs) = seen_runs.get(&(a, b)) {
            if runs.iter().any(|&(la, ra, lb, rb)| pa >= la && pa + k <= ra && pb >= lb && pb + k <= rb) {
                continue;
            }
        }
        // Verify local-variable bijection across the seed window [pa..pa+k] vs [pb..pb+k].
        let mut a_to_b: HashMap<u32, u32> = HashMap::new();
        let mut b_to_a: HashMap<u32, u32> = HashMap::new();
        let try_step = |ia: usize, ib: usize, ab: &mut HashMap<u32, u32>, ba_map: &mut HashMap<u32, u32>| -> bool {
            if ba[ia] != bb[ib] {
                return false;
            }
            if ba[ia] != local_sentinel {
                return true;
            }
            let va = ra_raw[ia];
            let vb = rb_raw[ib];
            match (ab.get(&va), ba_map.get(&vb)) {
                (Some(&m), Some(&r)) => m == vb && r == va,
                (None, None) => {
                    ab.insert(va, vb);
                    ba_map.insert(vb, va);
                    true
                }
                _ => false,
            }
        };
        let mut seed_ok = true;
        for off in 0..k {
            if !try_step(pa + off, pb + off, &mut a_to_b, &mut b_to_a) {
                seed_ok = false;
                break;
            }
        }
        if !seed_ok {
            continue;
        }

        let mut la = pa;
        let mut lb = pb;
        while la > 0 && lb > 0 && try_step(la - 1, lb - 1, &mut a_to_b, &mut b_to_a) {
            la -= 1;
            lb -= 1;
        }
        let mut ra = pa + k;
        let mut rb = pb + k;
        while ra < ba.len() && rb < bb.len() && try_step(ra, rb, &mut a_to_b, &mut b_to_a) {
            ra += 1;
            rb += 1;
        }
        let span_toks = ra - la;
        if span_toks < k {
            continue;
        }
        // Reject repetitive boilerplate spans (e.g., macro/enum tables).
        if token_diversity(&items[a].alpha_ids[la..ra]) < 0.40 {
            continue;
        }
        let a_start_line = items[a].alpha_lines[la];
        let a_end_line = items[a].alpha_lines[ra - 1];
        let b_start_line = items[b].alpha_lines[lb];
        let b_end_line = items[b].alpha_lines[rb - 1];
        let a_lines = a_end_line.saturating_sub(a_start_line) + 1;
        let b_lines = b_end_line.saturating_sub(b_start_line) + 1;
        if a_lines < args.block_min_lines || b_lines < args.block_min_lines {
            continue;
        }
        // Skip if block covers > 85% of BOTH functions (that's an item-level near-dup, not a sub-block).
        if span_toks * 100 >= ba.len() * 85 && span_toks * 100 >= bb.len() * 85 {
            continue;
        }
        seen_runs.entry((a, b)).or_default().push((la, ra, lb, rb));

        let mut bh = Sha256::new();
        bh.update(b"blaze-dups/block/1\0");
        for &id in &ba[la..ra] {
            bh.update(&id.to_le_bytes());
        }
        let block_hash = hex_short(&bh.finish(), 6);
        let pid = pair_id_for(&items[a].canonical_id, &items[b].canonical_id, Some(&block_hash));
        out.push(MatchPair {
            pair_id: pid,
            tier: DupTier::Block,
            a,
            b,
            score: 1.0,
            ident_sim: 1.0,
            block: Some(BlockSpan {
                a_start_line,
                a_end_line,
                b_start_line,
                b_end_line,
                tokens: span_toks,
            }),
        });
    }
}

/// Optional semantic duplicate detection via an OpenAI-compatible `/v1/embeddings` HTTP endpoint.
fn detect_semantic(
    args: &Args,
    root: &Path,
    url: &str,
    items: &[Item],
    vocab: &[String],
    sources: &HashMap<String, String>,
    matched: &mut HashSet<(usize, usize)>,
    out: &mut Vec<MatchPair>,
) {
    let model = args.embed_model.as_deref().unwrap_or("default");
    let cache_path = root.join(&args.embed_cache);
    let mut cache: HashMap<[u8; 16], Vec<f32>> = load_embed_cache(&cache_path);

    let mut keys: Vec<[u8; 16]> = Vec::with_capacity(items.len());
    let mut missing: Vec<([u8; 16], String)> = Vec::new();
    let mut seen_missing: HashSet<[u8; 16]> = HashSet::new();

    for item in items {
        let text = if args.embed_mode == "alpha" {
            let mut s = String::with_capacity(item.alpha_ids.len() * 5);
            for (idx, &tid) in item.alpha_ids.iter().enumerate() {
                if idx > 0 {
                    s.push(' ');
                }
                s.push_str(&vocab[tid as usize]);
                if s.len() >= 2400 {
                    break;
                }
            }
            s
        } else {
            let src = sources.get(&item.path).map(String::as_str).unwrap_or("");
            let snippet = &src[item.start_byte.min(src.len())..item.end_byte.min(src.len())];
            if snippet.len() > 2400 {
                let mut end = 2400;
                while !snippet.is_char_boundary(end) && end > 0 {
                    end -= 1;
                }
                snippet[..end].to_owned()
            } else {
                snippet.to_owned()
            }
        };
        let mut h = Sha256::new();
        h.update(b"blaze-dups/embed/1\0");
        h.update(model.as_bytes());
        h.update(b"\0");
        h.update(args.embed_mode.as_bytes());
        h.update(b"\0");
        h.update(text.as_bytes());
        let digest = h.finish();
        let mut key = [0u8; 16];
        key.copy_from_slice(&digest[..16]);
        if !cache.contains_key(&key) && seen_missing.insert(key) {
            missing.push((key, text));
        }
        keys.push(key);
    }

    if !missing.is_empty() {
        // Sort by length so GPU batches have minimal padding waste.
        missing.sort_by_key(|(_, t)| t.len());
        eprintln!(
            "[dups] embedding {} new of {} items via {url} (model={model}, mode={})",
            missing.len(),
            items.len(),
            args.embed_mode
        );
        let mut done = 0usize;
        for chunk in missing.chunks(64) {
            let input = json::list(chunk.iter().map(|(_, t)| json::text(t)));
            let payload = json::to_string(&json!({"model": model, "input": input}));
            let tmp = TempDir::new("dups-embed")
                .unwrap_or_else(|e| fail(SCRIPT, &format!("failed to create temp dir: {e}")));
            let req_path = tmp.path().join("req.json");
            if let Err(e) = fs::write(&req_path, payload.as_bytes()) {
                fail(SCRIPT, &format!("failed to write embed request: {e}"));
            }
            let req_arg = format!("@{}", req_path.display());
            let ran = match run_within(
                &["curl", "-sSf", "-X", "POST", "-H", "Content-Type: application/json", "--data-binary", &req_arg, url],
                root,
                Duration::from_secs(180),
            ) {
                Ok(Some(ran)) => ran,
                Ok(None) => fail(SCRIPT, &format!("embedding request to {url} timed out after 180s")),
                Err(e) => fail(SCRIPT, &format!("embedding request to {url} failed to start: {e}")),
            };
            if ran.status != 0 {
                fail(SCRIPT, &format!("embedding request to {url} exited {}: {}", ran.status, ran.err().trim()));
            }
            let parsed = json::parse(&ran.out()).unwrap_or_else(|e| fail(SCRIPT, &format!("invalid JSON from {url}: {e}")));
            let Some(data) = parsed.get("data").and_then(Value::as_list) else {
                fail(SCRIPT, &format!("embedding response from {url} missing `data` array"));
            };
            if data.len() != chunk.len() {
                fail(SCRIPT, &format!("embedding response returned {} vectors for {} inputs", data.len(), chunk.len()));
            }
            for ((key, _), row) in chunk.iter().zip(data.iter()) {
                let Some(arr) = row.get("embedding").and_then(Value::as_list) else {
                    fail(SCRIPT, "embedding row missing `embedding` array");
                };
                // Every entry a number: one that is not ends the run (it was dropped quietly).
                let mut vec: Vec<f32> = arr
                    .iter()
                    .enumerate()
                    .map(|(at, it)| {
                        it.as_f64().map(|v| v as f32).unwrap_or_else(|| {
                            fail(SCRIPT, &format!("embedding response from {url}: entry {at} is {}, not a number", json::to_string(it)))
                        })
                    })
                    .collect();
                let norm: f32 = vec.iter().map(|x| x * x).sum::<f32>().sqrt();
                if norm > 0.0 {
                    for x in &mut vec {
                        *x /= norm;
                    }
                }
                cache.insert(*key, vec);
            }
            done += chunk.len();
            if done % 512 == 0 || done == missing.len() {
                eprintln!("[dups] embedded {done}/{}", missing.len());
                save_embed_cache(&cache_path, &cache);
            }
        }
    }

    // Parallel cosine similarity over normalized embeddings (same item kind, excluding already-matched).
    let vecs: Vec<&[f32]> = keys.iter().map(|k| cache[k].as_slice()).collect();
    let thresh = args.embed_threshold as f32;
    let cross_only = args.cross_crate_only;
    let indices: Vec<usize> = (0..items.len()).collect();
    let jobs = std::thread::available_parallelism().map_or(4, core::num::NonZeroUsize::get).min(16);
    let mut found: Vec<(usize, usize, f32)> = Vec::new();
    fan_out(
        jobs,
        &indices,
        |&i| {
            let mut local = Vec::new();
            let vi = vecs[i];
            if vi.is_empty() {
                return local;
            }
            let ki = items[i].kind;
            let li = items[i].alpha_ids.len();
            for j in i + 1..items.len() {
                if items[j].kind != ki {
                    continue;
                }
                if cross_only && items[i].krate == items[j].krate {
                    continue;
                }
                let lj = items[j].alpha_ids.len();
                if li.min(lj) * 100 < li.max(lj) * 40 {
                    continue;
                }
                if matched.contains(&(i, j)) || items_overlap(&items[i], &items[j]) {
                    continue;
                }
                let dot = dot_f32(vi, vecs[j]);
                if dot >= thresh {
                    local.push((i, j, dot));
                }
            }
            local
        },
        |mut part| found.append(&mut part),
    );
    for (i, j, dot) in found {
        if matched.insert((i, j)) {
            let ident_sim = sorted_jaccard(&items[i].domain_ids, &items[j].domain_ids);
            out.push(MatchPair {
                pair_id: pair_id_for(&items[i].canonical_id, &items[j].canonical_id, None),
                tier: DupTier::Semantic,
                a: i,
                b: j,
                score: f64::from(dot),
                ident_sim,
                block: None,
            });
        }
    }
}

#[inline]
fn dot_f32(a: &[f32], b: &[f32]) -> f32 {
    let n = a.len().min(b.len());
    let mut s0 = 0.0f32;
    let mut s1 = 0.0f32;
    let mut s2 = 0.0f32;
    let mut s3 = 0.0f32;
    let chunks = n / 4;
    for k in 0..chunks {
        let base = k * 4;
        s0 += a[base] * b[base];
        s1 += a[base + 1] * b[base + 1];
        s2 += a[base + 2] * b[base + 2];
        s3 += a[base + 3] * b[base + 3];
    }
    let mut sum = (s0 + s1) + (s2 + s3);
    for k in chunks * 4..n {
        sum += a[k] * b[k];
    }
    sum
}

const EMBED_CACHE_MAGIC: &[u8; 8] = b"BLZEMB01";

fn load_embed_cache(path: &Path) -> HashMap<[u8; 16], Vec<f32>> {
    let Ok(bytes) = fs::read(path) else { return HashMap::new() };
    if bytes.len() < 16 || &bytes[..8] != EMBED_CACHE_MAGIC {
        return HashMap::new();
    }
    let dim = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
    let count = u32::from_le_bytes(bytes[12..16].try_into().unwrap()) as usize;
    let stride = 16 + dim * 4;
    if dim == 0 || bytes.len() != 16 + count * stride {
        return HashMap::new();
    }
    let mut out = HashMap::with_capacity(count);
    for idx in 0..count {
        let base = 16 + idx * stride;
        let mut key = [0u8; 16];
        key.copy_from_slice(&bytes[base..base + 16]);
        let mut vec = Vec::with_capacity(dim);
        for d in 0..dim {
            let off = base + 16 + d * 4;
            vec.push(f32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()));
        }
        out.insert(key, vec);
    }
    out
}

fn save_embed_cache(path: &Path, cache: &HashMap<[u8; 16], Vec<f32>>) {
    let Some(dim) = cache.values().next().map(Vec::len) else { return };
    if dim == 0 {
        return;
    }
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let mut keys: Vec<[u8; 16]> = cache.keys().copied().collect();
    keys.sort_unstable();
    let mut bytes = Vec::with_capacity(16 + keys.len() * (16 + dim * 4));
    bytes.extend_from_slice(EMBED_CACHE_MAGIC);
    bytes.extend_from_slice(&(dim as u32).to_le_bytes());
    bytes.extend_from_slice(&(keys.len() as u32).to_le_bytes());
    for k in keys {
        let v = &cache[&k];
        if v.len() != dim {
            continue;
        }
        bytes.extend_from_slice(&k);
        for &f in v {
            bytes.extend_from_slice(&f.to_le_bytes());
        }
    }
    let _ = fs::write(path, bytes);
}

/// Union-Find for clustering item-level matches.
struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> UnionFind {
        UnionFind { parent: (0..n).collect() }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[ra.max(rb)] = ra.min(rb);
        }
    }
}

/// Helper: create a lightweight `Item` record for `string`/`const`/`type` group members so
/// `scan`, `next`, `show`, `findings`, `html_out`, and `per_crate_counts` handle all tiers uniformly.
fn make_aux_item(
    krate: String,
    path: String,
    kind: ItemKind,
    name: String,
    canonical_id: String,
    start_line: usize,
    end_line: usize,
    start_byte: usize,
    end_byte: usize,
) -> Item {
    Item {
        krate,
        path,
        kind,
        name,
        canonical_id,
        start_line,
        end_line,
        start_byte,
        end_byte,
        raw_ids: Vec::new(),
        alpha_ids: Vec::new(),
        block_ids: Vec::new(),
        alpha_lines: Vec::new(),
        domain_ids: Vec::new(),
        raw_hash: [0; 32],
        alpha_hash: [0; 32],
        shingles: Vec::new(),
        diversity: 1.0,
    }
}

/// True when a string contains a structural token (path/URL/module/env/flag/identifier/magic tag)
/// rather than plain lowercase English prose.
fn has_structural_signal(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    if s.contains("://") || s.contains("::") {
        return true;
    }
    let mut upper_count = 0usize;
    let mut has_lower = false;
    let mut has_digit = false;
    for (idx, &b) in bytes.iter().enumerate() {
        if matches!(b, b'/' | b'\\' | b'_' | b'@' | b'=' | b'?') {
            return true;
        }
        if b == b'.' {
            let prev_alnum = idx > 0 && bytes[idx - 1].is_ascii_alphanumeric();
            let next_alnum = idx + 1 < bytes.len() && bytes[idx + 1].is_ascii_alphanumeric();
            if prev_alnum || next_alnum {
                return true;
            }
        }
        if b == b'-' && idx > 0 && idx + 1 < bytes.len() && bytes[idx - 1].is_ascii_alphanumeric() && bytes[idx + 1].is_ascii_alphanumeric() {
            return true;
        }
        if b.is_ascii_uppercase() {
            upper_count += 1;
            if idx > 0 && bytes[idx - 1].is_ascii_lowercase() {
                // CamelCase / PascalCase structural identifier
                return true;
            }
        } else if b.is_ascii_lowercase() {
            has_lower = true;
        } else if b.is_ascii_digit() {
            has_digit = true;
        }
    }
    // Leading structural sigil (e.g. `.blaze`, `$HOME`, `#tag`)
    if matches!(bytes[0], b'.' | b'$' | b'%' | b'#') && bytes.len() > 1 && bytes[1].is_ascii_alphanumeric() {
        return true;
    }
    // Uppercase magic tag / acronym / constant-like token without spaces (e.g. "BZR1", "BLAZE")
    if upper_count >= 2 && (!has_lower || has_digit) && !s.contains(' ') {
        return true;
    }
    false
}

/// True when a string/substring is pure whitespace, punctuation, repeated chars, or generic lowercase prose.
fn is_noisy_string(s: &str, any_const: bool) -> bool {
    let bytes = s.as_bytes();
    let alnum = bytes.iter().filter(|b| b.is_ascii_alphanumeric()).count();
    if alnum < 3 || is_pure_format_or_trivial(s) {
        return true;
    }
    if bytes.iter().all(|&b| b == bytes[0]) {
        return true;
    }
    if any_const {
        return false;
    }
    !has_structural_signal(s)
}

#[inline]
fn is_struct_delim(b: u8) -> bool {
    matches!(
        b,
        b'/' | b':' | b'.' | b'-' | b'_' | b'=' | b'?' | b'&' | b'#' | b'@' | b'\\' | b' ' | b'\t' | b',' | b';'
            | b'(' | b')' | b'[' | b']' | b'{' | b'}' | b'<' | b'>' | b'|'
    )
}

/// Snap a raw substring slice `[raw_start..raw_end)` of `lit` to UTF-8 and natural structural
/// boundaries so we emit crisp roots like `".blaze/v2/"` or `"BLAZE_STORE_"` instead of jagged fragments.
fn snap_structural_substring(lit: &str, raw_start: usize, raw_end: usize, min_len: usize) -> Option<&str> {
    let bytes = lit.as_bytes();
    let mut start = raw_start.min(bytes.len());
    let mut end = raw_end.min(bytes.len());
    while start < end && !lit.is_char_boundary(start) {
        start += 1;
    }
    while end > start && !lit.is_char_boundary(end) {
        end -= 1;
    }
    if end.saturating_sub(start) < min_len {
        return None;
    }

    // Snap start forward to a structural boundary if it begins mid-word.
    let start_aligned = start == 0
        || is_struct_delim(bytes[start - 1])
        || is_struct_delim(bytes[start])
        || (bytes[start - 1].is_ascii_lowercase() && bytes[start].is_ascii_uppercase());
    if !start_aligned {
        let mut s = start;
        while s < end && !is_struct_delim(bytes[s]) {
            s += 1;
        }
        if s >= end {
            return None;
        }
        start = if matches!(bytes[s], b'/' | b'.') { s } else { s + 1 };
    }

    // Snap end backward to a structural boundary if it ends mid-word.
    let end_aligned = end == bytes.len()
        || is_struct_delim(bytes[end])
        || is_struct_delim(bytes[end - 1])
        || (bytes[end - 1].is_ascii_lowercase() && bytes[end].is_ascii_uppercase());
    if !end_aligned {
        let mut e = end;
        while e > start && !is_struct_delim(bytes[e - 1]) {
            e -= 1;
        }
        end = e;
    }

    while start < end && !lit.is_char_boundary(start) {
        start += 1;
    }
    while end > start && !lit.is_char_boundary(end) {
        end -= 1;
    }
    if end.saturating_sub(start) < min_len {
        return None;
    }

    let trimmed = lit[start..end].trim_matches(|c: char| matches!(c, ' ' | '\t' | ',' | ';' | '"' | '\''));
    if trimmed.len() < min_len {
        return None;
    }
    Some(trimmed)
}

/// Deterministic O(N log L) prefix-doubling suffix array + O(N) Kasai LCP array over `corpus`.
fn build_suffix_array_and_lcp(corpus: &[u32]) -> (Vec<usize>, Vec<usize>) {
    let n = corpus.len();
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    if n == 1 {
        return (vec![0], vec![0]);
    }
    let max_val = corpus.iter().copied().max().unwrap_or(0) as usize;
    let mut cnt = vec![0usize; max_val + 1];
    for &v in corpus {
        cnt[v as usize] += 1;
    }
    let mut sum = 0usize;
    for c in &mut cnt {
        let v = *c;
        *c = sum;
        sum += v;
    }
    let mut sa = vec![0usize; n];
    for (p, &v) in corpus.iter().enumerate() {
        let idx = cnt[v as usize];
        sa[idx] = p;
        cnt[v as usize] = idx + 1;
    }
    let mut rank = vec![0u32; n];
    let mut classes = 1usize;
    rank[sa[0]] = 0;
    for i in 1..n {
        if corpus[sa[i]] != corpus[sa[i - 1]] {
            classes += 1;
        }
        rank[sa[i]] = (classes - 1) as u32;
    }

    let mut order = vec![0usize; n];
    let mut tmp = vec![0u32; n];
    let mut k = 1usize;
    while k < n && classes < n {
        let m = classes + 1;
        cnt.clear();
        cnt.resize(m, 0usize);
        for p in 0..n {
            let k2 = if p + k < n { rank[p + k] as usize + 1 } else { 0 };
            cnt[k2] += 1;
        }
        let mut sum = 0usize;
        for c in &mut cnt {
            let v = *c;
            *c = sum;
            sum += v;
        }
        for p in 0..n {
            let k2 = if p + k < n { rank[p + k] as usize + 1 } else { 0 };
            let idx = cnt[k2];
            order[idx] = p;
            cnt[k2] = idx + 1;
        }

        cnt.clear();
        cnt.resize(classes, 0usize);
        for &p in &order {
            cnt[rank[p] as usize] += 1;
        }
        let mut sum = 0usize;
        for c in &mut cnt {
            let v = *c;
            *c = sum;
            sum += v;
        }
        for &p in &order {
            let k1 = rank[p] as usize;
            let idx = cnt[k1];
            sa[idx] = p;
            cnt[k1] = idx + 1;
        }

        tmp[sa[0]] = 0;
        let mut new_classes = 1usize;
        for i in 1..n {
            let prev = sa[i - 1];
            let cur = sa[i];
            let p2 = if prev + k < n { rank[prev + k] + 1 } else { 0 };
            let c2 = if cur + k < n { rank[cur + k] + 1 } else { 0 };
            if rank[prev] != rank[cur] || p2 != c2 {
                new_classes += 1;
            }
            tmp[cur] = (new_classes - 1) as u32;
        }
        core::mem::swap(&mut rank, &mut tmp);
        classes = new_classes;
        k <<= 1;
    }

    let mut inv_sa = vec![0usize; n];
    for (i, &p) in sa.iter().enumerate() {
        inv_sa[p] = i;
    }
    let mut lcp = vec![0usize; n];
    let mut h = 0usize;
    for i in 0..n {
        let r = inv_sa[i];
        if r > 0 {
            let j = sa[r - 1];
            while i + h < n && j + h < n && corpus[i + h] == corpus[j + h] {
                h += 1;
            }
            lcp[r] = h;
            h = h.saturating_sub(1);
        }
    }
    (sa, lcp)
}

fn cmp_corpus_suffix(corpus: &[u32], start: usize, needle: &[u8]) -> core::cmp::Ordering {
    for (i, &b) in needle.iter().enumerate() {
        if start + i >= corpus.len() {
            return core::cmp::Ordering::Less;
        }
        let c = corpus[start + i];
        let target = u32::from(b) + 1;
        if c != target {
            return c.cmp(&target);
        }
    }
    core::cmp::Ordering::Equal
}

fn sorted_intersection_len(a: &[usize], b: &[usize]) -> usize {
    let (mut i, mut j, mut inter) = (0usize, 0usize, 0usize);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            core::cmp::Ordering::Less => i += 1,
            core::cmp::Ordering::Greater => j += 1,
            core::cmp::Ordering::Equal => {
                inter += 1;
                i += 1;
                j += 1;
            }
        }
    }
    inter
}

fn string_group_id(kind: StringDupKind, text: &str) -> String {
    let mut h = Sha256::new();
    h.update(b"blaze-dups/string/1\0");
    h.update(kind.as_str().as_bytes());
    h.update(b"\0");
    h.update(text.as_bytes());
    format!("str:{}", hex_short(&h.finish(), 6))
}

/// Detect exact repeated string literals AND maximal shared structural substrings (suffix array + Kasai LCP).
fn detect_strings(args: &Args, strings: &[StringOcc], items: &mut Vec<Item>, out_groups: &mut Vec<DupGroup>) {
    if strings.is_empty() {
        return;
    }
    // Group all occurrences by exact decoded string text (BTreeMap for deterministic ordering).
    let mut by_text: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (idx, occ) in strings.iter().enumerate() {
        by_text.entry(occ.text.as_str()).or_default().push(idx);
    }

    // Phase 1: Exact literal duplicates.
    let mut exact_covered: Vec<(&str, Vec<usize>)> = Vec::new();
    for (&text, occs) in &by_text {
        if text.len() < args.min_string_len || occs.len() < 2 {
            continue;
        }
        let any_const = occs.iter().any(|&i| strings[i].is_const_or_static);
        if is_noisy_string(text, any_const) {
            continue;
        }
        let files: BTreeSet<&str> = occs.iter().map(|&i| strings[i].path.as_str()).collect();
        let crates: BTreeSet<&str> = occs.iter().map(|&i| strings[i].krate.as_str()).collect();
        if files.len() < args.min_string_files && crates.len() < 2 {
            continue;
        }
        let mut sorted_occs = occs.clone();
        sorted_occs.sort_by(|&a, &b| {
            (&strings[a].krate, &strings[a].path, strings[a].line, strings[a].col)
                .cmp(&(&strings[b].krate, &strings[b].path, strings[b].line, strings[b].col))
        });

        let cross_bonus = if crates.len() >= 2 { crates.len() * 20 } else { 0 };
        let impact = files.len().saturating_sub(1) * text.len().min(64) + cross_bonus;
        let gid = string_group_id(StringDupKind::ExactLiteral, text);

        let mut members = Vec::with_capacity(sorted_occs.len());
        let mut occ_meta = Vec::with_capacity(sorted_occs.len());
        for &oi in &sorted_occs {
            let occ = &strings[oi];
            let m_idx = items.len();
            items.push(make_aux_item(
                occ.krate.clone(),
                occ.path.clone(),
                ItemKind::StringLit,
                occ.enclosing_item.clone(),
                format!("{}::string::{}:{}", occ.path, occ.line, occ.col),
                occ.line,
                occ.line,
                occ.start_byte,
                occ.end_byte,
            ));
            members.push(m_idx);
            occ_meta.push((occ.col, occ.enclosing_item.clone(), occ.is_const_or_static, occ.text.clone()));
        }

        let mut occ_ids_sorted = sorted_occs;
        occ_ids_sorted.sort_unstable();
        exact_covered.push((text, occ_ids_sorted));

        let removable_lines = members.len().saturating_sub(1);
        out_groups.push(DupGroup {
            group_id: gid,
            tier: DupTier::String,
            members,
            pairs: Vec::new(),
            crates: crates.into_iter().map(str::to_owned).collect(),
            score: 1.0,
            removable_lines,
            block: None,
            meta: Some(GroupMeta::String(StringGroupInfo {
                kind: StringDupKind::ExactLiteral,
                text: text.to_owned(),
                distinct_files: files.len(),
                distinct_literals: 1,
                impact,
                occ_meta,
            })),
        });
    }

    // Phase 2: Maximal shared structural substrings across distinct single-line string literals.
    struct UniqueLit<'a> {
        text: &'a str,
        occs: Vec<usize>,
        any_const: bool,
    }
    let min_sub = args.min_substring_len.max(4);
    let mut unique_lits: Vec<UniqueLit<'_>> = Vec::new();
    let mut total_bytes = 0usize;
    const MAX_CORPUS_BYTES: usize = 2_000_000;
    for (&text, occs) in &by_text {
        if text.len() < min_sub || text.len() > 256 || text.contains('\n') || text.contains('\r') {
            continue;
        }
        let any_const = occs.iter().any(|&i| strings[i].is_const_or_static);
        if !any_const && !has_structural_signal(text) {
            continue;
        }
        if total_bytes + text.len() + 1 > MAX_CORPUS_BYTES {
            break;
        }
        total_bytes += text.len() + 1;
        unique_lits.push(UniqueLit { text, occs: occs.clone(), any_const });
    }
    if unique_lits.len() < 2 {
        return;
    }

    // Build concatenated corpus with unique per-literal separators (257 + uid) so LCP never crosses literals.
    let mut corpus: Vec<u32> = Vec::with_capacity(total_bytes);
    let mut owner: Vec<u32> = Vec::with_capacity(total_bytes);
    let mut local_off: Vec<u16> = Vec::with_capacity(total_bytes);
    for (uid, ul) in unique_lits.iter().enumerate() {
        for (off, &b) in ul.text.as_bytes().iter().enumerate() {
            corpus.push(u32::from(b) + 1);
            owner.push(uid as u32);
            local_off.push(off as u16);
        }
        corpus.push(257 + uid as u32);
        owner.push(uid as u32);
        local_off.push(ul.text.len() as u16);
    }

    let (sa, lcp) = build_suffix_array_and_lcp(&corpus);
    let n = sa.len();

    // Monotonic stack over LCP array to enumerate all right-maximal repeat intervals of length >= min_sub.
    let mut raw_cands: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for i in 1..=n {
        let cur_lcp = if i < n { lcp[i] } else { 0 };
        let mut start_idx = i - 1;
        while stack.last().is_some_and(|&(_, h)| h > cur_lcp) {
            let (s_idx, h) = stack.pop().unwrap();
            start_idx = s_idx;
            if h >= min_sub && i - s_idx >= 2 {
                // Check left-maximality: skip if every suffix in [s_idx..i) has local_off > 0 and same preceding byte.
                let first_pos = sa[s_idx];
                let first_off = local_off[first_pos] as usize;
                let first_uid = owner[first_pos] as usize;
                let mut left_non_maximal = first_off > 0;
                let first_prev = if first_off > 0 { unique_lits[first_uid].text.as_bytes()[first_off - 1] } else { 0 };
                let mut distinct_uids = false;
                for &pos in &sa[s_idx + 1..i] {
                    let uid = owner[pos] as usize;
                    if uid != first_uid {
                        distinct_uids = true;
                    }
                    if left_non_maximal {
                        let off = local_off[pos] as usize;
                        if off == 0 || unique_lits[uid].text.as_bytes()[off - 1] != first_prev {
                            left_non_maximal = false;
                        }
                    }
                }
                if distinct_uids && !left_non_maximal {
                    let lit = unique_lits[first_uid].text;
                    if let Some(snapped) = snap_structural_substring(lit, first_off, first_off + h, min_sub) {
                        if !is_noisy_string(snapped, false) {
                            raw_cands.insert(snapped.to_owned());
                        }
                    }
                }
            }
        }
        if cur_lcp >= min_sub && stack.last().is_none_or(|&(_, h)| h < cur_lcp) {
            stack.push((start_idx, cur_lcp));
        }
    }

    // Resolve each unique snapped candidate via O(log N + matches) binary search in the suffix array.
    struct SubCand {
        text: String,
        occs_sorted: Vec<usize>,
        distinct_files: usize,
        distinct_literals: usize,
        crates: Vec<String>,
        impact: usize,
    }
    let mut sub_cands: Vec<SubCand> = Vec::new();
    let mut seen_uids: Vec<u32> = Vec::new();
    for cand in raw_cands {
        let needle = cand.as_bytes();
        let lo = sa.partition_point(|&pos| cmp_corpus_suffix(&corpus, pos, needle) == core::cmp::Ordering::Less);
        let hi = sa.partition_point(|&pos| cmp_corpus_suffix(&corpus, pos, needle) != core::cmp::Ordering::Greater);
        if hi <= lo {
            continue;
        }
        seen_uids.clear();
        for &pos in &sa[lo..hi] {
            seen_uids.push(owner[pos]);
        }
        seen_uids.sort_unstable();
        seen_uids.dedup();
        // Shared substring must connect >= 2 distinct literal strings (identical literals are Phase 1).
        if seen_uids.len() < 2 {
            continue;
        }
        let mut occs_sorted: Vec<usize> = Vec::new();
        let mut files: BTreeSet<&str> = BTreeSet::new();
        let mut crates: BTreeSet<&str> = BTreeSet::new();
        let mut any_const = false;
        for &uid in &seen_uids {
            let ul = &unique_lits[uid as usize];
            any_const |= ul.any_const;
            for &oi in &ul.occs {
                occs_sorted.push(oi);
                files.insert(strings[oi].path.as_str());
                crates.insert(strings[oi].krate.as_str());
            }
        }
        if is_noisy_string(&cand, any_const) {
            continue;
        }
        occs_sorted.sort_unstable();
        occs_sorted.dedup();
        let meets_files = files.len() >= args.min_substring_files;
        let meets_cross = crates.len() >= 2 && occs_sorted.len() >= 4;
        if !meets_files && !meets_cross {
            continue;
        }
        let cross_bonus = if crates.len() >= 2 { crates.len() * 20 } else { 0 };
        let impact = files.len().saturating_sub(1) * cand.len().min(64) + cross_bonus;
        sub_cands.push(SubCand {
            text: cand,
            occs_sorted,
            distinct_files: files.len(),
            distinct_literals: seen_uids.len(),
            crates: crates.into_iter().map(str::to_owned).collect(),
            impact,
        });
    }

    // Subsumption pruning: longest / most-specific candidates first.
    // Drop `a` if a strictly longer `b` (or an already-emitted exact literal `e`) contains `a.text`
    // and covers >= 85% of `a`'s occurrences.
    sub_cands.sort_by(|a, b| {
        b.text
            .len()
            .cmp(&a.text.len())
            .then_with(|| b.impact.cmp(&a.impact))
            .then_with(|| a.text.cmp(&b.text))
    });
    let mut kept: Vec<SubCand> = Vec::new();
    for cand in sub_cands {
        let subsumed_by_exact = exact_covered.iter().any(|(etext, eoccs)| {
            etext.contains(cand.text.as_str())
                && sorted_intersection_len(&cand.occs_sorted, eoccs) * 100 >= cand.occs_sorted.len() * 85
        });
        if subsumed_by_exact {
            continue;
        }
        let subsumed_by_longer = kept.iter().any(|longer| {
            longer.text.len() > cand.text.len()
                && longer.text.contains(cand.text.as_str())
                && sorted_intersection_len(&cand.occs_sorted, &longer.occs_sorted) * 100 >= cand.occs_sorted.len() * 85
        });
        if !subsumed_by_longer {
            kept.push(cand);
        }
    }

    for sc in kept {
        let mut display_occs = sc.occs_sorted;
        display_occs.sort_by(|&a, &b| {
            (&strings[a].krate, &strings[a].path, strings[a].line, strings[a].col)
                .cmp(&(&strings[b].krate, &strings[b].path, strings[b].line, strings[b].col))
        });
        let gid = string_group_id(StringDupKind::SharedSubstring, &sc.text);
        let mut members = Vec::with_capacity(display_occs.len());
        let mut occ_meta = Vec::with_capacity(display_occs.len());
        for &oi in &display_occs {
            let occ = &strings[oi];
            let m_idx = items.len();
            items.push(make_aux_item(
                occ.krate.clone(),
                occ.path.clone(),
                ItemKind::StringLit,
                occ.enclosing_item.clone(),
                format!("{}::string::{}:{}", occ.path, occ.line, occ.col),
                occ.line,
                occ.line,
                occ.start_byte,
                occ.end_byte,
            ));
            members.push(m_idx);
            occ_meta.push((occ.col, occ.enclosing_item.clone(), occ.is_const_or_static, occ.text.clone()));
        }
        let removable_lines = members.len().saturating_sub(1);
        out_groups.push(DupGroup {
            group_id: gid,
            tier: DupTier::String,
            members,
            pairs: Vec::new(),
            crates: sc.crates,
            score: 0.95,
            removable_lines,
            block: None,
            meta: Some(GroupMeta::String(StringGroupInfo {
                kind: StringDupKind::SharedSubstring,
                text: sc.text,
                distinct_files: sc.distinct_files,
                distinct_literals: sc.distinct_literals,
                impact: sc.impact,
                occ_meta,
            })),
        });
    }
}

/// Parse a Rust integer literal token (stripping underscores and type suffixes).
fn parse_rust_int(tok: &str) -> Option<u128> {
    let mut s = tok;
    for suf in ["usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8"] {
        if let Some(stripped) = s.strip_suffix(suf) {
            s = stripped;
            break;
        }
    }
    let clean: String = s.chars().filter(|&c| c != '_').collect();
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).ok()
    } else if let Some(oct) = clean.strip_prefix("0o").or_else(|| clean.strip_prefix("0O")) {
        u128::from_str_radix(oct, 8).ok()
    } else if let Some(bin) = clean.strip_prefix("0b").or_else(|| clean.strip_prefix("0B")) {
        u128::from_str_radix(bin, 2).ok()
    } else {
        clean.parse::<u128>().ok()
    }
}

/// True when a `const`/`static` RHS is a trivial scalar or sentinel that should not be flagged as duplicate.
fn is_trivial_const_rhs(rhs: &[String]) -> bool {
    if rhs.is_empty() {
        return true;
    }
    if rhs.len() == 1 {
        let t = rhs[0].as_str();
        if matches!(t, "true" | "false" | "None" | "\"\"" | "b\"\"" | "c\"\"" | "0.0" | "1.0" | "2.0" | "0.0f32" | "0.0f64" | "1.0f32" | "1.0f64") {
            return true;
        }
        // Single char / byte char literal.
        if t.starts_with('\'') || t.starts_with("b'") {
            return true;
        }
        // Small integer (< 1024).
        if let Some(v) = parse_rust_int(t) {
            return v < 1024;
        }
        // Short string literal (< 4 chars inside quotes), but keep 4+ byte magic byte-strings like b"BZR1".
        if t.starts_with('"') && t.ends_with('"') && t.len() < 6 {
            return true;
        }
        if (t.starts_with("b\"") || t.starts_with("c\"")) && t.ends_with('"') && t.len() < 7 {
            return true;
        }
        // Bare single identifier alias (`const FOO: u32 = BAR;`).
        if t.bytes().next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_') && !t.contains('"') {
            return true;
        }
        return false;
    }
    // Two tokens: `-N` for small N, `()`, `[]`
    if rhs.len() == 2 {
        let (a, b) = (rhs[0].as_str(), rhs[1].as_str());
        if (a == "(" && b == ")") || (a == "[" && b == "]") {
            return true;
        }
        if a == "-" {
            if let Some(v) = parse_rust_int(b) {
                return v < 1024;
            }
            if matches!(b, "0.0" | "1.0" | "2.0" | "1.0f32" | "1.0f64") {
                return true;
            }
        }
    }
    // `&[]`, `Some(0)`, `Some(1)`, `Some(true)`, `Some(false)`, `Some("")`
    if rhs.len() == 3 && rhs[0] == "&" && rhs[1] == "[" && rhs[2] == "]" {
        return true;
    }
    if rhs.len() == 4 && rhs[0] == "Some" && rhs[1] == "(" && rhs[3] == ")" {
        return is_trivial_const_rhs(&rhs[2..3]);
    }
    // Standard primitive sentinels like `u32::MAX`, `usize::MAX`, `i64::MIN`, `Self::DEFAULT`
    if rhs.len() == 4
        && rhs[1] == ":"
        && rhs[2] == ":"
        && matches!(rhs[3].as_str(), "MAX" | "MIN" | "BITS" | "ZERO" | "ONE" | "DEFAULT" | "EMPTY")
    {
        return true;
    }
    false
}

/// Detect duplicated non-trivial `const`/`static` values across files/crates AND same-name constant drift across crates.
fn detect_consts(consts: &[RawConst], items: &mut Vec<Item>, out_groups: &mut Vec<DupGroup>) {
    if consts.len() < 2 {
        return;
    }

    // Class 1: Identical normalized non-trivial RHS across >= 2 distinct files.
    let mut by_val: BTreeMap<[u8; 32], Vec<usize>> = BTreeMap::new();
    for (idx, c) in consts.iter().enumerate() {
        by_val.entry(c.rhs_hash).or_default().push(idx);
    }
    for (rhs_hash, mut idxs) in by_val {
        if idxs.len() < 2 || is_trivial_const_rhs(&consts[idxs[0]].rhs_tokens) {
            continue;
        }
        let files: BTreeSet<&str> = idxs.iter().map(|&i| consts[i].path.as_str()).collect();
        if files.len() < 2 {
            continue;
        }
        idxs.sort_by(|&a, &b| {
            (&consts[a].krate, &consts[a].path, consts[a].start_line)
                .cmp(&(&consts[b].krate, &consts[b].path, consts[b].start_line))
        });
        let crates: Vec<String> = idxs
            .iter()
            .map(|&i| consts[i].krate.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let label = consts[idxs[0]].rhs_preview.clone();
        let gid = format!("const:{}", hex_short(&rhs_hash, 6));
        let mut members = Vec::with_capacity(idxs.len());
        let mut rhs_previews = Vec::with_capacity(idxs.len());
        let mut total_lines = 0usize;
        let mut max_lines = 0usize;
        for &ci in &idxs {
            let c = &consts[ci];
            let ln = c.end_line.saturating_sub(c.start_line) + 1;
            total_lines += ln;
            max_lines = max_lines.max(ln);
            let m_idx = items.len();
            items.push(make_aux_item(
                c.krate.clone(),
                c.path.clone(),
                if c.is_static { ItemKind::Static } else { ItemKind::Const },
                c.qualified_name.clone(),
                c.canonical_id.clone(),
                c.start_line,
                c.end_line,
                c.start_byte,
                c.end_byte,
            ));
            members.push(m_idx);
            rhs_previews.push(c.rhs_preview.clone());
        }
        let removable_lines = total_lines.saturating_sub(max_lines).max(members.len().saturating_sub(1));
        out_groups.push(DupGroup {
            group_id: gid,
            tier: DupTier::Const,
            members,
            pairs: Vec::new(),
            crates,
            score: 1.0,
            removable_lines,
            block: None,
            meta: Some(GroupMeta::Const(ConstGroupInfo {
                kind: ConstDupKind::DuplicateValue,
                label,
                rhs_previews,
            })),
        });
    }

    // Class 2: Same non-generic `const`/`static` name across >= 2 crates with diverged values (constant drift).
    let mut by_name: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (idx, c) in consts.iter().enumerate() {
        if c.leaf_name.len() >= 6 && !GENERIC_CONST_NAMES.contains(&c.leaf_name.as_str()) {
            by_name.entry(c.leaf_name.as_str()).or_default().push(idx);
        }
    }
    for (name, mut idxs) in by_name {
        let crates: BTreeSet<&str> = idxs.iter().map(|&i| consts[i].krate.as_str()).collect();
        if crates.len() < 2 {
            continue;
        }
        let distinct_vals: BTreeSet<[u8; 32]> = idxs.iter().map(|&i| consts[i].rhs_hash).collect();
        if distinct_vals.len() < 2 {
            continue;
        }
        idxs.sort_by(|&a, &b| {
            (&consts[a].krate, &consts[a].path, consts[a].start_line)
                .cmp(&(&consts[b].krate, &consts[b].path, consts[b].start_line))
        });
        let mut h = Sha256::new();
        h.update(b"blaze-dups/const-drift/1\0");
        h.update(name.as_bytes());
        let gid = format!("const:{}", hex_short(&h.finish(), 6));
        let mut members = Vec::with_capacity(idxs.len());
        let mut rhs_previews = Vec::with_capacity(idxs.len());
        for &ci in &idxs {
            let c = &consts[ci];
            let m_idx = items.len();
            items.push(make_aux_item(
                c.krate.clone(),
                c.path.clone(),
                if c.is_static { ItemKind::Static } else { ItemKind::Const },
                c.qualified_name.clone(),
                c.canonical_id.clone(),
                c.start_line,
                c.end_line,
                c.start_byte,
                c.end_byte,
            ));
            members.push(m_idx);
            rhs_previews.push(c.rhs_preview.clone());
        }
        let removable_lines = members.len().saturating_sub(1);
        out_groups.push(DupGroup {
            group_id: gid,
            tier: DupTier::Const,
            members,
            pairs: Vec::new(),
            crates: crates.into_iter().map(str::to_owned).collect(),
            score: 0.90,
            removable_lines,
            block: None,
            meta: Some(GroupMeta::Const(ConstGroupInfo {
                kind: ConstDupKind::NameDrift,
                label: name.to_owned(),
                rhs_previews,
            })),
        });
    }
}

/// Detect duplicated `struct`/`enum` type definitions (exact or >= `type_threshold` field/variant overlap).
fn detect_types(args: &Args, types: &[RawType], items: &mut Vec<Item>, out_groups: &mut Vec<DupGroup>) {
    if types.len() < 2 {
        return;
    }
    let min_fields = args.type_min_fields.max(1);
    let thresh = args.type_threshold;

    let mut by_kind: BTreeMap<ItemKind, Vec<usize>> = BTreeMap::new();
    for (idx, t) in types.iter().enumerate() {
        if t.entries.len() >= min_fields {
            by_kind.entry(t.kind).or_default().push(idx);
        }
    }

    for (kind, indices) in by_kind {
        if indices.len() < 2 {
            continue;
        }
        // Build inverted index over normalized field/variant entries for O(N) candidate generation.
        let mut postings: HashMap<&str, Vec<usize>> = HashMap::new();
        for &ti in &indices {
            for e in &types[ti].entries {
                postings.entry(e.as_str()).or_default().push(ti);
            }
        }
        let mut shared_counts: FxMap<(usize, usize), usize> = FxMap::default();
        for list in postings.values() {
            if list.len() < 2 || list.len() > 64 {
                continue;
            }
            for x in 0..list.len() {
                for y in x + 1..list.len() {
                    let (a, b) = if list[x] < list[y] { (list[x], list[y]) } else { (list[y], list[x]) };
                    *shared_counts.entry((a, b)).or_insert(0) += 1;
                }
            }
        }
        // Also ensure exact shape hashes with > 64 common fields are never missed.
        let mut by_shape: BTreeMap<[u8; 32], Vec<usize>> = BTreeMap::new();
        for &ti in &indices {
            by_shape.entry(types[ti].shape_hash).or_default().push(ti);
        }
        for list in by_shape.into_values() {
            if list.len() >= 2 {
                for x in 0..list.len() {
                    for y in x + 1..list.len() {
                        let (a, b) = if list[x] < list[y] { (list[x], list[y]) } else { (list[y], list[x]) };
                        shared_counts.entry((a, b)).or_insert_with(|| types[a].entries.len());
                    }
                }
            }
        }

        let mut edges: Vec<(usize, usize, f64, bool)> = Vec::new();
        for ((a, b), inter) in shared_counts {
            let ta = &types[a];
            let tb = &types[b];
            if ta.path == tb.path && ta.start_line <= tb.end_line && tb.start_line <= ta.end_line {
                continue;
            }
            let exact = ta.shape_hash == tb.shape_hash;
            if exact {
                edges.push((a, b, 1.0, true));
                continue;
            }
            if inter < min_fields {
                continue;
            }
            let union = ta.entries.len() + tb.entries.len() - inter;
            let jaccard = if union == 0 { 0.0 } else { inter as f64 / union as f64 };
            if jaccard >= thresh {
                edges.push((a, b, jaccard, false));
            }
        }
        if edges.is_empty() {
            continue;
        }
        edges.sort_by(|x, y| {
            y.3.cmp(&x.3)
                .then_with(|| y.2.total_cmp(&x.2))
                .then_with(|| (x.0, x.1).cmp(&(y.0, y.1)))
        });

        let edge_set: HashSet<(usize, usize)> = edges.iter().map(|&(a, b, _, _)| (a, b)).collect();
        let mut uf = UnionFind::new(types.len());
        let mut comp_members: HashMap<usize, Vec<usize>> = HashMap::new();
        for &(a, b, _, is_exact) in &edges {
            let ra = uf.find(a);
            let rb = uf.find(b);
            if ra == rb {
                continue;
            }
            let ma = comp_members.get(&ra).map_or(&[][..], Vec::as_slice);
            let mb = comp_members.get(&rb).map_or(&[][..], Vec::as_slice);
            let la = ma.len().max(1);
            let lb = mb.len().max(1);
            let allow = if is_exact || (la == 1 && lb == 1) {
                true
            } else {
                let members_a: &[usize] = if ma.is_empty() { core::slice::from_ref(&ra) } else { ma };
                let members_b: &[usize] = if mb.is_empty() { core::slice::from_ref(&rb) } else { mb };
                let mut cross = 0usize;
                for &u in members_a {
                    for &v in members_b {
                        let (lo, hi) = if u <= v { (u, v) } else { (v, u) };
                        if edge_set.contains(&(lo, hi)) {
                            cross += 1;
                        }
                    }
                }
                cross * 3 >= la * lb * 2
            };
            if allow {
                let mut va = comp_members.remove(&ra).unwrap_or_else(|| vec![ra]);
                let vb = comp_members.remove(&rb).unwrap_or_else(|| vec![rb]);
                va.extend(vb);
                uf.union(ra, rb);
                let nr = uf.find(ra);
                comp_members.insert(nr, va);
            }
        }

        let mut comp_edges: BTreeMap<usize, Vec<(usize, usize, f64)>> = BTreeMap::new();
        for &(a, b, score, _) in &edges {
            let ra = uf.find(a);
            if ra == uf.find(b) {
                comp_edges.entry(ra).or_default().push((a, b, score));
            }
        }

        for gedges in comp_edges.into_values() {
            let mut mset = BTreeSet::new();
            for &(a, b, _) in &gedges {
                mset.insert(a);
                mset.insert(b);
            }
            let mut t_idxs: Vec<usize> = mset.into_iter().collect();
            t_idxs.sort_by(|&a, &b| {
                (&types[a].krate, &types[a].path, types[a].start_line)
                    .cmp(&(&types[b].krate, &types[b].path, types[b].start_line))
            });
            let crates: Vec<String> = t_idxs
                .iter()
                .map(|&i| types[i].krate.clone())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            let member_ids: Vec<&str> = t_idxs.iter().map(|&i| types[i].canonical_id.as_str()).collect();
            let gid = format!("type:{}", group_id_for(&member_ids, Some("type")));
            let score = gedges.iter().map(|e| e.2).sum::<f64>() / gedges.len() as f64;

            // Compute shared intersection & union of normalized fields/variants across the cluster.
            let mut shared: BTreeSet<&str> = types[t_idxs[0]].entries.iter().map(String::as_str).collect();
            let mut union_set: BTreeSet<&str> = shared.clone();
            for &ti in &t_idxs[1..] {
                let cur: BTreeSet<&str> = types[ti].entries.iter().map(String::as_str).collect();
                shared.retain(|e| cur.contains(e));
                union_set.extend(cur);
            }

            let mut members = Vec::with_capacity(t_idxs.len());
            let mut total_lines = 0usize;
            let mut max_lines = 0usize;
            for &ti in &t_idxs {
                let t = &types[ti];
                let ln = t.end_line.saturating_sub(t.start_line) + 1;
                total_lines += ln;
                max_lines = max_lines.max(ln);
                let m_idx = items.len();
                items.push(make_aux_item(
                    t.krate.clone(),
                    t.path.clone(),
                    t.kind,
                    t.name.clone(),
                    t.canonical_id.clone(),
                    t.start_line,
                    t.end_line,
                    t.start_byte,
                    t.end_byte,
                ));
                members.push(m_idx);
            }
            let removable_lines = total_lines.saturating_sub(max_lines).max(1);
            out_groups.push(DupGroup {
                group_id: gid,
                tier: DupTier::Type,
                members,
                pairs: Vec::new(),
                crates,
                score,
                removable_lines,
                block: None,
                meta: Some(GroupMeta::Type(TypeGroupInfo {
                    kind,
                    shared_entries: shared.into_iter().map(str::to_owned).collect(),
                    total_union: union_set.len(),
                })),
            });
        }
    }
}

/// Cluster active pairs and merge pre-clustered `string`/`const`/`type` groups into ranked `DupGroup`s.
/// Exact/alpha pairs always form equivalence classes; near/semantic edges merge two clusters
/// only when at least 67% of all cross-cluster pairs exist in the edge set (anti-snowball).
fn build_groups(
    args: &Args,
    items: &[Item],
    pairs: &[MatchPair],
    extra_groups: Vec<DupGroup>,
    dismissed: &HashMap<String, Dismissal>,
) -> Vec<DupGroup> {
    let mut item_pairs: Vec<MatchPair> = Vec::new();
    let mut block_pairs: Vec<MatchPair> = Vec::new();

    for p in pairs {
        if !args.include_dismissed && dismissed.contains_key(&p.pair_id) {
            continue;
        }
        if p.tier == DupTier::Block {
            block_pairs.push(p.clone());
        } else {
            item_pairs.push(p.clone());
        }
    }

    // Build edge lookup and sort pairs highest-confidence first (exact/alpha before near/semantic).
    let mut edge_set: HashSet<(usize, usize)> = HashSet::with_capacity(item_pairs.len() * 2);
    for p in &item_pairs {
        let (lo, hi) = if p.a <= p.b { (p.a, p.b) } else { (p.b, p.a) };
        edge_set.insert((lo, hi));
    }
    let mut ordered: Vec<&MatchPair> = item_pairs.iter().collect();
    ordered.sort_by(|x, y| {
        let exact_x = matches!(x.tier, DupTier::Exact | DupTier::Alpha);
        let exact_y = matches!(y.tier, DupTier::Exact | DupTier::Alpha);
        exact_y
            .cmp(&exact_x)
            .then_with(|| y.score.total_cmp(&x.score))
            .then_with(|| x.pair_id.cmp(&y.pair_id))
    });

    let mut uf = UnionFind::new(items.len());
    let mut comp_members: HashMap<usize, Vec<usize>> = HashMap::new();
    for p in &ordered {
        let ra = uf.find(p.a);
        let rb = uf.find(p.b);
        if ra == rb {
            continue;
        }
        let is_exact = matches!(p.tier, DupTier::Exact | DupTier::Alpha);
        let ma = comp_members.get(&ra).map_or(&[][..], Vec::as_slice);
        let mb = comp_members.get(&rb).map_or(&[][..], Vec::as_slice);
        let la = ma.len().max(1);
        let lb = mb.len().max(1);
        let allow_merge = if is_exact || (la == 1 && lb == 1) {
            true
        } else {
            // Count how many cross-edges exist between component `ra` and component `rb`.
            let members_a: &[usize] = if ma.is_empty() { core::slice::from_ref(&ra) } else { ma };
            let members_b: &[usize] = if mb.is_empty() { core::slice::from_ref(&rb) } else { mb };
            let mut cross = 0usize;
            for &u in members_a {
                for &v in members_b {
                    let (lo, hi) = if u <= v { (u, v) } else { (v, u) };
                    if edge_set.contains(&(lo, hi)) {
                        cross += 1;
                    }
                }
            }
            cross * 3 >= la * lb * 2
        };
        if allow_merge {
            let mut va = comp_members.remove(&ra).unwrap_or_else(|| vec![ra]);
            let vb = comp_members.remove(&rb).unwrap_or_else(|| vec![rb]);
            va.extend(vb);
            uf.union(ra, rb);
            let nr = uf.find(ra);
            comp_members.insert(nr, va);
        }
    }

    let mut comp_pairs: BTreeMap<usize, Vec<MatchPair>> = BTreeMap::new();
    let mut residual_pairs: Vec<MatchPair> = Vec::new();
    for p in item_pairs {
        let ra = uf.find(p.a);
        let rb = uf.find(p.b);
        if ra == rb {
            comp_pairs.entry(ra).or_default().push(p);
        } else {
            residual_pairs.push(p);
        }
    }
    // Keep a residual bridge pair as its own 2-member group only if at least one endpoint
    // isn't already in a stronger multi-member cluster (avoids losing orphaned duplicates while
    // keeping noisy bridge edges out of tight clusters).
    let in_cluster: HashSet<usize> = comp_pairs.values().flat_map(|ps| ps.iter().flat_map(|p| [p.a, p.b])).collect();

    let mut groups = Vec::new();

    for p in residual_pairs {
        if !in_cluster.contains(&p.a) || !in_cluster.contains(&p.b) {
            let mut members = vec![p.a, p.b];
            members.sort_by(|&x, &y| {
                (&items[x].krate, &items[x].path, items[x].start_line)
                    .cmp(&(&items[y].krate, &items[y].path, items[y].start_line))
            });
            let crates: Vec<String> = members.iter().map(|&m| items[m].krate.clone()).collect::<BTreeSet<_>>().into_iter().collect();
            let removable_lines = items[p.a].lines().min(items[p.b].lines());
            let gid = p.pair_id.clone();
            groups.push(DupGroup {
                group_id: gid,
                tier: p.tier,
                members,
                pairs: vec![p.clone()],
                crates,
                score: p.score,
                removable_lines,
                block: None,
                meta: None,
            });
        }
    }

    for (_, gpairs) in comp_pairs {
        let mut member_set = BTreeSet::new();
        for p in &gpairs {
            member_set.insert(p.a);
            member_set.insert(p.b);
        }
        let mut members: Vec<usize> = member_set.into_iter().collect();
        members.sort_by(|&x, &y| {
            (&items[x].krate, &items[x].path, items[x].start_line)
                .cmp(&(&items[y].krate, &items[y].path, items[y].start_line))
        });
        let crates: Vec<String> = members
            .iter()
            .map(|&m| items[m].krate.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let total_lines: usize = members.iter().map(|&m| items[m].lines()).sum();
        let max_lines: usize = members.iter().map(|&m| items[m].lines()).max().unwrap_or(0);
        let removable_lines = total_lines.saturating_sub(max_lines);
        let tier = gpairs.iter().map(|p| p.tier).min().unwrap_or(DupTier::Near);
        let score = gpairs.iter().map(|p| p.score).sum::<f64>() / gpairs.len() as f64;
        let member_ids: Vec<&str> = members.iter().map(|&m| items[m].canonical_id.as_str()).collect();
        let gid = group_id_for(&member_ids, None);

        groups.push(DupGroup {
            group_id: gid,
            tier,
            members,
            pairs: gpairs,
            crates,
            score,
            removable_lines,
            block: None,
            meta: None,
        });
    }

    for p in block_pairs {
        let Some(ref blk) = p.block else { continue };
        let members = vec![p.a, p.b];
        let crates: Vec<String> = members
            .iter()
            .map(|&m| items[m].krate.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let a_lines = blk.a_end_line.saturating_sub(blk.a_start_line) + 1;
        let b_lines = blk.b_end_line.saturating_sub(blk.b_start_line) + 1;
        let removable_lines = a_lines.min(b_lines);
        let gid = p.pair_id.clone();
        groups.push(DupGroup {
            group_id: gid,
            tier: DupTier::Block,
            members,
            pairs: vec![p.clone()],
            crates,
            score: p.score,
            removable_lines,
            block: Some(blk.clone()),
            meta: None,
        });
    }

    // Merge pre-clustered `string`, `const`, and `type` groups (honoring group-level dismissals).
    for g in extra_groups {
        if !args.include_dismissed && dismissed.contains_key(&g.group_id) {
            continue;
        }
        groups.push(g);
    }

    // Apply crate & cross-crate filters.
    groups.retain(|g| {
        if args.cross_crate_only && g.crates.len() < 2 {
            return false;
        }
        if let Some(ref target) = args.krate {
            if !g.crates.iter().any(|c| c == target) {
                return false;
            }
        }
        true
    });

    // Rank: highest impact, then cross-crate, then tier, then deterministic group_id.
    groups.sort_by(|a, b| {
        b.sort_weight()
            .cmp(&a.sort_weight())
            .then_with(|| (b.crates.len() >= 2).cmp(&(a.crates.len() >= 2)))
            .then_with(|| a.tier.cmp(&b.tier))
            .then_with(|| a.group_id.cmp(&b.group_id))
    });

    groups
}

/// Load `tools/ratchets/dups-not.json` (returns empty map if file does not exist yet).
fn load_dismissals(path: &Path) -> HashMap<String, Dismissal> {
    if !path.exists() {
        return HashMap::new();
    }
    let Ok(text) = fs::read_to_string(path) else {
        fail(SCRIPT, &format!("{} could not be read", path.display()));
    };
    match parse_dismissals(&text) {
        Ok(out) => out,
        Err(e) => fail(SCRIPT, &format!("{}: {e}", path.display())),
    }
}

/// What is wrong with a dismissals file: its text, then what.
#[derive(Debug, Clone, PartialEq, Eq)]
enum DismissalsError {
    NotJson(json::ParseError),
    NotAnObject,
    Schema(Option<String>),
    NoList,
    /// A key the file or a row does not have: where (`dismissed[3]` or the file), and the key.
    Unknown { at: String, key: String },
    /// A row's field missing or not a string.
    Field { row: usize, key: &'static str },
}

impl core::fmt::Display for DismissalsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DismissalsError::NotJson(e) => write!(f, "is not valid JSON: {e}"),
            DismissalsError::NotAnObject => write!(f, "is not a JSON object"),
            DismissalsError::Schema(None) => write!(f, "missing `schema`"),
            DismissalsError::Schema(Some(schema)) => write!(f, "has schema {schema:?}, expected {DISMISSALS_SCHEMA:?}"),
            DismissalsError::NoList => write!(f, "missing `dismissed` array"),
            DismissalsError::Unknown { at, key } => write!(f, "{at} has the key `{key}`, which a dismissals file does not"),
            DismissalsError::Field { row, key } => write!(f, "dismissed[{row}] missing string `{key}`"),
        }
    }
}

/// The dismissals of `text`, strictly: a key twice, or one but `schema`/`dismissed` (and in a
/// row `id`/`a`/`b`/`reason`), is refused by name.
fn parse_dismissals(text: &str) -> Result<HashMap<String, Dismissal>, DismissalsError> {
    let parsed = json::parse(text).map_err(DismissalsError::NotJson)?;
    let Some(top) = parsed.as_map() else { return Err(DismissalsError::NotAnObject) };
    if let Some((key, _)) = top.iter().find(|(key, _)| !["schema", "dismissed"].contains(key)) {
        return Err(DismissalsError::Unknown { at: "the file".to_owned(), key: key.to_owned() });
    }
    let schema = top.get("schema").and_then(Value::as_str);
    if schema != Some(DISMISSALS_SCHEMA) {
        return Err(DismissalsError::Schema(schema.map(str::to_owned)));
    }
    let Some(arr) = top.get("dismissed").and_then(Value::as_list) else { return Err(DismissalsError::NoList) };
    let mut out = HashMap::with_capacity(arr.len());
    for (idx, row) in arr.iter().enumerate() {
        if let Some((key, _)) = row.as_map().into_iter().flat_map(|it| it.iter()).find(|(key, _)| !["id", "a", "b", "reason"].contains(key)) {
            return Err(DismissalsError::Unknown { at: format!("dismissed[{idx}]"), key: key.to_owned() });
        }
        let get_str = |key: &'static str| {
            row.get(key).and_then(Value::as_str).map(str::to_owned).ok_or(DismissalsError::Field { row: idx, key })
        };
        let d = Dismissal { id: get_str("id")?, a: get_str("a")?, b: get_str("b")?, reason: get_str("reason")? };
        out.insert(d.id.clone(), d);
    }
    Ok(out)
}

/// The text of `tools/ratchets/dups-not.json`: `dismissed` sorted by `id`, two-space pretty,
/// a newline last (the bytes it always was: no float is in it).
fn dismissals_text(dismissed: &HashMap<String, Dismissal>) -> String {
    let mut rows: Vec<&Dismissal> = dismissed.values().collect();
    rows.sort_by(|x, y| x.id.cmp(&y.id));
    let arr = json::list(rows.into_iter().map(|d| json!({"id": d.id, "a": d.a, "b": d.b, "reason": d.reason})));
    let mut pretty = json::to_string_pretty(&json!({"schema": DISMISSALS_SCHEMA, "dismissed": arr}));
    pretty.push('\n');
    pretty
}

/// Save `tools/ratchets/dups-not.json` deterministically sorted by `id`.
fn save_dismissals(path: &Path, dismissed: &HashMap<String, Dismissal>) {
    if let Some(parent) = path.parent() {
        if let Err(e) = fs::create_dir_all(parent) {
            fail(SCRIPT, &format!("could not create {}: {e}", parent.display()));
        }
    }
    if let Err(e) = fs::write(path, dismissals_text(dismissed)) {
        fail(SCRIPT, &format!("could not write {}: {e}", path.display()));
    }
}

/// Extract source lines `start..=end` (1-based inclusive) with line numbers.
fn snippet_lines(sources: &HashMap<String, String>, path: &str, start: usize, end: usize) -> Vec<(usize, String)> {
    let Some(text) = sources.get(path) else { return Vec::new() };
    let all: Vec<&str> = text.split('\n').collect();
    let lo = start.saturating_sub(1).min(all.len());
    let hi = end.min(all.len());
    (lo..hi).map(|idx| (idx + 1, all[idx].to_owned())).collect()
}

/// Compute a compact line-level unified diff between two line slices (for `next` and `show`).
fn line_diff(a: &[(usize, String)], b: &[(usize, String)]) -> Vec<String> {
    let a_trim: Vec<&str> = a.iter().map(|(_, s)| s.trim()).collect();
    let b_trim: Vec<&str> = b.iter().map(|(_, s)| s.trim()).collect();
    if a_trim.len().saturating_mul(b_trim.len()) > 200_000 {
        return vec!["(diff omitted: items exceed 450 lines each)".to_owned()];
    }
    let m = a_trim.len();
    let n = b_trim.len();
    let mut dp = vec![vec![0u16; n + 1]; m + 1];
    for i in (0..m).rev() {
        for j in (0..n).rev() {
            dp[i][j] = if a_trim[i] == b_trim[j] {
                dp[i + 1][j + 1] + 1
            } else {
                dp[i + 1][j].max(dp[i][j + 1])
            };
        }
    }
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < m && j < n {
        if a_trim[i] == b_trim[j] {
            out.push(format!("  {}", a[i].1));
            i += 1;
            j += 1;
        } else if dp[i + 1][j] >= dp[i][j + 1] {
            out.push(format!("- {}", a[i].1));
            i += 1;
        } else {
            out.push(format!("+ {}", b[j].1));
            j += 1;
        }
    }
    while i < m {
        out.push(format!("- {}", a[i].1));
        i += 1;
    }
    while j < n {
        out.push(format!("+ {}", b[j].1));
        j += 1;
    }
    out
}

/// Escape control characters in a string literal preview so terminal tables stay single-line.
fn escape_preview(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

/// Render `literal` with the first occurrence of `needle` highlighted as `[[...]]`, capped cleanly.
fn highlight_substring(literal: &str, needle: &str, max_len: usize) -> String {
    let rendered = if let Some(pos) = literal.find(needle) {
        let before = escape_preview(&literal[..pos]);
        let hit = escape_preview(&literal[pos..pos + needle.len()]);
        let after = escape_preview(&literal[pos + needle.len()..]);
        format!("{before}[[{hit}]]{after}")
    } else {
        escape_preview(literal)
    };
    if rendered.len() > max_len {
        let mut cut = max_len.saturating_sub(3);
        while cut > 0 && !rendered.is_char_boundary(cut) {
            cut -= 1;
        }
        format!("{}...", &rendered[..cut])
    } else {
        rendered
    }
}

fn refactor_hint(group: &DupGroup) -> &'static str {
    match &group.meta {
        Some(GroupMeta::String(info)) => match info.kind {
            StringDupKind::SharedSubstring => {
                "extract one shared `pub const` root (e.g. in `crates/blaze-paths` or a shared leaf crate) and register its home in `tools/homes.txt`"
            }
            StringDupKind::ExactLiteral => {
                "extract one shared `pub const` in a leaf crate and reference it from every caller (or register in `tools/homes.txt`)"
            }
        },
        Some(GroupMeta::Const(info)) => match info.kind {
            ConstDupKind::DuplicateValue => {
                "extract one shared `pub const` into a leaf crate and delete the duplicated definitions"
            }
            ConstDupKind::NameDrift => {
                "audit whether these crates meant the same constant — unify into one shared `pub const` or rename to make distinct semantics explicit"
            }
        },
        Some(GroupMeta::Type(_)) => {
            "unify into one canonical `struct`/`enum` in a shared leaf crate (Rule 30: one-concept-one-home) and delete the duplicate"
        }
        None => match group.tier {
            DupTier::Block => "extract the repeated block into a single shared helper function and call it from both sites",
            _ => "extract one shared helper in a leaf crate and delete the duplicate copy",
        },
    }
}

fn print_group_detail(group: &DupGroup, items: &[Item], sources: &HashMap<String, String>, total_groups: usize, total_lines: usize, dismissed_count: usize) {
    let scope = if group.crates.len() >= 2 { "cross-crate" } else { "same-crate" };
    println!(
        "=== group {} [{} | {} | score {:.3} | ~{} removable lines | {} copies] ===",
        group.group_id,
        group.tier.as_str(),
        scope,
        group.score,
        group.removable_lines,
        group.members.len(),
    );
    println!("Progress: {total_groups} unreviewed groups (~{total_lines} removable lines) | {dismissed_count} dismissed");
    println!();

    match &group.meta {
        Some(GroupMeta::String(info)) => {
            let label = match info.kind {
                StringDupKind::ExactLiteral => "Exact repeated string literal",
                StringDupKind::SharedSubstring => "Maximal shared structural substring",
            };
            println!(
                "{label}: \"{}\" ({} bytes | {} occurrences across {} files, {} crates, {} distinct literals | impact {})",
                escape_preview(&info.text),
                info.text.len(),
                group.members.len(),
                info.distinct_files,
                group.crates.len(),
                info.distinct_literals,
                info.impact,
            );
            println!();
            println!("Occurrences:");
            for (idx, (&m, (col, enc, is_const, full))) in group.members.iter().zip(info.occ_meta.iter()).enumerate().take(40) {
                let it = &items[m];
                let tag = if *is_const { "const" } else { "expr " };
                let shown = highlight_substring(full, &info.text, 96);
                println!(
                    "  [{idx:>2}] {}:{}:{}  [{}]  ({tag}) {}  \"{shown}\"",
                    it.path, it.start_line, col, it.krate, enc,
                );
            }
            if group.members.len() > 40 {
                println!("  ... ({} more occurrences)", group.members.len() - 40);
            }
        }
        Some(GroupMeta::Const(info)) => {
            match info.kind {
                ConstDupKind::DuplicateValue => {
                    println!("Duplicate non-trivial constant value: {}", info.label);
                }
                ConstDupKind::NameDrift => {
                    println!("Cross-crate constant name drift on `{}` (diverged values across {} crates):", info.label, group.crates.len());
                }
            }
            println!();
            println!("Definitions:");
            for (idx, (&m, rhs)) in group.members.iter().zip(info.rhs_previews.iter()).enumerate() {
                let it = &items[m];
                println!(
                    "  [{idx}] {}:{}-{}  [{}]  {} {} = {}",
                    it.path,
                    it.start_line,
                    it.end_line,
                    it.krate,
                    it.kind.as_str(),
                    it.name,
                    rhs,
                );
            }
            if group.members.len() >= 2 {
                println!();
                let (a, b) = (group.members[0], group.members[1]);
                let la = snippet_lines(sources, &items[a].path, items[a].start_line, items[a].end_line);
                let lb = snippet_lines(sources, &items[b].path, items[b].start_line, items[b].end_line);
                println!("--- [0] {}:{}..{} ({}) ---", items[a].path, items[a].start_line, items[a].end_line, items[a].name);
                for (ln, line) in la.iter().take(25) {
                    println!("{ln:>5} | {line}");
                }
                println!("+++ [1] {}:{}..{} ({}) +++", items[b].path, items[b].start_line, items[b].end_line, items[b].name);
                for (ln, line) in lb.iter().take(25) {
                    println!("{ln:>5} | {line}");
                }
            }
        }
        Some(GroupMeta::Type(info)) => {
            println!(
                "Duplicated `{}` definition ({}/{} shared normalized fields/variants):",
                info.kind.as_str(),
                info.shared_entries.len(),
                info.total_union,
            );
            println!("Shared shape: {}", info.shared_entries.iter().take(12).cloned().collect::<Vec<_>>().join(", "));
            if info.shared_entries.len() > 12 {
                println!("  ... (+{} more shared entries)", info.shared_entries.len() - 12);
            }
            println!();
            println!("Members:");
            for (idx, &m) in group.members.iter().enumerate() {
                let it = &items[m];
                println!(
                    "  [{idx}] {}:{}..{} ({} lines)  {} {}  [crate: {}]",
                    it.path,
                    it.start_line,
                    it.end_line,
                    it.lines(),
                    it.kind.as_str(),
                    it.name,
                    it.krate,
                );
            }
            if group.members.len() >= 2 {
                println!();
                let (a, b) = (group.members[0], group.members[1]);
                let la = snippet_lines(sources, &items[a].path, items[a].start_line, items[a].end_line);
                let lb = snippet_lines(sources, &items[b].path, items[b].start_line, items[b].end_line);
                println!("--- [0] {}:{}..{} ({}) ---", items[a].path, items[a].start_line, items[a].end_line, items[a].name);
                for (ln, line) in la.iter().take(60) {
                    println!("{ln:>5} | {line}");
                }
                println!();
                println!("+++ [1] {}:{}..{} ({}) +++", items[b].path, items[b].start_line, items[b].end_line, items[b].name);
                let diff = line_diff(&la, &lb);
                let changed = diff.iter().filter(|l| l.starts_with('-') || l.starts_with('+')).count();
                if changed == 0 {
                    println!("  (byte-identical trimmed lines)");
                } else {
                    for line in diff.iter().take(80) {
                        println!("{line}");
                    }
                    if diff.len() > 80 {
                        println!("  ... ({} more diff lines)", diff.len() - 80);
                    }
                }
            }
        }
        None => {
            println!("Members:");
            for (idx, &m) in group.members.iter().enumerate() {
                let it = &items[m];
                let (sl, el) = match (&group.block, idx) {
                    (Some(b), 0) => (b.a_start_line, b.a_end_line),
                    (Some(b), 1) => (b.b_start_line, b.b_end_line),
                    _ => (it.start_line, it.end_line),
                };
                println!(
                    "  [{idx}] {}:{}..{} ({} lines)  {}  [crate: {}]",
                    it.path,
                    sl,
                    el,
                    el.saturating_sub(sl) + 1,
                    it.name,
                    it.krate,
                );
            }
            if group.pairs.len() > 1 {
                println!();
                println!("Pairs (dismiss a single pair id to split out a false positive without hiding the rest):");
                let pos_of = |item_idx: usize| group.members.iter().position(|&m| m == item_idx);
                let mut sorted_pairs = group.pairs.clone();
                sorted_pairs.sort_by(|x, y| y.score.total_cmp(&x.score).then_with(|| x.pair_id.cmp(&y.pair_id)));
                for p in sorted_pairs.iter().take(12) {
                    if let (Some(ia), Some(ib)) = (pos_of(p.a), pos_of(p.b)) {
                        println!(
                            "  pair {}  [{ia}] <-> [{ib}]  {:<6} score={:.3}  ident={:.3}",
                            p.pair_id,
                            p.tier.as_str(),
                            p.score,
                            p.ident_sim
                        );
                    }
                }
                if sorted_pairs.len() > 12 {
                    println!("  ... ({} more pairs)", sorted_pairs.len() - 12);
                }
            }
            println!();
            if group.members.len() >= 2 {
                let (a, b) = (group.members[0], group.members[1]);
                let (a_s, a_e, b_s, b_e) = if let Some(ref blk) = group.block {
                    (blk.a_start_line, blk.a_end_line, blk.b_start_line, blk.b_end_line)
                } else {
                    (items[a].start_line, items[a].end_line, items[b].start_line, items[b].end_line)
                };
                let la = snippet_lines(sources, &items[a].path, a_s, a_e);
                let lb = snippet_lines(sources, &items[b].path, b_s, b_e);
                println!("--- [0] {}:{}..{} ({}) ---", items[a].path, a_s, a_e, items[a].name);
                for (ln, line) in la.iter().take(60) {
                    println!("{ln:>5} | {line}");
                }
                if la.len() > 60 {
                    println!("  ... ({} more lines)", la.len() - 60);
                }
                println!();
                println!("+++ [1] {}:{}..{} ({}) +++", items[b].path, b_s, b_e, items[b].name);
                let diff = line_diff(&la, &lb);
                let changed = diff.iter().filter(|l| l.starts_with('-') || l.starts_with('+')).count();
                if changed == 0 {
                    println!("  (byte-identical trimmed lines)");
                } else {
                    for line in diff.iter().take(80) {
                        println!("{line}");
                    }
                    if diff.len() > 80 {
                        println!("  ... ({} more diff lines)", diff.len() - 80);
                    }
                }
            }
        }
    }
    println!();
    println!("Refactor hint: {}", refactor_hint(group));
    println!("If NOT a duplicate, dismiss it:");
    println!(
        "  blaze run -q -p scripts --bin dups -- '{{\"command\": \"dismiss\", \"id\": \"{}\", \"reason\": \"<why these are distinct>\"}}'",
        group.group_id
    );
}

fn print_scan_table(args: &Args, items: &[Item], groups: &[DupGroup], dismissed_count: usize, elapsed_ms: u128) {
    let total_removable: usize = groups.iter().map(|g| g.removable_lines).sum();
    let cross_groups = groups.iter().filter(|g| g.crates.len() >= 2).count();
    let mut by_tier: BTreeMap<&str, usize> = BTreeMap::new();
    for g in groups {
        *by_tier.entry(g.tier.as_str()).or_insert(0) += 1;
    }
    let tier_summary: Vec<String> = by_tier.iter().map(|(k, v)| format!("{k}={v}")).collect();
    println!(
        "dups: {} items scanned in {} ms | {} unreviewed groups ({} cross-crate, ~{} removable lines) | {} dismissed | {}",
        items.len(),
        elapsed_ms,
        groups.len(),
        cross_groups,
        total_removable,
        dismissed_count,
        if tier_summary.is_empty() { "none".to_owned() } else { tier_summary.join(", ") }
    );
    if groups.is_empty() {
        return;
    }
    // Per-crate leaderboard by removable lines (shows where deduplication pays most).
    let mut crate_lines: BTreeMap<&str, usize> = BTreeMap::new();
    for g in groups {
        let share = g.removable_lines / g.crates.len().max(1);
        for c in &g.crates {
            *crate_lines.entry(c.as_str()).or_insert(0) += share.max(1);
        }
    }
    if crate_lines.len() > 1 {
        let mut ranked: Vec<(&str, usize)> = crate_lines.into_iter().collect();
        ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));
        let top_crates: Vec<String> = ranked.iter().take(8).map(|(c, n)| format!("{c} (~{n})")).collect();
        println!("Top crates: {}", top_crates.join(", "));
    }
    println!();
    let limit = if args.top == 0 { groups.len() } else { args.top.min(groups.len()) };
    for (rank, g) in groups.iter().take(limit).enumerate() {
        let scope = if g.crates.len() >= 2 { format!("{} crates", g.crates.len()) } else { g.crates[0].clone() };
        let extra = match &g.meta {
            Some(GroupMeta::String(info)) => {
                let tag = match info.kind {
                    StringDupKind::ExactLiteral => "literal",
                    StringDupKind::SharedSubstring => "shared",
                };
                format!("  {tag} \"{}\" (impact={})", escape_preview(&info.text), info.impact)
            }
            Some(GroupMeta::Const(info)) => match info.kind {
                ConstDupKind::DuplicateValue => format!("  val={}", info.label),
                ConstDupKind::NameDrift => format!("  drift `{}`", info.label),
            },
            Some(GroupMeta::Type(info)) => {
                format!("  {} ({}/{} fields)", info.kind.as_str(), info.shared_entries.len(), info.total_union)
            }
            None => String::new(),
        };
        println!(
            "{:>3}. [{}] {:<6} score={:.3}  ~{:>4} lines  {:>2} copies  ({}){}",
            rank + 1,
            g.group_id,
            g.tier.as_str(),
            g.score,
            g.removable_lines,
            g.members.len(),
            scope,
            extra,
        );
        match &g.meta {
            Some(GroupMeta::String(info)) => {
                for (&m, (col, enc, _, full)) in g.members.iter().zip(info.occ_meta.iter()).take(4) {
                    let it = &items[m];
                    println!(
                        "       {}:{}:{}  {}  \"{}\"",
                        it.path,
                        it.start_line,
                        col,
                        enc,
                        highlight_substring(full, &info.text, 72)
                    );
                }
            }
            Some(GroupMeta::Const(info)) => {
                for (&m, rhs) in g.members.iter().zip(info.rhs_previews.iter()).take(4) {
                    let it = &items[m];
                    println!("       {}:{}  {} {} = {}", it.path, it.start_line, it.kind.as_str(), it.name, rhs);
                }
            }
            _ => {
                for (mi, &m) in g.members.iter().take(4).enumerate() {
                    let it = &items[m];
                    let (sl, el) = match (&g.block, mi) {
                        (Some(b), 0) => (b.a_start_line, b.a_end_line),
                        (Some(b), 1) => (b.b_start_line, b.b_end_line),
                        _ => (it.start_line, it.end_line),
                    };
                    println!("       {}:{}-{}  {}", it.path, sl, el, it.name);
                }
            }
        }
        if g.members.len() > 4 {
            println!("       ... and {} more", g.members.len() - 4);
        }
    }
    if groups.len() > limit {
        println!();
        println!("... showing top {limit} of {} groups (pass `\"top\": 0` for all, or `\"command\": \"next\"` to triage #1)", groups.len());
    }
}

/// Format the hill-climbing burndown dashboard (`summary` / `hillclimb`).
fn format_summary_dashboard(out: &PipelineOut) -> String {
    let mut s = String::new();
    let groups = &out.groups;
    let total_removable: usize = groups.iter().map(|g| g.removable_lines).sum();
    let cross_total = groups.iter().filter(|g| g.crates.len() >= 2).count();
    let same_total = groups.len().saturating_sub(cross_total);
    let _ = writeln!(
        s,
        "dups summary ({} ms): {} files | {} fns/macros | {} consts | {} types | {} strings",
        out.elapsed_ms,
        out.scanned_counts.files,
        out.scanned_counts.code_items,
        out.scanned_counts.consts,
        out.scanned_counts.types,
        out.scanned_counts.strings,
    );
    let _ = writeln!(
        s,
        "Unreviewed: {} groups ({} cross-crate, {} same-crate) | ~{} removable lines | {} dismissed",
        groups.len(),
        cross_total,
        same_total,
        total_removable,
        out.dismissed.len(),
    );
    let _ = writeln!(s);
    let _ = writeln!(s, "By tier:");
    let _ = writeln!(s, "  {:<10} {:>7} {:>7} {:>7} {:>8} {:>10}", "tier", "groups", "cross", "same", "sites", "lines/imp");
    let tiers = [
        DupTier::Exact,
        DupTier::Alpha,
        DupTier::Near,
        DupTier::Block,
        DupTier::Const,
        DupTier::String,
        DupTier::Type,
        DupTier::Semantic,
    ];
    for tier in tiers {
        let mut g_cnt = 0usize;
        let mut cross = 0usize;
        let mut sites = 0usize;
        let mut metric = 0usize;
        for g in groups {
            if g.tier == tier {
                g_cnt += 1;
                if g.crates.len() >= 2 {
                    cross += 1;
                }
                sites += g.members.len();
                metric += match &g.meta {
                    Some(GroupMeta::String(info)) => info.impact,
                    _ => g.removable_lines,
                };
            }
        }
        if g_cnt > 0 || tier != DupTier::Semantic {
            let _ = writeln!(
                s,
                "  {:<10} {:>7} {:>7} {:>7} {:>8} {:>10}",
                tier.as_str(),
                g_cnt,
                cross,
                g_cnt.saturating_sub(cross),
                sites,
                metric,
            );
        }
    }

    // Top 10 highest-duplication crates.
    let mut crate_stats: BTreeMap<&str, (usize, usize, usize, BTreeMap<&str, usize>)> = BTreeMap::new();
    for g in groups {
        let share = g.removable_lines / g.crates.len().max(1);
        let is_cross = usize::from(g.crates.len() >= 2);
        for c in &g.crates {
            let entry = crate_stats.entry(c.as_str()).or_insert_with(|| (0, 0, 0, BTreeMap::new()));
            entry.0 += 1;
            entry.1 += is_cross;
            entry.2 += share.max(1);
            *entry.3.entry(g.tier.as_str()).or_insert(0) += 1;
        }
    }
    if !crate_stats.is_empty() {
        let mut ranked: Vec<(&str, (usize, usize, usize, BTreeMap<&str, usize>))> = crate_stats.into_iter().collect();
        ranked.sort_by(|a, b| b.1.2.cmp(&a.1.2).then_with(|| b.1.0.cmp(&a.1.0)).then_with(|| a.0.cmp(b.0)));
        let _ = writeln!(s);
        let _ = writeln!(s, "Top 10 crates by duplication:");
        for (idx, (krate, (g_cnt, cross, lines, tiers_map))) in ranked.iter().take(10).enumerate() {
            let breakdown: Vec<String> = tiers_map.iter().map(|(t, n)| format!("{t}={n}")).collect();
            let _ = writeln!(
                s,
                "  {:>2}. {:<28} {:>4} groups ({:>3} cross)  ~{:>5} lines  [{}]",
                idx + 1,
                krate,
                g_cnt,
                cross,
                lines,
                breakdown.join(", "),
            );
        }
    }

    let _ = writeln!(s);
    if let Some(first) = groups.first() {
        let _ = writeln!(
            s,
            "Next highest-impact target: [{}] {} ({} copies, ~{} removable lines)",
            first.group_id,
            first.tier.as_str(),
            first.members.len(),
            first.removable_lines,
        );
        let _ = writeln!(s, "Run: blaze run -q -p scripts --bin dups -- '{{\"command\": \"next\"}}'");
        let _ = writeln!(
            s,
            "Or focus one tier: blaze run -q -p scripts --bin dups -- '{{\"command\": \"next\", \"tier\": \"{}\"}}'",
            first.tier.as_str(),
        );
    } else {
        let _ = writeln!(s, "0 unreviewed duplicates remaining! All clear.");
    }
    s
}

fn summary_json(out: &PipelineOut) -> Value {
    let groups = &out.groups;
    let total_removable: usize = groups.iter().map(|g| g.removable_lines).sum();
    let cross_total = groups.iter().filter(|g| g.crates.len() >= 2).count();
    let tiers = [
        DupTier::Exact,
        DupTier::Alpha,
        DupTier::Near,
        DupTier::Block,
        DupTier::Const,
        DupTier::String,
        DupTier::Type,
        DupTier::Semantic,
    ];
    let mut by_tier = json::map();
    for tier in tiers {
        let mut g_cnt = 0usize;
        let mut cross = 0usize;
        let mut sites = 0usize;
        let mut metric = 0usize;
        for g in groups {
            if g.tier == tier {
                g_cnt += 1;
                if g.crates.len() >= 2 {
                    cross += 1;
                }
                sites += g.members.len();
                metric += match &g.meta {
                    Some(GroupMeta::String(info)) => info.impact,
                    _ => g.removable_lines,
                };
            }
        }
        by_tier.put(
            tier.as_str(),
            json!({
                "groups": g_cnt,
                "cross_crate": cross,
                "same_crate": g_cnt.saturating_sub(cross),
                "sites": sites,
                "impact": metric,
            }),
        );
    }
    let mut crate_lines: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    for g in groups {
        let share = g.removable_lines / g.crates.len().max(1);
        for c in &g.crates {
            let e = crate_lines.entry(c.as_str()).or_insert((0, 0));
            e.0 += 1;
            e.1 += share.max(1);
        }
    }
    let mut ranked: Vec<(&str, usize, usize)> = crate_lines.into_iter().map(|(c, (g, l))| (c, g, l)).collect();
    ranked.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| b.1.cmp(&a.1)).then_with(|| a.0.cmp(b.0)));
    let top_crates = json::list(ranked.into_iter().take(10).map(|(c, g, l)| {
        json!({"crate": c, "groups": g, "removable_lines": l})
    }));
    let next_id = groups.first().map(|g| json::text(&g.group_id)).unwrap_or(Value::Null);
    json!({
        "schema": REPORT_SCHEMA,
        "groups_count": groups.len(),
        "cross_crate_groups": cross_total,
        "same_crate_groups": groups.len().saturating_sub(cross_total),
        "removable_lines": total_removable,
        "dismissed": out.dismissed.len(),
        "next_id": next_id,
        "by_tier": Value::Map(by_tier),
        "top_crates": top_crates,
    })
}

fn scan_json(items: &[Item], groups: &[DupGroup], dismissed_count: usize) -> Value {
    let total_removable: usize = groups.iter().map(|g| g.removable_lines).sum();
    let jgroups = json::list(groups.iter().map(|g| {
        let members = json::list(g.members.iter().enumerate().map(|(mi, &m)| {
            let it = &items[m];
            let (sl, el) = match (&g.block, mi) {
                (Some(b), 0) => (b.a_start_line, b.a_end_line),
                (Some(b), 1) => (b.b_start_line, b.b_end_line),
                _ => (it.start_line, it.end_line),
            };
            json!({
                "canonical_id": it.canonical_id,
                "crate": it.krate,
                "path": it.path,
                "start_line": sl,
                "end_line": el,
                "kind": it.kind.as_str(),
                "name": it.name,
            })
        }));
        let pair_ids = json::list(g.pairs.iter().map(|p| json::text(&p.pair_id)));
        let ident_sim = if g.pairs.is_empty() {
            1.0
        } else {
            g.pairs.iter().map(|p| p.ident_sim).sum::<f64>() / g.pairs.len() as f64
        };
        // Both floats are rounded to thousandths, so neither is in `1e-5 <= |x| < 1e-4`, the one
        // range blaze-json writes otherwise than the old writer did: the bytes are as they were.
        let mut gm = json::map();
        gm.put("id", json::of(&g.group_id));
        gm.put("tier", json::text(g.tier.as_str()));
        gm.put("score", json::of(&((g.score * 1000.0).round() / 1000.0)));
        gm.put("removable_lines", json::of(&g.removable_lines));
        gm.put("cross_crate", json::of(&(g.crates.len() >= 2)));
        gm.put("crates", json::list(g.crates.iter().map(|c| json::text(c))));
        gm.put("members", members);
        gm.put("pair_ids", pair_ids);
        gm.put("ident_sim", json::of(&((ident_sim * 1000.0).round() / 1000.0)));
        if let Some(ref blk) = g.block {
            gm.put("block_tokens", json::of(&blk.tokens));
        }
        match &g.meta {
            Some(GroupMeta::String(info)) => {
                gm.put("string_kind", json::text(info.kind.as_str()));
                gm.put("matched_text", json::text(&info.text));
                gm.put("distinct_files", json::of(&info.distinct_files));
                gm.put("distinct_literals", json::of(&info.distinct_literals));
                gm.put("impact", json::of(&info.impact));
            }
            Some(GroupMeta::Const(info)) => {
                gm.put("const_kind", json::text(info.kind.as_str()));
                gm.put("const_label", json::text(&info.label));
            }
            Some(GroupMeta::Type(info)) => {
                gm.put("type_kind", json::text(info.kind.as_str()));
                gm.put("shared_fields", json::of(&info.shared_entries.len()));
                gm.put("union_fields", json::of(&info.total_union));
            }
            None => {}
        }
        Value::Map(gm)
    }));
    json!({
        "schema": REPORT_SCHEMA,
        "items_scanned": items.len(),
        "groups_count": groups.len(),
        "removable_lines": total_removable,
        "dismissed_pairs": dismissed_count,
        "groups": jgroups,
    })
}

fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            _ => out.push(ch),
        }
    }
    out
}

fn write_html_report(out_path: &Path, items: &[Item], groups: &[DupGroup], sources: &HashMap<String, String>, dismissed_count: usize) {
    if let Some(parent) = out_path.parent() {
        if let Err(e) = fs::create_dir_all(parent) {
            fail(SCRIPT, &format!("could not create {}: {e}", parent.display()));
        }
    }
    let total_removable: usize = groups.iter().map(|g| g.removable_lines).sum();
    let mut body = String::new();
    for g in groups.iter().take(250) {
        let scope = if g.crates.len() >= 2 { format!("{} crates", g.crates.len()) } else { g.crates[0].clone() };
        let subtitle = match &g.meta {
            Some(GroupMeta::String(info)) => format!(" · <code>{}</code> (impact {})", html_escape(&escape_preview(&info.text)), info.impact),
            Some(GroupMeta::Const(info)) => format!(" · <code>{}</code>", html_escape(&info.label)),
            Some(GroupMeta::Type(info)) => format!(" · {}/{} fields", info.shared_entries.len(), info.total_union),
            None => String::new(),
        };
        let _ = write!(
            body,
            "<section class=\"tier-{}\"><h3><code>{}</code> · {} <small>{} copies · {} · ~{} removable lines · score {:.3}{}</small></h3><ul>",
            g.tier.as_str(),
            html_escape(&g.group_id),
            g.tier.as_str(),
            g.members.len(),
            html_escape(&scope),
            g.removable_lines,
            g.score,
            subtitle,
        );
        for (mi, &m) in g.members.iter().take(20).enumerate() {
            let it = &items[m];
            let (sl, el) = match (&g.block, mi) {
                (Some(b), 0) => (b.a_start_line, b.a_end_line),
                (Some(b), 1) => (b.b_start_line, b.b_end_line),
                _ => (it.start_line, it.end_line),
            };
            let extra = match &g.meta {
                Some(GroupMeta::String(info)) => info
                    .occ_meta
                    .get(mi)
                    .map(|(_, _, _, full)| format!(" · <code>\"{}\"</code>", html_escape(&highlight_substring(full, &info.text, 80))))
                    .unwrap_or_default(),
                Some(GroupMeta::Const(info)) => info
                    .rhs_previews
                    .get(mi)
                    .map(|rhs| format!(" = <code>{}</code>", html_escape(rhs)))
                    .unwrap_or_default(),
                _ => String::new(),
            };
            let _ = write!(
                body,
                "<li><span class=crate>{}</span><code>{}:{}-{}</code> · <code>{}</code>{}</li>",
                html_escape(&it.krate),
                html_escape(&it.path),
                sl,
                el,
                html_escape(&it.name),
                extra,
            );
        }
        body.push_str("</ul>");
        let dismiss_cmd = format!(
            "blaze run -q -p scripts --bin dups -- '{{\"command\": \"dismiss\", \"id\": \"{}\", \"reason\": \"...\"}}'",
            g.group_id
        );
        let _ = write!(body, "<div class=cmd>Dismiss: <code>{}</code></div>", html_escape(&dismiss_cmd));
        if g.members.len() >= 2 && !matches!(g.meta, Some(GroupMeta::String(_))) {
            body.push_str("<details><summary>compare first two</summary><div class=pair>");
            for (mi, &m) in g.members.iter().take(2).enumerate() {
                let it = &items[m];
                let (sl, el) = match (&g.block, mi) {
                    (Some(b), 0) => (b.a_start_line, b.a_end_line),
                    (Some(b), 1) => (b.b_start_line, b.b_end_line),
                    _ => (it.start_line, it.end_line),
                };
                let lines = snippet_lines(sources, &it.path, sl, el);
                let joined: String = lines.iter().take(80).map(|(n, l)| format!("{n:>4} | {l}")).collect::<Vec<_>>().join("\n");
                let _ = write!(
                    body,
                    "<div><div class=cap>{}:{}-{}</div><pre>{}</pre></div>",
                    html_escape(&it.path),
                    sl,
                    el,
                    html_escape(&joined),
                );
            }
            body.push_str("</div></details>");
        }
        body.push_str("</section>\n");
    }
    let page = format!(
        r#"<!doctype html><meta charset=utf-8><title>blaze dups report</title>
<style>
body{{font:14px/1.45 -apple-system,system-ui,sans-serif;max-width:1440px;margin:2em auto;padding:0 1em;color:#222}}
h3{{margin:.2em 0;font-size:15px}} small{{color:#666;font-weight:normal}}
section{{border:1px solid #e0e0e0;border-left:4px solid #0b62c4;border-radius:6px;padding:.7em 1em;margin:.8em 0}}
section.tier-exact{{border-left-color:#c62828}} section.tier-alpha{{border-left-color:#e65100}}
section.tier-near{{border-left-color:#0b62c4}} section.tier-block{{border-left-color:#6a1b9a}}
section.tier-const{{border-left-color:#00838f}} section.tier-string{{border-left-color:#2e7d32}}
section.tier-type{{border-left-color:#ad1457}}
ul{{margin:.3em 0;padding-left:1.2em}} .crate{{display:inline-block;min-width:12em;color:#555}}
.cmd{{font-size:12px;color:#555;margin:.4em 0}} .pair{{display:grid;grid-template-columns:1fr 1fr;gap:.6em;margin-top:.5em}}
.cap{{font:12px monospace;color:#555;margin-bottom:.2em}}
pre{{background:#f6f6f6;padding:.6em;overflow:auto;font-size:12px;margin:0;border-radius:4px}}
@media (prefers-color-scheme:dark){{body{{background:#141414;color:#ddd}}section{{border-color:#333}}pre{{background:#1f1f1f}}.crate,.cmd,.cap,small{{color:#999}}}}
</style>
<h1>Duplicate code report</h1>
<p>{} items scanned · <strong>{}</strong> unreviewed groups (~<strong>{}</strong> removable lines) · {} dismissed.</p>
{}
"#,
        items.len(),
        groups.len(),
        total_removable,
        dismissed_count,
        body,
    );
    if let Err(e) = fs::write(out_path, page) {
        fail(SCRIPT, &format!("could not write {}: {e}", out_path.display()));
    }
    eprintln!("[dups] wrote {}", out_path.display());
}

/// Per-crate unreviewed duplicate item counts (each duplicated item counted once in its crate).
fn per_crate_counts(items: &[Item], groups: &[DupGroup]) -> BTreeMap<String, Vec<ratchet::Hit<String>>> {
    let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut out: BTreeMap<String, Vec<ratchet::Hit<String>>> = BTreeMap::new();
    for g in groups {
        for (mi, &m) in g.members.iter().enumerate() {
            let it = &items[m];
            let line = match (&g.block, mi) {
                (Some(b), 0) => b.a_start_line,
                (Some(b), 1) => b.b_start_line,
                _ => it.start_line,
            };
            if seen.insert((m, line)) {
                out.entry(it.krate.clone()).or_default().push(ratchet::Hit {
                    path: it.path.clone(),
                    line,
                    what: format!("[{} {}] {}", g.tier.as_str(), g.group_id, it.name),
                });
            }
        }
    }
    for list in out.values_mut() {
        list.sort_by(|a, b| (&a.path, a.line, &a.what).cmp(&(&b.path, b.line, &b.what)));
    }
    out
}

struct ScanCounts {
    files: usize,
    code_items: usize,
    consts: usize,
    types: usize,
    strings: usize,
}

struct PipelineOut {
    items: Vec<Item>,
    sources: HashMap<String, String>,
    pairs: Vec<MatchPair>,
    groups: Vec<DupGroup>,
    live_group_ids: HashSet<String>,
    dismissed: HashMap<String, Dismissal>,
    scanned_counts: ScanCounts,
    elapsed_ms: u128,
}

fn run_pipeline(args: &Args, root: &Path) -> PipelineOut {
    let started = std::time::Instant::now();
    let tests = Tests::new(SCRIPT);
    let skip: HashSet<String> = args.skip.iter().cloned().collect();
    let want = |k: &str| args.kinds.iter().any(|s| s == k);
    let want_code = want("exact") || want("alpha") || want("near") || want("block") || want("semantic") || args.embed_url.is_some();
    let want_consts = want("const");
    let want_types = want("type");
    let want_strings = want("string");

    let wanted_kinds: HashSet<ItemKind> = if want_code {
        args.item_kinds
            .iter()
            .filter_map(|k| match k.as_str() {
                "fn" => Some(ItemKind::Fn),
                "macro" => Some(ItemKind::Macro),
                "struct" => Some(ItemKind::Struct),
                "enum" => Some(ItemKind::Enum),
                _ => None,
            })
            .collect()
    } else {
        HashSet::new()
    };

    let keep_test_files = want_strings && args.include_test_strings;
    let files = collect_sources(root, &args.dirs, &skip, args.include_examples, args.skip_generated, keep_test_files, &tests);
    let files_count = files.len();
    let jobs = std::thread::available_parallelism().map_or(4, core::num::NonZeroUsize::get).min(16);
    let mut raw_items = Vec::new();
    let mut raw_consts = Vec::new();
    let mut raw_types = Vec::new();
    let mut raw_strings = Vec::new();
    fan_out(
        jobs,
        &files,
        |(sf, tlines)| {
            extract_file(
                sf,
                tlines,
                &wanted_kinds,
                args.min_lines,
                args.min_tokens,
                want_consts,
                want_types,
                args.type_min_fields,
                want_strings,
                args.include_test_strings,
            )
        },
        |mut chunk| {
            raw_items.append(&mut chunk.items);
            raw_consts.append(&mut chunk.consts);
            raw_types.append(&mut chunk.types);
            raw_strings.append(&mut chunk.strings);
        },
    );
    raw_items.sort_by(|a, b| (&a.path, a.start_line, &a.canonical_id).cmp(&(&b.path, b.start_line, &b.canonical_id)));
    raw_consts.sort_by(|a, b| (&a.path, a.start_line, &a.canonical_id).cmp(&(&b.path, b.start_line, &b.canonical_id)));
    raw_types.sort_by(|a, b| (&a.path, a.start_line, &a.canonical_id).cmp(&(&b.path, b.start_line, &b.canonical_id)));
    raw_strings.sort_by(|a, b| (&a.path, a.line, a.col).cmp(&(&b.path, b.line, b.col)));

    let scanned_counts = ScanCounts {
        files: files_count,
        code_items: raw_items.len(),
        consts: raw_consts.len(),
        types: raw_types.len(),
        strings: raw_strings.len(),
    };

    let mut sources: HashMap<String, String> = HashMap::with_capacity(files.len());
    for (sf, _) in files {
        sources.insert(sf.rel_path, sf.text);
    }

    let (mut items, local_sentinel, vocab) = intern_items(raw_items);
    let pairs = if want_code {
        detect_pairs(args, root, &items, local_sentinel, &vocab, &sources)
    } else {
        Vec::new()
    };

    let mut extra_groups = Vec::new();
    if want_consts {
        detect_consts(&raw_consts, &mut items, &mut extra_groups);
    }
    if want_types {
        detect_types(args, &raw_types, &mut items, &mut extra_groups);
    }
    if want_strings {
        detect_strings(args, &raw_strings, &mut items, &mut extra_groups);
    }
    let live_group_ids: HashSet<String> = extra_groups.iter().map(|g| g.group_id.clone()).collect();

    let dismiss_path = root.join(&args.dismissals);
    let dismissed = load_dismissals(&dismiss_path);
    let groups = build_groups(args, &items, &pairs, extra_groups, &dismissed);
    let elapsed_ms = started.elapsed().as_millis();
    PipelineOut {
        items,
        sources,
        pairs,
        groups,
        live_group_ids,
        dismissed,
        scanned_counts,
        elapsed_ms,
    }
}

/// Evaluate ratchet problems against `tools/ratchets/dups.txt` (shared by `check` and `selftest`).
fn check_ratchet_problems(root: &Path, items: &[Item], groups: &[DupGroup]) -> Result<Vec<String>, String> {
    let list_path = root.join(RATCHET_LIST);
    let text = fs::read_to_string(&list_path).map_err(|e| format!("{RATCHET_LIST} could not be read: {e}"))?;
    let rows = ratchet::parse_rows(RATCHET_LIST, &text).map_err(|e| e.to_string())?;
    let hits = per_crate_counts(items, groups);
    let policy = Policy {
        list: RATCHET_LIST,
        noun: "duplicate items",
        instead: INSTEAD_MSG,
        rule: RULE_MSG,
        at_zero: &[],
    };
    Ok(ratchet::problems(
        &policy,
        &hits,
        &rows,
        None,
        None,
        &ratchet::Moves::none(),
        |h| format!("{}:{} ({})", h.path, h.line, h.what),
    ))
}

fn write_stdout_line(s: &str) {
    use std::io::Write as _;
    let mut out = std::io::stdout().lock();
    if let Err(e) = out.write_all(s.as_bytes()).and_then(|()| out.write_all(b"\n")) {
        if e.kind() == std::io::ErrorKind::BrokenPipe {
            blaze_script::exit(0);
        }
        fail(SCRIPT, &format!("stdout write failed: {e}"));
    }
}

/// Classifies a non-test string literal into a closed-vocabulary category tracked by `vocab-check`:
/// `BLAZE_*`/`CARGO_*` env vars, Rust target triples, and `--flag-name` CLI flags.
fn classify_vocab_literal(s: &str) -> Option<&'static str> {
    if (s.starts_with("BLAZE_") || s.starts_with("CARGO_"))
        && s.len() > 6
        && s.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
    {
        return Some("env");
    }
    if let Some(rest) = s.strip_prefix("--")
        && rest.len() >= 2
        && rest.bytes().next().is_some_and(|b| b.is_ascii_lowercase())
        && !rest.ends_with('-')
        && !rest.contains("--")
        && rest.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
    {
        return Some("flag");
    }
    if is_target_triple_literal(s) {
        return Some("triple");
    }
    None
}

fn is_target_triple_literal(s: &str) -> bool {
    const ARCHS: [&str; 17] = [
        "aarch64", "x86_64", "arm64", "armv7", "i686", "i586", "riscv32", "riscv64", "wasm32",
        "wasm64", "powerpc64", "powerpc64le", "s390x", "loongarch64", "mips64", "sparc64",
        "nvptx64",
    ];
    const VENDORS_OR_OS: [&str; 14] = [
        "apple", "unknown", "pc", "linux", "darwin", "windows", "freebsd", "none", "wasi",
        "emscripten", "redox", "fuchsia", "ios", "macos",
    ];
    let mut parts = s.split('-');
    let Some(arch) = parts.next() else { return false };
    if !ARCHS.contains(&arch) {
        return false;
    }
    let Some(second) = parts.next() else { return false };
    let Some(third) = parts.next() else { return false };
    let fourth = parts.next();
    if parts.next().is_some() {
        return false;
    }
    let valid_part = |p: &str| {
        !p.is_empty() && p.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
    };
    if !valid_part(second) || !valid_part(third) || fourth.is_some_and(|f| !valid_part(f)) {
        return false;
    }
    VENDORS_OR_OS.contains(&second) || VENDORS_OR_OS.contains(&third)
}

/// Scans all non-test `.rs` files in `args.dirs` and returns per-crate hits for closed-vocabulary
/// literals (`BLAZE_*`/`CARGO_*`, target triples, `--flag-name`) repeated across `>= 2` crates.
fn vocab_per_crate_hits(args: &Args, root: &Path) -> (usize, BTreeMap<String, Vec<ratchet::Hit<String>>>) {
    let tests = Tests::new(SCRIPT);
    let skip: HashSet<String> = args.skip.iter().cloned().collect();
    let files = collect_sources(root, &args.dirs, &skip, args.include_examples, args.skip_generated, false, &tests);
    let jobs = std::thread::available_parallelism().map_or(4, core::num::NonZeroUsize::get).min(16);
    let empty_kinds: HashSet<ItemKind> = HashSet::new();
    let mut raw_strings = Vec::new();
    fan_out(
        jobs,
        &files,
        |(sf, tlines)| {
            extract_file(
                sf,
                tlines,
                &empty_kinds,
                args.min_lines,
                args.min_tokens,
                false,
                false,
                args.type_min_fields,
                true,
                false,
            )
        },
        |mut chunk| {
            raw_strings.append(&mut chunk.strings);
        },
    );
    raw_strings.sort_by(|a, b| (&a.path, a.line, a.col).cmp(&(&b.path, b.line, b.col)));

    // Group vocabulary literals by (category, text) -> per-crate first occurrence.
    let mut by_vocab: BTreeMap<(&'static str, String), BTreeMap<String, (String, usize)>> = BTreeMap::new();
    for occ in &raw_strings {
        if let Some(cat) = classify_vocab_literal(&occ.text) {
            by_vocab
                .entry((cat, occ.text.clone()))
                .or_default()
                .entry(occ.krate.clone())
                .or_insert_with(|| (occ.path.clone(), occ.line));
        }
    }

    let mut groups = 0usize;
    let mut out: BTreeMap<String, Vec<ratchet::Hit<String>>> = BTreeMap::new();
    for ((cat, lit), crates) in by_vocab {
        if crates.len() < 2 {
            continue;
        }
        groups += 1;
        for (krate, (path, line)) in crates {
            out.entry(krate).or_default().push(ratchet::Hit {
                path,
                line,
                what: format!("[vocab:{cat}] {lit:?}"),
            });
        }
    }
    for list in out.values_mut() {
        list.sort_by(|a, b| (&a.path, a.line, &a.what).cmp(&(&b.path, b.line, &b.what)));
    }
    (groups, out)
}

fn cmd_main(args: Args) {
    let root = PathBuf::from(&args.root);
    let dismiss_path = root.join(&args.dismissals);

    if args.command == "vocab-write" || args.command == "vocab-check" {
        let (groups, hits) = vocab_per_crate_hits(&args, &root);
        let total_hits: usize = hits.values().map(Vec::len).sum();
        let summary = format!(
            "{total_hits} cross-crate vocab duplicate entries across {} crates ({groups} distinct literals)",
            hits.len()
        );
        let policy = Policy {
            list: VOCAB_RATCHET_LIST,
            noun: "cross-crate vocab duplicates",
            instead: VOCAB_INSTEAD_MSG,
            rule: RULE_MSG,
            at_zero: &[],
        };
        let run = ratchet::Run {
            script: SCRIPT,
            policy: &policy,
            header: VOCAB_RATCHET_HEADER,
            root: &root,
            write: args.command == "vocab-write",
            base: args.base.as_deref(),
            summary: &summary,
        };
        ratchet::write_or_check(
            &run,
            &hits,
            |h| format!("{}:{} ({})", h.path, h.line, h.what),
            |at| vocab_per_crate_hits(&args, at).1,
        );
        return;
    }

    if args.command == "undismiss" {
        let mut target_ids = args.ids.clone();
        if let Some(ref id) = args.id {
            target_ids.push(id.clone());
        }
        if target_ids.is_empty() {
            fail(SCRIPT, "`undismiss` requires `id` or `ids`");
        }
        let mut dismissed = load_dismissals(&dismiss_path);
        let mut removed = 0usize;
        for id in &target_ids {
            if dismissed.remove(id).is_none() {
                fail(SCRIPT, &format!("no dismissed entry with id {id:?} in {}", dismiss_path.display()));
            }
            removed += 1;
        }
        save_dismissals(&dismiss_path, &dismissed);
        println!("dups: removed {removed} dismissal(s) ({} remaining)", dismissed.len());
        return;
    }

    let mut out = run_pipeline(&args, &root);

    match args.command.as_str() {
        "scan" => {
            if let Some(ref html_rel) = args.html_out {
                let html_path = root.join(html_rel);
                write_html_report(&html_path, &out.items, &out.groups, &out.sources, out.dismissed.len());
            }
            if args.format == "json" {
                write_stdout_line(&json::to_string(&scan_json(&out.items, &out.groups, out.dismissed.len())));
            } else {
                print_scan_table(&args, &out.items, &out.groups, out.dismissed.len(), out.elapsed_ms);
            }
        }
        "summary" | "hillclimb" => {
            if args.format == "json" {
                write_stdout_line(&json::to_string(&summary_json(&out)));
            } else {
                print!("{}", format_summary_dashboard(&out));
            }
        }
        "next" => {
            if let Some(first) = out.groups.first() {
                let total_lines: usize = out.groups.iter().map(|g| g.removable_lines).sum();
                print_group_detail(first, &out.items, &out.sources, out.groups.len(), total_lines, out.dismissed.len());
            } else {
                println!("dups: 0 unreviewed duplicates remaining! ({} dismissed)", out.dismissed.len());
            }
        }
        "show" => {
            let Some(ref id) = args.id else {
                fail(SCRIPT, "`show` requires `id`");
            };
            let total_lines: usize = out.groups.iter().map(|g| g.removable_lines).sum();
            if let Some(g) = out.groups.iter().find(|g| g.group_id == *id || g.pairs.iter().any(|p| p.pair_id == *id)) {
                print_group_detail(g, &out.items, &out.sources, out.groups.len(), total_lines, out.dismissed.len());
            } else {
                fail(SCRIPT, &format!("no active group or pair with id {id:?}"));
            }
        }
        "dismiss" => {
            let mut target_ids = args.ids.clone();
            if let Some(ref id) = args.id {
                target_ids.push(id.clone());
            }
            if target_ids.is_empty() {
                fail(SCRIPT, "`dismiss` requires `id` or `ids`");
            }
            let reason = args.reason.as_deref().unwrap_or("").trim();
            if reason.is_empty() {
                fail(SCRIPT, "`dismiss` requires a non-empty `reason` explaining why these are not duplicates");
            }
            let mut added = 0usize;
            for id in &target_ids {
                if let Some(g) = out.groups.iter().find(|g| g.group_id == *id) {
                    if g.tier.is_group_dismissed() {
                        let (a_desc, b_desc) = match &g.meta {
                            Some(GroupMeta::String(info)) => (
                                format!("{}:{}", info.kind.as_str(), escape_preview(&info.text)),
                                g.crates.join(", "),
                            ),
                            Some(GroupMeta::Const(info)) => (
                                format!("const:{}:{}", info.kind.as_str(), info.label),
                                g.crates.join(", "),
                            ),
                            Some(GroupMeta::Type(_)) => {
                                let a = g.members.first().map(|&m| out.items[m].canonical_id.clone()).unwrap_or_default();
                                let b = g.members.get(1).map(|&m| out.items[m].canonical_id.clone()).unwrap_or_else(|| g.crates.join(", "));
                                (a, b)
                            }
                            None => (g.group_id.clone(), g.crates.join(", ")),
                        };
                        if out
                            .dismissed
                            .insert(
                                g.group_id.clone(),
                                Dismissal {
                                    id: g.group_id.clone(),
                                    a: a_desc,
                                    b: b_desc,
                                    reason: reason.to_owned(),
                                },
                            )
                            .is_none()
                        {
                            added += 1;
                        }
                        continue;
                    }
                    for p in &g.pairs {
                        let (a_id, b_id) = if out.items[p.a].canonical_id <= out.items[p.b].canonical_id {
                            (out.items[p.a].canonical_id.clone(), out.items[p.b].canonical_id.clone())
                        } else {
                            (out.items[p.b].canonical_id.clone(), out.items[p.a].canonical_id.clone())
                        };
                        if out
                            .dismissed
                            .insert(
                                p.pair_id.clone(),
                                Dismissal { id: p.pair_id.clone(), a: a_id, b: b_id, reason: reason.to_owned() },
                            )
                            .is_none()
                        {
                            added += 1;
                        }
                    }
                } else if let Some(p) = out.pairs.iter().find(|p| p.pair_id == *id) {
                    let (a_id, b_id) = if out.items[p.a].canonical_id <= out.items[p.b].canonical_id {
                        (out.items[p.a].canonical_id.clone(), out.items[p.b].canonical_id.clone())
                    } else {
                        (out.items[p.b].canonical_id.clone(), out.items[p.a].canonical_id.clone())
                    };
                    if out
                        .dismissed
                        .insert(
                            p.pair_id.clone(),
                            Dismissal { id: p.pair_id.clone(), a: a_id, b: b_id, reason: reason.to_owned() },
                        )
                        .is_none()
                    {
                        added += 1;
                    }
                } else {
                    fail(SCRIPT, &format!("no group or pair with id {id:?} found in current scan"));
                }
            }
            save_dismissals(&dismiss_path, &out.dismissed);
            println!(
                "dups: dismissed {added} entry/entries across {} id(s) in {} ({} total dismissed)",
                target_ids.len(),
                dismiss_path.display(),
                out.dismissed.len()
            );
        }
        "prune" => {
            let live_pair_ids: HashSet<&str> = out.pairs.iter().map(|p| p.pair_id.as_str()).collect();
            let before = out.dismissed.len();
            let mut removed: Vec<String> = Vec::new();
            out.dismissed.retain(|k, _| {
                if live_pair_ids.contains(k.as_str()) || out.live_group_ids.contains(k.as_str()) {
                    true
                } else {
                    removed.push(k.clone());
                    false
                }
            });
            removed.sort();
            if !removed.is_empty() {
                save_dismissals(&dismiss_path, &out.dismissed);
            }
            println!(
                "dups: pruned {} stale dismissal(s) ({before} -> {})",
                removed.len(),
                out.dismissed.len()
            );
            for id in removed {
                println!("  removed {id}");
            }
        }
        "findings" => {
            let mut findings_list = Vec::new();
            for g in &out.groups {
                for (mi, &m) in g.members.iter().enumerate() {
                    let it = &out.items[m];
                    let line = match (&g.block, mi) {
                        (Some(b), 0) => b.a_start_line,
                        (Some(b), 1) => b.b_start_line,
                        _ => it.start_line,
                    };
                    let extra = match &g.meta {
                        Some(GroupMeta::String(info)) => format!(" matched={:?}", escape_preview(&info.text)),
                        Some(GroupMeta::Const(info)) => format!(" const={}={}", info.kind.as_str(), info.label),
                        Some(GroupMeta::Type(info)) => format!(" fields={}/{}", info.shared_entries.len(), info.total_union),
                        None => String::new(),
                    };
                    findings_list.push(Finding {
                        krate: it.krate.clone(),
                        file: it.path.clone(),
                        line,
                        kind: g.tier.as_str(),
                        detail: Some(format!(
                            "group={} copies={} removable={} score={:.3} {}{}",
                            g.group_id,
                            g.members.len(),
                            g.removable_lines,
                            g.score,
                            it.name,
                            extra,
                        )),
                    });
                }
            }
            let kinds = [
                DupTier::Exact.finding_kind(),
                DupTier::Alpha.finding_kind(),
                DupTier::Near.finding_kind(),
                DupTier::Block.finding_kind(),
                DupTier::Const.finding_kind(),
                DupTier::String.finding_kind(),
                DupTier::Type.finding_kind(),
                DupTier::Semantic.finding_kind(),
            ];
            write_stdout_line(&finding::line(SCRIPT, &kinds, findings_list));
        }
        "write" | "check" => {
            let hits = per_crate_counts(&out.items, &out.groups);
            let total_items: usize = hits.values().map(Vec::len).sum();
            let summary = format!("{total_items} unreviewed duplicate items across {} crates ({} groups)", hits.len(), out.groups.len());
            let policy = Policy {
                list: RATCHET_LIST,
                noun: "duplicate items",
                instead: INSTEAD_MSG,
                rule: RULE_MSG,
                at_zero: &[],
            };
            let run = ratchet::Run {
                script: SCRIPT,
                policy: &policy,
                header: RATCHET_HEADER,
                root: &root,
                write: args.command == "write",
                base: args.base.as_deref(),
                summary: &summary,
            };
            // The base's count: the same scan of a checkout at `at`, with that checkout's
            // dismissals, so a file moved whole between crates is credited (`ratchet::Moves`).
            ratchet::write_or_check(&run, &hits, |h| format!("{}:{} ({})", h.path, h.line, h.what), |at| {
                let base_out = run_pipeline(&args, at);
                per_crate_counts(&base_out.items, &base_out.groups)
            });
        }
        other => fail(SCRIPT, &format!("unexpected command {other:?}")),
    }
}

/// Self-test covering exact clones, local-α clones, diverged near-duplicates,
/// negative control (same syntax over different domain types must NOT match),
/// sub-function block clones, and dismiss/prune/undismiss workflow.
fn selftest() {
    let tmp = TempDir::new("dups-selftest").expect("tempdir");
    let root = tmp.path();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/alpha\", \"crates/beta\"]\n",
    )
    .unwrap();
    fs::create_dir_all(root.join("crates/alpha/src")).unwrap();
    fs::create_dir_all(root.join("crates/beta/src")).unwrap();
    fs::write(root.join("crates/alpha/Cargo.toml"), "[package]\nname = \"alpha\"\n").unwrap();
    fs::write(root.join("crates/beta/Cargo.toml"), "[package]\nname = \"beta\"\n").unwrap();

    // 1. Exact duplicate across crates (only function name + comment + pub differ)
    // 2. Local-α duplicate (local variables renamed, types/methods kept)
    // 3. Near duplicate (1 extra check + slightly different error message)
    // 4. Negative control: same Rust control-flow skeleton, totally different domain types/methods (MUST NOT MATCH!)
    // 5. Sub-function block clone inside two otherwise different functions
    fs::write(
        root.join("crates/alpha/src/lib.rs"),
        r#"
// Exact copy A
pub fn parse_header_a(bytes: &[u8], limit: usize) -> Option<(u32, u32, usize)> {
    if bytes.len() < 12 || limit == 0 {
        return None;
    }
    let magic = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    let version = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
    let payload = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize;
    if magic != 0x424c5a31 || payload > limit {
        return None;
    }
    Some((magic, version, payload))
}

// Local-alpha copy A
pub fn score_buckets_a(buckets: &[u64], cap: u64) -> u64 {
    let mut acc = 0u64;
    let mut seen = 0u64;
    for entry in buckets {
        let clamped = (*entry).min(cap);
        if clamped > 16 {
            acc = acc.saturating_add(clamped * 3);
            seen += 1;
        }
    }
    if seen == 0 { 0 } else { acc / seen }
}

// Near duplicate A
pub fn verify_pack_a(entries: &[(&str, u64)], max_total: u64) -> Result<u64, &'static str> {
    let mut sum = 0u64;
    for (name, size) in entries {
        if name.is_empty() {
            return Err("empty entry name");
        }
        if name.contains("..") {
            return Err("path escape");
        }
        sum = sum.checked_add(*size).ok_or("overflow")?;
        if sum > max_total {
            return Err("pack too large");
        }
    }
    Ok(sum)
}

// Negative control A: network socket dispatch
pub fn handle_socket_frame(sock: &mut TcpStream, ring: &mut RingBuf, peer: PeerId) -> IoStatus {
    let mut frames = 0usize;
    while let Some(pkt) = ring.pop_inbound(peer) {
        if pkt.checksum_mismatch() {
            sock.record_corrupt_packet(peer);
            return IoStatus::Reset;
        }
        sock.enqueue_outbound(pkt.ack_seq());
        frames += 1;
    }
    IoStatus::Drained(frames)
}

// Function with a duplicated inner block A
pub fn big_pipeline_a(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len());
    out.push(0xAA);
    // Shared block start
    let mut checksum = 0x811c9dc5u32;
    let mut run_len = 0usize;
    for &byte in input {
        checksum ^= u32::from(byte);
        checksum = checksum.wrapping_mul(0x01000193);
        if byte == b'\n' || byte == b'\r' {
            if run_len > 4 {
                out.push((checksum & 0xff) as u8);
            }
            run_len = 0;
        } else {
            out.push(byte ^ 0x55);
            run_len += 1;
        }
    }
    out.extend_from_slice(&checksum.to_le_bytes());
    // Shared block end
    out.push(0xFF);
    out
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("crates/beta/src/lib.rs"),
        r#"
// Exact copy B (different visibility, comment, name)
fn parse_header_b(bytes: &[u8], limit: usize) -> Option<(u32, u32, usize)> {
    if bytes.len() < 12 || limit == 0 {
        return None;
    }
    let magic = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    let version = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
    let payload = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize;
    if magic != 0x424c5a31 || payload > limit {
        return None;
    }
    Some((magic, version, payload))
}

// Local-alpha copy B (locals renamed: buckets->slots, cap->max_val, acc->total, seen->count, entry->val, clamped->v)
pub fn score_buckets_b(slots: &[u64], max_val: u64) -> u64 {
    let mut total = 0u64;
    let mut count = 0u64;
    for val in slots {
        let v = (*val).min(max_val);
        if v > 16 {
            total = total.saturating_add(v * 3);
            count += 1;
        }
    }
    if count == 0 { 0 } else { total / count }
}

// Near duplicate B (one extra check added)
pub fn verify_pack_b(entries: &[(&str, u64)], max_total: u64) -> Result<u64, &'static str> {
    let mut sum = 0u64;
    for (name, size) in entries {
        if name.is_empty() {
            return Err("empty entry name");
        }
        if name.contains("..") || name.starts_with('/') {
            return Err("path escape");
        }
        sum = sum.checked_add(*size).ok_or("overflow")?;
        if sum > max_total {
            return Err("pack too large");
        }
    }
    Ok(sum)
}

// Negative control B: same loop/if/return skeleton, completely different domain (shader layout)
pub fn bind_shader_uniform(pipe: &mut RenderPass, pool: &mut DescriptorPool, stage: StageId) -> DrawState {
    let mut binds = 0usize;
    while let Some(desc) = pool.next_binding(stage) {
        if desc.layout_incompatible() {
            pipe.mark_pipeline_invalid(stage);
            return DrawState::Aborted;
        }
        pipe.attach_descriptor(desc.slot_index());
        binds += 1;
    }
    DrawState::Bound(binds)
}

// Function with duplicated inner block B (completely different header/footer!)
pub fn unrelated_compressor_b(raw: &[u8], tag: u8) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..8 {
        out.push(tag.wrapping_add(i));
    }
    let header_len = out.len();
    if header_len == 0 {
        return out;
    }
    // Shared block start (with renamed local `raw` -> `input`? No, different name `raw`!)
    let mut checksum = 0x811c9dc5u32;
    let mut run_len = 0usize;
    for &byte in raw {
        checksum ^= u32::from(byte);
        checksum = checksum.wrapping_mul(0x01000193);
        if byte == b'\n' || byte == b'\r' {
            if run_len > 4 {
                out.push((checksum & 0xff) as u8);
            }
            run_len = 0;
        } else {
            out.push(byte ^ 0x55);
            run_len += 1;
        }
    }
    out.extend_from_slice(&checksum.to_le_bytes());
    // Shared block end
    out.reverse();
    out.truncate(header_len + 64);
    out
}
"#,
    )
    .unwrap();

    let base_args = |command: &str| Args {
        command: command.to_owned(),
        root: root.to_string_lossy().into_owned(),
        base: None,
        dirs: vec!["crates".to_owned()],
        krate: None,
        skip: Vec::new(),
        include_examples: true,
        skip_generated: true,
        cross_crate_only: false,
        kinds: vec!["exact".to_owned(), "alpha".to_owned(), "near".to_owned(), "block".to_owned()],
        item_kinds: vec!["fn".to_owned(), "macro".to_owned()],
        min_lines: 6,
        min_tokens: 30,
        threshold: 0.78,
        ident_threshold: 0.40,
        block_tokens: 55,
        block_min_lines: 10,
        include_test_strings: false,
        min_string_len: 10,
        min_string_files: 3,
        min_substring_len: 8,
        min_substring_files: 3,
        type_min_fields: 3,
        type_threshold: 0.80,
        top: 30,
        format: "table".to_owned(),
        html_out: None,
        id: None,
        ids: Vec::new(),
        reason: None,
        include_dismissed: false,
        dismissals: DEFAULT_DISMISSALS.to_owned(),
        embed_url: None,
        embed_model: None,
        embed_mode: "raw".to_owned(),
        embed_threshold: 0.92,
        embed_cache: "target/dups/embed-cache.bin".to_owned(),
    };

    let pipe = run_pipeline(&base_args("scan"), root);
    let has_tier = |tier: DupTier, name_a: &str, name_b: &str| {
        pipe.groups.iter().any(|g| {
            g.tier == tier
                && g.members.iter().any(|&m| pipe.items[m].name == name_a)
                && g.members.iter().any(|&m| pipe.items[m].name == name_b)
        })
    };
    assert!(has_tier(DupTier::Exact, "parse_header_a", "parse_header_b"), "missed exact clone");
    assert!(has_tier(DupTier::Alpha, "score_buckets_a", "score_buckets_b"), "missed local-alpha clone");
    assert!(has_tier(DupTier::Near, "verify_pack_a", "verify_pack_b"), "missed near duplicate");
    assert!(has_tier(DupTier::Block, "big_pipeline_a", "unrelated_compressor_b"), "missed block clone");

    // Negative control MUST NOT match!
    let false_pos = pipe.pairs.iter().any(|p| {
        let (na, nb) = (pipe.items[p.a].name.as_str(), pipe.items[p.b].name.as_str());
        (na == "handle_socket_frame" && nb == "bind_shader_uniform")
            || (na == "bind_shader_uniform" && nb == "handle_socket_frame")
    });
    assert!(!false_pos, "negative control falsely matched: unrelated domain functions collided!");

    // Test dismiss -> disappears from scan -> prune keeps live -> undismiss restores it.
    let near_group = pipe.groups.iter().find(|g| g.tier == DupTier::Near).unwrap();
    let target_group = near_group.group_id.clone();
    let target_pair = near_group.pairs[0].pair_id.clone();
    let mut dismiss_args = base_args("dismiss");
    dismiss_args.id = Some(target_group.clone());
    dismiss_args.reason = Some("selftest dismissal".to_owned());
    cmd_main(dismiss_args);

    let after = run_pipeline(&base_args("scan"), root);
    assert_eq!(after.dismissed.len(), 1, "expected 1 dismissal saved");
    assert!(
        !after.groups.iter().any(|g| g.group_id == target_group),
        "dismissed group still appeared in scan!"
    );

    // Prune should keep the live dismissal.
    cmd_main(base_args("prune"));
    let dismissed_after_prune = load_dismissals(&root.join(DEFAULT_DISMISSALS));
    assert_eq!(dismissed_after_prune.len(), 1, "prune dropped a still-live dismissal");

    // Undismiss restores it.
    let mut undismiss_args = base_args("undismiss");
    undismiss_args.id = Some(target_pair);
    cmd_main(undismiss_args);
    let restored = run_pipeline(&base_args("scan"), root);
    assert_eq!(restored.dismissed.len(), 0, "expected 0 dismissals after undismiss");
    assert!(
        restored.groups.iter().any(|g| g.group_id == target_group),
        "undismissed group did not reappear in scan!"
    );

    // Verify `skip_generated` skips `generated.rs` (and includes it when false).
    let gen_fn = r#"
pub fn generated_table_lookup(key: u32, salt: u32) -> Option<u32> {
    if key == 0 || salt == 0 {
        return None;
    }
    let mixed = key.wrapping_mul(0x9e37_79b1) ^ salt.rotate_left(7);
    let slot = mixed & 0x0fff;
    if slot < 16 {
        return None;
    }
    Some(slot ^ 0x5a5a)
}
"#;
    fs::write(root.join("crates/alpha/src/generated.rs"), gen_fn).unwrap();
    fs::write(root.join("crates/beta/src/generated.rs"), gen_fn).unwrap();
    let skip_out = run_pipeline(&base_args("scan"), root);
    assert!(
        !skip_out.items.iter().any(|it| it.name == "generated_table_lookup"),
        "generated.rs should be skipped when skip_generated is true"
    );
    let mut include_gen = base_args("scan");
    include_gen.skip_generated = false;
    let keep_out = run_pipeline(&include_gen, root);
    assert!(
        keep_out.groups.iter().any(|g| {
            g.tier == DupTier::Exact
                && g.members.iter().filter(|&&m| keep_out.items[m].name == "generated_table_lookup").count() == 2
        }),
        "generated.rs should be scanned when skip_generated is false"
    );

    // The bytes `scan` json prints, of one block group: the compact form, floats rounded to
    // thousandths as they were.
    let item = |krate: &str, line: usize| Item {
        krate: krate.to_owned(),
        path: format!("crates/{krate}/src/lib.rs"),
        kind: ItemKind::Fn,
        name: "f".to_owned(),
        canonical_id: format!("{krate}::f"),
        start_line: line,
        end_line: line + 9,
        start_byte: 0,
        end_byte: 0,
        raw_ids: Vec::new(),
        alpha_ids: Vec::new(),
        block_ids: Vec::new(),
        alpha_lines: Vec::new(),
        domain_ids: Vec::new(),
        raw_hash: [0; 32],
        alpha_hash: [0; 32],
        shingles: Vec::new(),
        diversity: 1.0,
    };
    let span = BlockSpan { a_start_line: 2, a_end_line: 6, b_start_line: 12, b_end_line: 16, tokens: 40 };
    let pair = |ident_sim: f64| MatchPair {
        pair_id: "p1".to_owned(),
        tier: DupTier::Block,
        a: 0,
        b: 1,
        score: 0.9,
        ident_sim,
        block: Some(span.clone()),
    };
    let group = DupGroup {
        group_id: "g1".to_owned(),
        tier: DupTier::Block,
        members: vec![0, 1],
        pairs: vec![pair(0.8), pair(0.9)],
        crates: vec!["alpha".to_owned(), "beta".to_owned()],
        score: 0.912_345,
        removable_lines: 5,
        block: Some(span.clone()),
        meta: None,
    };
    let printed = json::to_string(&scan_json(&[item("alpha", 1), item("beta", 11)], &[group], 3));
    let want = "{\"schema\":\"blaze-dups/1\",\"items_scanned\":2,\"groups_count\":1,\"removable_lines\":5,\"dismissed_pairs\":3,\
                \"groups\":[{\"id\":\"g1\",\"tier\":\"block\",\"score\":0.912,\"removable_lines\":5,\"cross_crate\":true,\
                \"crates\":[\"alpha\",\"beta\"],\"members\":[{\"canonical_id\":\"alpha::f\",\"crate\":\"alpha\",\
                \"path\":\"crates/alpha/src/lib.rs\",\"start_line\":2,\"end_line\":6,\"kind\":\"fn\",\"name\":\"f\"},\
                {\"canonical_id\":\"beta::f\",\"crate\":\"beta\",\"path\":\"crates/beta/src/lib.rs\",\"start_line\":12,\
                \"end_line\":16,\"kind\":\"fn\",\"name\":\"f\"}],\"pair_ids\":[\"p1\",\"p1\"],\"ident_sim\":0.85,\
                \"block_tokens\":40}]}";
    assert_eq!(printed, want, "the bytes of `scan` json");

    // The bytes of dups-not.json, and they read back; a key the file does not have, or one
    // given twice, is refused by name.
    let one = Dismissal { id: "d1".to_owned(), a: "alpha::f".to_owned(), b: "beta::f".to_owned(), reason: "a \"test\"".to_owned() };
    let dismissed = HashMap::from([(one.id.clone(), one.clone())]);
    let text = dismissals_text(&dismissed);
    let want = "{\n  \"schema\": \"blaze-dups-not/1\",\n  \"dismissed\": [\n    {\n      \"id\": \"d1\",\n      \
                \"a\": \"alpha::f\",\n      \"b\": \"beta::f\",\n      \"reason\": \"a \\\"test\\\"\"\n    }\n  ]\n}\n";
    assert_eq!(text, want, "the bytes of dups-not.json");
    assert_eq!(parse_dismissals(&text), Ok(dismissed), "dups-not.json reads back as written");
    let extra = text.replace("\"reason\":", "\"why\": \"x\",\n      \"reason\":");
    assert_eq!(
        parse_dismissals(&extra),
        Err(DismissalsError::Unknown { at: "dismissed[0]".to_owned(), key: "why".to_owned() }),
        "a row's unknown key"
    );
    let twice = text.replace("\"id\": \"d1\",", "\"id\": \"d1\", \"id\": \"d2\",");
    assert!(matches!(parse_dismissals(&twice), Err(DismissalsError::NotJson(_))), "a key twice is refused");

    // An unknown input field is refused, naming it.
    let refused = input::read(r#"{"command": "scan", "colour": 1}"#).and_then(|it| input::of::<Args>(&it, "")).err().map(|it| it.0);
    assert!(
        refused.as_deref().is_some_and(|it| it.starts_with("no field colour (the fields are ")),
        "an unknown field: {refused:?}"
    );

    // Run comprehensive self-tests for `string`, `const`, `type`, `summary`, dismissals, and ratchet `check`.
    selftest_new_tiers();

    println!(
        "dups selftest: ok (exact, alpha, near, block, string, substring, const, drift, type, summary, dismiss, prune, undismiss, ratchet check, skip_generated verified)"
    );
}

/// Self-test covering `string` (exact literals + maximal shared structural substrings + attribute/format/test filtering),
/// `const` (duplicate values + cross-crate name drift + trivial scalar exclusion), `type` (struct + enum overlap),
/// group dismissals (`str:`, `const:`, `type:`), `summary` dashboard, and ratchet `check` regression failure.
fn selftest_new_tiers() {
    let tmp = TempDir::new("dups-selftest-tiers").expect("tempdir");
    let root = tmp.path();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/alpha\", \"crates/beta\", \"crates/gamma\"]\n",
    )
    .unwrap();
    fs::create_dir_all(root.join("crates/alpha/src")).unwrap();
    fs::create_dir_all(root.join("crates/beta/src")).unwrap();
    fs::create_dir_all(root.join("crates/gamma/src")).unwrap();
    fs::create_dir_all(root.join("tools/ratchets")).unwrap();
    fs::write(root.join("crates/alpha/Cargo.toml"), "[package]\nname = \"alpha\"\n").unwrap();
    fs::write(root.join("crates/beta/Cargo.toml"), "[package]\nname = \"beta\"\n").unwrap();
    fs::write(root.join("crates/gamma/Cargo.toml"), "[package]\nname = \"gamma\"\n").unwrap();

    fs::write(
        root.join("crates/alpha/src/lib.rs"),
        r#"
/// doc/shared/prefix/must_not_flag
#[doc = "doc/attr/prefix/must_not_flag"]
#[expect(dead_code, reason = "reason/attr/prefix/must_not_flag")]
pub const TOOLCHAIN_DIR: &str = ".acme/v2/toolchain";
pub const WIRE_MAGIC_A: &[u8; 4] = b"BZR1";
pub const FRAME_CAP_A: usize = 65_536;
pub const SMALL_SCALAR_A: usize = 1;
pub const MAX_RING_SLOTS: usize = 4096;

pub struct BuiltFor {
    pub arch: u32,
    pub os: u32,
    pub abi: u32,
    pub env: u32,
}

pub enum WireOpcode {
    Ping,
    Pong,
    Push(u64),
    Pull(u64),
}

pub fn endpoint_a(v: u32) -> (&'static str, &'static str, String) {
    let _fmt1 = format!("{:?}", v);
    let _fmt2 = format!("{}: {}", v, v);
    ("https://blaze-releases.ix.dev/v1/manifest.json", ".acme/v2/store", _fmt1)
}

#[cfg(test)]
mod tests {
    pub const TEST_ONLY_A: &str = "test/only/fixture/root_alpha";
    pub const TEST_ONLY_B: &str = "test/only/fixture/root_beta";
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("crates/beta/src/lib.rs"),
        r#"
/// doc/shared/prefix/must_not_flag
#[doc = "doc/attr/prefix/must_not_flag"]
#[expect(dead_code, reason = "reason/attr/prefix/must_not_flag")]
pub const WIRE_MAGIC_B: &[u8; 4] = b"BZR1";
pub const FRAME_CAP_B: usize = 65_536;
pub const SMALL_SCALAR_B: usize = 1;
pub const MAX_RING_SLOTS: usize = 8192;

struct BuiltForCopy {
    arch: u32,
    os: u32,
    abi: u32,
    env: u32,
}

pub enum WireOpcodeV2 {
    Ping,
    Pong,
    Push(u64),
    Pull(u64),
    Reset,
}

pub fn endpoint_b(v: u32) -> (&'static str, &'static str, String) {
    let _fmt1 = format!("{:?}", v);
    let _fmt2 = format!("{}: {}", v, v);
    ("https://blaze-releases.ix.dev/v1/manifest.json", ".acme/v2/sources", _fmt1)
}

#[cfg(test)]
mod tests {
    pub const TEST_ONLY_C: &str = "test/only/fixture/root_gamma";
    pub const TEST_ONLY_D: &str = "test/only/fixture/root_delta";
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("crates/gamma/src/lib.rs"),
        r#"
/// doc/shared/prefix/must_not_flag
#[doc = "doc/attr/prefix/must_not_flag"]
#[expect(dead_code, reason = "reason/attr/prefix/must_not_flag")]
pub fn profile_path(v: u32) -> (&'static str, String) {
    let _fmt1 = format!("{:?}", v);
    let _fmt2 = format!("{}: {}", v, v);
    (".acme/v2/profile.txt", _fmt1)
}
"#,
    )
    .unwrap();

    let make_args = |command: &str| Args {
        command: command.to_owned(),
        root: root.to_string_lossy().into_owned(),
        base: None,
        dirs: vec!["crates".to_owned()],
        krate: None,
        skip: Vec::new(),
        include_examples: true,
        skip_generated: true,
        cross_crate_only: false,
        kinds: ALL_DEFAULT_TIERS.iter().map(|s| (*s).to_owned()).collect(),
        item_kinds: vec!["fn".to_owned(), "macro".to_owned()],
        min_lines: 8,
        min_tokens: 45,
        threshold: 0.78,
        ident_threshold: 0.40,
        block_tokens: 60,
        block_min_lines: 12,
        include_test_strings: false,
        min_string_len: 10,
        min_string_files: 3,
        min_substring_len: 8,
        min_substring_files: 3,
        type_min_fields: 3,
        type_threshold: 0.80,
        top: 30,
        format: "table".to_owned(),
        html_out: None,
        id: None,
        ids: Vec::new(),
        reason: None,
        include_dismissed: false,
        dismissals: DEFAULT_DISMISSALS.to_owned(),
        embed_url: None,
        embed_model: None,
        embed_mode: "raw".to_owned(),
        embed_threshold: 0.96,
        embed_cache: "target/dups/embed-cache.bin".to_owned(),
    };

    let out = run_pipeline(&make_args("scan"), root);

    // 1. Exact repeated string literal across 2 crates.
    let exact_str = out.groups.iter().find(|g| {
        g.tier == DupTier::String
            && matches!(
                &g.meta,
                Some(GroupMeta::String(info))
                    if info.kind == StringDupKind::ExactLiteral
                        && info.text == "https://blaze-releases.ix.dev/v1/manifest.json"
            )
    });
    assert!(exact_str.is_some(), "missed exact repeated string literal across crates");
    assert!(exact_str.unwrap().group_id.starts_with("str:"), "expected str: group id prefix");

    // 2. Maximal shared structural substring `.blaze/v2/` across 4 different literals, WITHOUT noisy fragments.
    let shared_subs: Vec<&StringGroupInfo> = out
        .groups
        .iter()
        .filter_map(|g| match &g.meta {
            Some(GroupMeta::String(info)) if info.kind == StringDupKind::SharedSubstring => Some(info),
            _ => None,
        })
        .collect();
    let blaze_root = shared_subs.iter().find(|info| info.text == ".acme/v2/");
    assert!(blaze_root.is_some(), "missed maximal shared structural substring `.acme/v2/`: got {shared_subs:?}");
    assert_eq!(blaze_root.unwrap().distinct_literals, 4, "expected 4 distinct literals under `.acme/v2/`");
    assert!(
        !shared_subs.iter().any(|info| {
            info.text == "acme/v2/"
                || info.text == ".acme/v2/s"
                || (info.text != ".acme/v2/" && info.text.contains("cme/v2"))
        }),
        "noisy jagged or subsumed fragment emitted: {shared_subs:?}"
    );

    // 3. Doc comments, attributes (`#[doc = ...]`, `#[expect(..., reason = ...)]`), format strings, and test strings NOT flagged.
    for g in &out.groups {
        if let Some(GroupMeta::String(info)) = &g.meta {
            assert!(!info.text.contains("doc/shared/prefix"), "doc comment falsely flagged: {}", info.text);
            assert!(!info.text.contains("doc/attr/prefix"), "#[doc] attribute falsely flagged: {}", info.text);
            assert!(!info.text.contains("reason/attr/prefix"), "#[expect] reason falsely flagged: {}", info.text);
            assert!(!info.text.contains("{:?}"), "format string falsely flagged: {}", info.text);
            assert!(!info.text.contains("test/only/fixture"), "test string falsely flagged by default: {}", info.text);
        }
    }

    // 4. Duplicate const byte-array, numeric constant >= 1024, and cross-crate constant name drift (and trivial scalar ignored).
    let has_const_val = |needle: &str| {
        out.groups.iter().any(|g| {
            g.tier == DupTier::Const
                && g.group_id.starts_with("const:")
                && matches!(&g.meta, Some(GroupMeta::Const(info)) if info.kind == ConstDupKind::DuplicateValue && info.label.contains(needle))
        })
    };
    assert!(has_const_val("BZR1"), "missed duplicate byte-string magic const");
    assert!(has_const_val("65_536"), "missed duplicate numeric const >= 1024");
    assert!(!has_const_val("= 1") && !out.groups.iter().any(|g| {
        matches!(&g.meta, Some(GroupMeta::Const(info)) if info.kind == ConstDupKind::DuplicateValue && info.label == "1")
    }), "trivial scalar const `1` should not be flagged");
    let drift = out.groups.iter().find(|g| {
        g.tier == DupTier::Const
            && matches!(&g.meta, Some(GroupMeta::Const(info)) if info.kind == ConstDupKind::NameDrift && info.label == "MAX_RING_SLOTS")
    });
    assert!(drift.is_some(), "missed cross-crate constant name drift on MAX_RING_SLOTS");

    // 5. Duplicate struct & high-overlap enum caught by `type` tier.
    let has_type_pair = |a: &str, b: &str| {
        out.groups.iter().any(|g| {
            g.tier == DupTier::Type
                && g.group_id.starts_with("type:")
                && g.members.iter().any(|&m| out.items[m].name == a)
                && g.members.iter().any(|&m| out.items[m].name == b)
        })
    };
    assert!(has_type_pair("BuiltFor", "BuiltForCopy"), "missed duplicate struct in `type` tier");
    assert!(has_type_pair("WireOpcode", "WireOpcodeV2"), "missed high-overlap enum in `type` tier");

    // 6. Dismissing `string`, `const`, and `type` groups persists, hides them, survives `prune`, and `undismiss` restores them.
    let str_id = out
        .groups
        .iter()
        .find(|g| matches!(&g.meta, Some(GroupMeta::String(info)) if info.text == ".acme/v2/"))
        .unwrap()
        .group_id
        .clone();
    let const_id = out
        .groups
        .iter()
        .find(|g| matches!(&g.meta, Some(GroupMeta::Const(info)) if info.label.contains("BZR1")))
        .unwrap()
        .group_id
        .clone();
    let type_id = out
        .groups
        .iter()
        .find(|g| g.tier == DupTier::Type && g.members.iter().any(|&m| out.items[m].name == "BuiltFor"))
        .unwrap()
        .group_id
        .clone();

    let mut d_args = make_args("dismiss");
    d_args.ids = vec![str_id.clone(), const_id.clone(), type_id.clone()];
    d_args.reason = Some("selftest group dismissal".to_owned());
    cmd_main(d_args);

    let after_dismiss = run_pipeline(&make_args("scan"), root);
    assert_eq!(after_dismiss.dismissed.len(), 3, "expected 3 group dismissals saved");
    for id in [&str_id, &const_id, &type_id] {
        assert!(!after_dismiss.groups.iter().any(|g| g.group_id == *id), "dismissed group {id} still appeared");
    }

    // Prune keeps live `str:`, `const:`, `type:` dismissals.
    cmd_main(make_args("prune"));
    assert_eq!(load_dismissals(&root.join(DEFAULT_DISMISSALS)).len(), 3, "prune dropped live group dismissals");

    // Undismiss restores all 3.
    let mut u_args = make_args("undismiss");
    u_args.ids = vec![str_id.clone(), const_id.clone(), type_id.clone()];
    cmd_main(u_args);
    let after_undismiss = run_pipeline(&make_args("scan"), root);
    assert_eq!(after_undismiss.dismissed.len(), 0);
    for id in [&str_id, &const_id, &type_id] {
        assert!(after_undismiss.groups.iter().any(|g| g.group_id == *id), "undismissed group {id} did not return");
    }

    // 7. `summary` dashboard formatting + ratchet `check` failing on a newly introduced shared-substring duplicate.
    let dash = format_summary_dashboard(&after_undismiss);
    assert!(dash.contains("By tier:") && dash.contains("string") && dash.contains("const") && dash.contains("type"), "summary missing tier rows: {dash}");
    assert!(dash.contains("Top 10 crates by duplication:"), "summary missing crate leaderboard: {dash}");
    let sjson = json::to_string(&summary_json(&after_undismiss));
    assert!(sjson.contains("\"by_tier\"") && sjson.contains("\"top_crates\""), "summary json malformed: {sjson}");

    // Write ratchet baseline and verify clean pass.
    cmd_main(make_args("write"));
    let clean_problems = check_ratchet_problems(root, &after_undismiss.items, &after_undismiss.groups).expect("read ratchet");
    assert!(clean_problems.is_empty(), "expected clean ratchet right after write, got: {clean_problems:?}");

    // Introduce a new shared structural substring across crates and confirm ratchet check fails!
    let mut alpha_src = fs::read_to_string(root.join("crates/alpha/src/lib.rs")).unwrap();
    alpha_src.push_str("\npub fn reg_a() -> (&'static str, &'static str) { (\"https://new-regression.ix.dev/one\", \"https://new-regression.ix.dev/two\") }\n");
    fs::write(root.join("crates/alpha/src/lib.rs"), alpha_src).unwrap();

    let mut beta_src = fs::read_to_string(root.join("crates/beta/src/lib.rs")).unwrap();
    beta_src.push_str("\npub fn reg_b() -> &'static str { \"https://new-regression.ix.dev/three\" }\n");
    fs::write(root.join("crates/beta/src/lib.rs"), beta_src).unwrap();

    let mut gamma_src = fs::read_to_string(root.join("crates/gamma/src/lib.rs")).unwrap();
    gamma_src.push_str("\npub fn reg_c() -> &'static str { \"https://new-regression.ix.dev/four\" }\n");
    fs::write(root.join("crates/gamma/src/lib.rs"), gamma_src).unwrap();

    let regressed = run_pipeline(&make_args("scan"), root);
    let problems = check_ratchet_problems(root, &regressed.items, &regressed.groups).expect("read ratchet");
    assert!(
        !problems.is_empty() && problems.iter().any(|p| p.contains("over")),
        "expected ratchet check to fail after adding new shared-substring duplicate, got: {problems:?}"
    );

    // 8. Verify `include_test_strings: true` catches shared test-fixture substrings and JSON `tier` shorthand parses cleanly.
    let mut with_tests = make_args("scan");
    with_tests.include_test_strings = true;
    with_tests.kinds = vec!["string".to_owned()];
    let test_out = run_pipeline(&with_tests, root);
    assert!(
        test_out.groups.iter().any(|g| {
            matches!(&g.meta, Some(GroupMeta::String(info)) if info.text == "test/only/fixture/root_")
        }),
        "expected include_test_strings=true to catch `test/only/fixture/root_`"
    );

    let parsed_tier = input::read(r#"{"command": "summary", "tier": "string"}"#)
        .and_then(|v| input::of::<Args>(&v, ""))
        .expect("tier shorthand should parse");
    assert_eq!(parsed_tier.command, "summary");
    assert_eq!(parsed_tier.kinds, vec!["string".to_owned()]);

    // 9. Verify `vocab-write` / `vocab-check` tracks cross-crate env vars, target triples, and `--flag-name`.
    assert_eq!(classify_vocab_literal("BLAZE_HOME"), Some("env"));
    assert_eq!(classify_vocab_literal("CARGO_MANIFEST_DIR"), Some("env"));
    assert_eq!(classify_vocab_literal("aarch64-apple-darwin"), Some("triple"));
    assert_eq!(classify_vocab_literal("x86_64-unknown-linux-gnu"), Some("triple"));
    assert_eq!(classify_vocab_literal("--emit-mir"), Some("flag"));
    assert_eq!(classify_vocab_literal("--"), None);
    assert_eq!(classify_vocab_literal("plain-kebab"), None);

    cmd_main(make_args("vocab-write"));
    cmd_main(make_args("vocab-check"));
    let (groups0, hits0) = vocab_per_crate_hits(&make_args("vocab-check"), root);
    let mut a2 = fs::read_to_string(root.join("crates/alpha/src/lib.rs")).unwrap();
    a2.push_str("\npub fn vocab_a() -> (&'static str, &'static str, &'static str) { (\"BLAZE_DEMO_VAR\", \"aarch64-apple-darwin\", \"--demo-flag\") }\n");
    fs::write(root.join("crates/alpha/src/lib.rs"), a2).unwrap();
    let mut b2 = fs::read_to_string(root.join("crates/beta/src/lib.rs")).unwrap();
    b2.push_str("\npub fn vocab_b() -> (&'static str, &'static str, &'static str) { (\"BLAZE_DEMO_VAR\", \"aarch64-apple-darwin\", \"--demo-flag\") }\n");
    fs::write(root.join("crates/beta/src/lib.rs"), b2).unwrap();
    let (groups1, hits1) = vocab_per_crate_hits(&make_args("vocab-check"), root);
    assert_eq!(groups1, groups0 + 3, "expected 3 new cross-crate vocab duplicate groups");
    assert!(hits1.get("alpha").map_or(0, Vec::len) > hits0.get("alpha").map_or(0, Vec::len));
}

pub(crate) fn run_cli(args: &[String]) {
    let mut argv = args.iter();
    let Some(first) = argv.next() else {
        eprintln!("{DOC}");
        fail(SCRIPT, "expected one JSON argument or `selftest`");
    };
    if argv.next().is_some() {
        eprintln!("{DOC}");
        fail(SCRIPT, "takes one argument: a JSON object (inline, path, or `-`) or `selftest`");
    }
    if first == "selftest" {
        selftest();
        return;
    }
    if first == "-h" || first == "--help" || first == "help" {
        println!("{DOC}");
        return;
    }
    let args: Args = input::parse(first, SCRIPT);
    cmd_main(args);
}

#[allow(dead_code, reason = "entry point when built standalone; unused when included in blaze-scripts")]
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    run_cli(&args);
}
