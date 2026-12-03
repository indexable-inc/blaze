---
status: current
summary: Generic, multi-signal, cross-script search engine (`crates/blaze-search`, re-exported as `bstd::search::engine`) fusing BM25F, multi-branch cross-language LLM RRF, sparse PageRank / Personalized PageRank, exponentially decayed behavioral frecency & dwell time, live Navboost voting (`BSG1` BLAKE3 ledger), and LLM-first `blaze-tab` / JSON / `--explain` output.
date: 2026-12-03
---
# Generic Multi-Signal Cross-Script Search Engine (`blaze-search`)

## Goal

Provide Blaze and every application built on `bstd` with a single, pure `#![no_std]`,
`#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, explicit-allocator search engine
(`crates/blaze-search`, exposed at `bstd::search::engine`) that works over **any** entity
domain (files, directories, code symbols, chat messages, emails, notes, web pages, agent
memories, and arbitrary records) with zero third-party dependencies and zero mandatory
embedding models.

## Why 5 Signals Beat Static Embeddings on Real Work

Static dense embeddings fail silently on the exact inputs developers and agents search most:
brand-new identifiers, out-of-vocabulary protocol/project names, exact error codes, freshly
renamed files, and rapidly shifting team terminology. They also require heavyweight runtime
models, lock the corpus to one embedding version, and cannot explain why a hit ranked #1.

`blaze-search` instead fuses five orthogonal, transparent signals — plus an optional plug-in
external/dense hook for teams that want hybrid vector RRF:

1. **Field-weighted Lexical BM25F + Multi-Branch RRF (`crates/blaze-search/src/engine.rs`):**
   Scores exact and normalized terms across semantic fields (`Title` 4.0, `Symbol` 3.5,
   `Path` 3.0, `Tag` 2.5, `Author` 1.5, `Body` 1.0, `Meta` 0.8), fusing multiple query
   branches via Reciprocal Rank Fusion ($w / (k + \text{rank})$). Instant zero-latency
   recall on brand-new OOV terms.
2. **Graph Authority — Sparse PageRank & Personalized PageRank (`crates/blaze-search/src/graph.rs`):**
   Directed weighted edges (`Import`, `Reference`, `Call`, `Link`, `Reply`, `CoChange`,
   `Parent`, `Mention`) distinguish canonical hubs from isolated duplicates. Bounded
   co-change group ingestion (`MAX_COCHANGE_GROUP = 32`) prevents $O(N^2)$ edge blowup on
   large commits. Seeded Personalized PageRank biases authority toward the user's or LLM's
   active working neighborhood.
3. **Behavioral Frecency & Dwell Time (`crates/blaze-search/src/signals.rs`):**
   Exponential half-life decay ($2^{-\Delta t / \tau}$, deterministic via `crates/blaze-math`)
   over `Edit` (3.0), `Commit` (2.5), `Cite` (2.5), `Open` (1.0), log-bounded `DwellMs`
   (capped at 3.0), `VoteUp` (2.0), `VoteDown` (-2.0), and `Skip` (-0.5).
4. **Live Navboost Query-Document Voting (`crates/blaze-search/src/signals.rs`):**
   Tracks order-independent, normalization-invariant 64-bit `query_signature` buckets
   (so `"instagram story"` and `"Story Instagram!"` share one bucket) and boosts proven
   winners from both `Human` and `Llm` votes/citations while capping magnitude ($\pm 5.0$)
   to preserve lexical relevance.
5. **Recency + Optional External/Dense RRF Hook (`crates/blaze-search/src/engine.rs`):**
   Decayed document freshness plus optional `external_scores` / `external_scorer` hooks so
   dense vector search can be fused via RRF without adding any embedding dependency to `bstd`.

## Cross-Script Normalization & Multi-Branch Cross-Language RRF

`crates/blaze-search/src/normalize.rs` provides zero-allocation streaming tokenization
(`for_each_token`) and text folding (`fold_text_in`):

- **Latin / European / Greek / Cyrillic:** UCD NFD decomposition via `crates/blaze-unicode`
  with combining-mark stripping (`café` ↔ `cafe`, `Ångström` ↔ `angstrom`), fullwidth ASCII
  normalization, ligature folding (`ß` → `ss`, `œ` → `oe`, `æ` → `ae`, `ø` → `o`), and
  lowercase folding (including Greek final sigma `ς` → `σ`).
- **Japanese & Chinese:** Katakana → Hiragana folding (`インスタ` ↔ `いんすた`,
  `ストーリー` ↔ `すとーりー`), curated high-frequency Traditional → Simplified Hanzi
  folding (`數據庫軟件網絡` ↔ `数据库软件网络`), and overlapping CJK/Kana/Hangul character
  bigrams (plus single-char tokens for 1-char runs) so no-space scripts index and match
  cleanly without a morphological analyzer.
- **Identifiers & Paths:** Splits `CamelCase`, acronym boundaries (`parseHTTPServer`),
  `snake_case`, `kebab-case`, and `path/seg` into sub-tokens while also indexing the full
  folded identifier.
- **No Corpus Translation Needed:** An LLM expands a single user intent into parallel
  `QueryBranch`es across languages/scripts (e.g. English + Japanese + Spanish). Each branch
  ranks independently with BM25F and merges via RRF, surfacing cross-language matches in
  their native script alongside `top_scripts` facets.

## `BSG1` Signal Ledger Format

`SignalLedger::encode_bsg1` / `SignalLedger::decode_bsg1` persist behavioral events in a
compact, deterministic binary format:

| Offset | Field | Size | Notes |
|---|---|---|---|
| `0..4` | Magic | 4 B | `b"BSG1"` |
| `4..6` | Version | 2 B | Little-endian `u16` (`1`) |
| `6..8` | Flags | 2 B | Reserved (`0`) |
| `8..12` | Event count | 4 B | Little-endian `u32` |
| `12..12+28*N` | Event records | 28 B × N | `ts_ms: u64`, `doc_id: u32`, `actor: u8`, `event_tag: u8`, `has_sig: u8`, `reserved: u8`, `payload: u32`, `query_sig: u64` (all LE) |
| Tail | Integrity hash | 32 B | `crates/blaze-blake3` digest over all preceding bytes |

Decoding verifies magic, version, exact byte length, and the 32-byte BLAKE3 checksum before
returning any event (`LedgerError::ChecksumMismatch` on any bit flip).

## LLM-First Output & Explainability

Every `SearchHit` carries an exact additive `ScoreBreakdown` (`lexical + rrf +
graph_authority + frecency + navboost_vote + recency + external == total`) and sorted
`matched_terms`. `SearchResponse` renders directly to:

- `blaze_data::Value` (`ToValue`, `crates/blaze-data`) for typed `blaze-repl` / `blaze-shell` pipelines
- `blaze-tab` (`format_tab`, `crates/blaze-tab`) compressing hits into compact union-header tables
- RFC 8259 JSON (`format_json`, `crates/blaze-json`)
- Human/LLM `--explain` text (`format_explain`)
