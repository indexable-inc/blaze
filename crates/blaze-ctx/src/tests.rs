//! Comprehensive unit tests for `blaze-ctx`:
//! - Identifier-aware tokenization (`snake_case`, `CamelCase`, `HTTPServer`, `kebab-case`, `::`)
//! - BM25 + character 3-gram scoring (morphological variants, status freshness, `plan:<phase>`)
//! - 1-hop typed concept graph expansion (`crate` <-> `design doc` <-> fresh KB `applies_to`)
//! - Native KB JSONL ingestion (`facts.jsonl`, `dead_ends.jsonl`, `baselines.jsonl`), SHA-256 anchor
//!   freshness, planted-stale exclusion + `--include-stale`, and budgeted KB surfacing
//! - Dense `EmbeddingStore` cosine similarity, hybrid fusion, and strict error refusal
//! - Token-budget truncation & lossless `blaze-tab` round-trip/formatting
//! - Incremental BLAKE3 cache reuse & deterministic `blaze-cbor` round-trip + schema version refusal

use blaze_own::Alloc;
use blaze_tool_rt::guarded::guard;

use crate::{
    AREA_KB_BUDGET_TOKENS, AREA_KB_MAX_ENTRIES, AreaOpts, CacheError, CrateSnapshot, CrateStatus, CtxIndex,
    DocStatus, EdgeKind, EmbedError, EmbeddingStore, FileSnapshot, HybridWeights, NodeKind, NoteKind, OutputFormat,
    QueryOpts, RepoSnapshot, SCHEMA_VERSION, SearchError, Text, area_report, area_to_value, collect_kb_anchor_paths,
    cosine_similarity, doc_outline, domain_map_to_value, estimate_tokens, extract_trigrams, outline_to_value,
    render_value, search, search_result_to_value, tokenize,
};

const ANCHOR_TY_LIB_HASH: [u8; 32] = [0xab; 32];
const ANCHOR_REFINED_DOC_HASH: [u8; 32] = [0x12; 32];

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn fixture_index<'a>(alloc: Alloc<'a>) -> CtxIndex<'a> {
    let crates = [
        CrateSnapshot {
            dir: "crates/blaze-ty",
            cargo_toml: br#"
[package]
name = "blaze-ty"
description = "Type system, refinement predicates, and terminal persistence types for blaze."

[dependencies]
blaze-data = { workspace = true }
blaze-own = { workspace = true }
"#,
            entry_path: Some("crates/blaze-ty/src/lib.rs"),
            entry_bytes: Some(
                br#"//! Core type representation (docs/plan/design/refined-values.md).
pub struct RefinedType { pub id: u32 }
pub enum PredicateKind { Bounds, NonNull }
pub fn check_refinement_predicate() {}
"#,
            ),
        },
        CrateSnapshot {
            dir: "crates/blaze-data",
            cargo_toml: br#"
[package]
name = "blaze-data"
description = "Format-neutral value and deterministic serialization across CBOR, JSON, TOML, and TAB."

[dependencies]
blaze-own = { workspace = true }
"#,
            entry_path: Some("crates/blaze-data/src/lib.rs"),
            entry_bytes: Some(
                br#"//! One format-neutral value for serialization.
pub enum Value { Null }
pub trait ToValue {}
pub trait FromValue {}
"#,
            ),
        },
        CrateSnapshot {
            dir: "crates/blaze-hvbox",
            cargo_toml: br#"
[package]
name = "blaze-hvbox"
description = "Experimental Hypervisor.framework sandbox for macOS build steps."

[dependencies]
blaze-own = { workspace = true }
"#,
            entry_path: Some("crates/blaze-hvbox/src/lib.rs"),
            entry_bytes: Some(b"//! Experimental macOS hypervisor sandbox.\npub struct VmBox;\n"),
        },
        CrateSnapshot {
            dir: "crates/blaze-parked-old",
            cargo_toml: br#"
[package]
name = "blaze-parked-old"
description = "Old parked legacy crate kept out of workspace."

[dependencies]
"#,
            entry_path: Some("crates/blaze-parked-old/src/lib.rs"),
            entry_bytes: Some(b"//! Old parked crate.\npub fn legacy() {}\n"),
        },
    ];

    let docs = [
        FileSnapshot {
            path: "docs/plan/design/refined-values.md",
            bytes: br#"---
status: plan
phase: partial
unbuilt: [crates/blaze-ty/src/narrow.rs, crates/blaze-ty/src/proof.rs]
summary: "Refinement types, terminal persistence proofs, and deterministic serialization of refined values."
date: 2026-11-25
---
# Refined Values

Refinement predicates live in `crates/blaze-ty` and serialize cleanly with `crates/blaze-data`.

## Terminal Persistence

Persisted refinement proofs survive process restarts via deterministic CBOR records.

```rust
// # This comment inside a code fence is NOT a markdown heading!
fn demo() {}
```

## Serialization Layout

Refined types encode into compact columnar tables. See [bottom.md](bottom.md).
"#,
        },
        FileSnapshot {
            path: "docs/plan/design/bottom.md",
            bytes: br#"---
status: current
summary: "The bottom item layer: keyed records, no in-memory dependency graph, sans-IO cores."
---
# The Bottom Layer

Everything kept is a record keyed by BLAKE3.
"#,
        },
        FileSnapshot {
            path: concat!("docs/", "v2/plan/design/old-types.md"),
            bytes: br#"---
status: superseded
summary: "Old superseded type refinement notes replaced by refined-values.md."
date: 2026-11-10
superseded_by: refined-values.md
---
# Old Type Refinement

Superseded refinement serialization notes.
"#,
        },
    ];

    let kb_facts = FileSnapshot {
        path: "agents/kb/facts.jsonl",
        bytes: br#"{"id":"ty-serial-gotcha","kind":"gotcha","summary":"Forgetting deterministic key ordering in blaze-ty broke CBOR round-trip.","detail":"Always route through blaze-data and blaze-cbor when persisting RefinedType.","crates":["blaze-ty"],"symbols":["RefinedType"],"paths":["crates/blaze-ty/src/lib.rs"],"path_hashes":{"crates/blaze-ty/src/lib.rs":"abababababababababababababababababababababababababababababababab"},"verified_date":"2026-11-24"}
{"id":"ty-test-howto","kind":"howto","summary":"Run targeted blaze-ty refinement tests fast with blaze test -p blaze-ty.","detail":"Avoids cold rebuilds when checking PredicateKind.","crates":["blaze-ty"],"symbols":["PredicateKind"],"paths":["crates/blaze-ty/src/lib.rs"],"path_hashes":{"crates/blaze-ty/src/lib.rs":"abababababababababababababababababababababababababababababababab"},"verified_date":"2026-11-25"}
{"id":"ty-stale-gotcha","kind":"gotcha","summary":"Planted stale quantum-flux warning for blaze-ty that must stay hidden by default.","detail":"Stale anchor hash mismatch should suppress quantum-flux note unless --include-stale.","crates":["blaze-ty"],"symbols":["QuantumFluxStale"],"paths":["crates/blaze-ty/src/lib.rs"],"path_hashes":{"crates/blaze-ty/src/lib.rs":"cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd"},"verified_date":"2026-11-10"}
{"id":"host-arm64-invariant","kind":"invariant","scope":"host","summary":"Apple Silicon host invariant: run all agent builds and tests on the Mac.","detail":"Host-scoped facts stay fresh without file path_hashes.","crates":["blaze-data"],"symbols":[],"paths":[],"path_hashes":{},"verified_date":"2026-11-26"}
"#,
    };

    let kb_dead_ends = FileSnapshot {
        path: "agents/kb/dead_ends.jsonl",
        bytes: br#"{"id":"ty-hashmap-dead-end","crates":["blaze-ty"],"paths":["crates/blaze-ty/src/lib.rs"],"symbols":["RefinedType"],"tried":"Using randomized hash ordering for serialized refinement predicates.","root_cause":"Non-deterministic CBOR output breaks BLAKE3 content identity.","measured_effect":"Cache misses on every run.","date":"2026-11-25"}
"#,
    };

    let kb_baselines = FileSnapshot {
        path: "agents/kb/baselines.jsonl",
        bytes: br#"{"id":"m5max-noop-check","workload":"noop_startup_check","wall_ms":4.69,"rss_mb":7.9,"machine":"Apple M5 Max","cores":18,"floor_note":"Within 2.9 ms of /usr/bin/true OS spawn floor","date":"2026-11-26"}
"#,
    };

    let anchors = [
        ("crates/blaze-ty/src/lib.rs", ANCHOR_TY_LIB_HASH),
        ("docs/plan/design/refined-values.md", ANCHOR_REFINED_DOC_HASH),
    ];

    let excluded = ["crates/blaze-hvbox", "crates/blaze-parked-old"];
    let snap = RepoSnapshot {
        excluded_paths: &excluded,
        crates: &crates,
        docs: &docs,
        kb_facts: Some(kb_facts),
        kb_dead_ends: Some(kb_dead_ends),
        kb_baselines: Some(kb_baselines),
        anchor_sha256: &anchors,
    };

    let (index, stats) = CtxIndex::build_incremental(None, &snap, alloc);
    assert_eq!(stats.total_crates, 4);
    assert_eq!(stats.total_docs, 3);
    assert_eq!(stats.total_notes, 6);
    assert_eq!(stats.reindexed, 13);
    assert_eq!(stats.reused, 0);
    index
}

#[test]
fn nested_owners_release_on_replacement_early_exit_and_partial_decode() {
    let counting = blaze_own::testing::Counting::new(heap());
    let erased = blaze_own::Erased::new(&counting);
    let alloc = erased.handle();
    {
        let mut tokens = tokenize("first second third fourth", alloc);
        tokens.truncate(3);
        let mut remaining = tokens.into_iter();
        assert_eq!(remaining.next().unwrap().as_str(), "first");
        drop(remaining);
        let mut index = fixture_index(alloc);
        index.embeddings.insert("crate:blaze-ty", &[1.0, 2.0]).unwrap();
        index.embeddings.insert("crate:blaze-ty", &[3.0, 4.0]).unwrap();
        let mut query = QueryOpts::new("refinement", 256);
        query.dense = Some(&[1.0]);
        assert!(matches!(search(&index, &query, alloc), Err(SearchError::Embed(_))));
        let mut cache = index.to_value(alloc);
        // Fail after the decoder has already built all crates, documents and notes.
        *cache.get_mut("edges").unwrap() = blaze_data::Value::Null;
        assert!(matches!(CtxIndex::from_value(&cache, alloc), Err(CacheError::Malformed(_))));
    }
    counting.check().expect("all index and temporary buffers released");
}

#[test]
fn tokenizer_splits_identifiers_camel_snake_kebab_and_paths() {
    let a = heap();
    let toks = tokenize("HTTPServer::parse_refinement_predicates crates/blaze-ty/src/lib.rs FooBar2Baz", a);
    let expected = [
        "http", "server", "parse", "refinement", "predicates", "crates", "blaze", "ty", "src", "lib",
        "rs", "foo", "bar2", "baz",
    ];
    assert!(toks.as_slice().iter().map(Text::as_str).eq(expected));

    let tris = with alloc = a { guard(extract_trigrams(toks.as_slice()), a) };
    assert!(tris.0.contains(b"ref"));
    assert!(tris.0.contains(b"ser"));
    assert!(tris.0.contains(b"bla"));
}

#[test]
fn markdown_outline_skips_code_fences_and_computes_exact_line_ranges() {
    let a = heap();
    let index = fixture_index(a);
    let outline = doc_outline(&index, "refined-values.md", a).expect("outline should find refined-values.md");
    assert_eq!(outline.status.as_str(), "plan:partial");
    assert_eq!(outline.headings.len(), 3);
    assert_eq!(outline.headings[0].heading.as_str(), "Refined Values");
    assert_eq!(outline.headings[0].level, 1);
    assert_eq!(outline.headings[1].heading.as_str(), "Terminal Persistence");
    assert_eq!(outline.headings[1].level, 2);
    assert_eq!(outline.headings[2].heading.as_str(), "Serialization Layout");
    assert_eq!(outline.headings[2].level, 2);
    // Ensure code-fence comment `# This comment...` was NOT captured as a heading.
    assert!(outline.headings.as_slice().iter().all(|h| !h.heading.as_str().contains("comment")));
    // Verify `ptr` format `path#Lstart-Lend`.
    assert!(outline.headings[1].ptr.as_str().starts_with("docs/plan/design/refined-values.md#L"));

    // Verify DocNode phase and unbuilt_count front-matter parsing.
    let plan_doc = index
        .docs
        .as_slice()
        .iter()
        .find(|d| d.path.as_str() == "docs/plan/design/refined-values.md")
        .unwrap();
    assert_eq!(plan_doc.status, DocStatus::Plan);
    assert_eq!(plan_doc.phase.as_ref().map(Text::as_str), Some("partial"));
    assert_eq!(plan_doc.unbuilt_count, 2);

    // Verify crate statuses were classified accurately.
    let ty = index.crates.as_slice().iter().find(|c| c.name.as_str() == "blaze-ty").unwrap();
    let hv = index.crates.as_slice().iter().find(|c| c.name.as_str() == "blaze-hvbox").unwrap();
    let old = index.crates.as_slice().iter().find(|c| c.name.as_str() == "blaze-parked-old").unwrap();
    assert_eq!(ty.status, CrateStatus::Live);
    assert_eq!(hv.status, CrateStatus::Experimental);
    assert_eq!(old.status, CrateStatus::Parked);

    let sup = index.docs.as_slice().iter().find(|d| d.path.as_str().ends_with("old-types.md")).unwrap();
    assert_eq!(sup.status, DocStatus::Superseded);
}

#[test]
fn hybrid_bm25_trigram_and_1hop_graph_expansion() {
    let a = heap();
    let index = fixture_index(a);

    // Confirm typed graph edges exist between crate, design doc, and fresh KB notes (`applies_to`),
    // and that stale KB notes do NOT emit graph edges.
    assert!(index.edges.as_slice().iter().any(|e| {
        e.from.as_str() == "crate:blaze-ty"
            && e.to.as_str() == "doc:docs/plan/design/refined-values.md"
            && e.kind == EdgeKind::DesignedBy
    }));
    assert!(index.edges.as_slice().iter().any(|e| {
        e.from.as_str() == "note:gotcha:ty-serial-gotcha"
            && e.to.as_str() == "crate:blaze-ty"
            && e.kind == EdgeKind::AppliesTo
    }));
    assert!(index.edges.as_slice().iter().any(|e| {
        e.from.as_str() == "note:dead_end:ty-hashmap-dead-end"
            && e.to.as_str() == "crate:blaze-ty"
            && e.kind == EdgeKind::AppliesTo
    }));
    assert!(
        index
            .edges
            .as_slice()
            .iter()
            .all(|e| e.from.as_str() != "note:gotcha:ty-stale-gotcha"),
        "stale KB notes must not emit graph edges"
    );

    // Query with morphological variant ("persisted" vs "persistence") should rank refined-values.md high,
    // ahead of superseded old-types.md, and pinpoint exact heading slices.
    let opts = QueryOpts::new("terminal persisted refinement serialization", 2000);
    let res = search(&index, &opts, a).expect("search should succeed");
    assert!(!res.hits.is_empty());
    let hits = res.hits.as_slice();
    assert!(hits.iter().any(|h| h.id.as_str() == "crate:blaze-ty"));

    // Plan doc with `phase: partial` renders `plan:partial` in hits and sections.
    let (pos_plan, plan_hit) = hits
        .iter()
        .enumerate()
        .find(|(_, h)| h.id.as_str() == "doc:docs/plan/design/refined-values.md")
        .unwrap();
    assert_eq!(plan_hit.status.as_str(), "plan:partial");

    // Current/plan refined-values.md must outrank superseded old-types.md.
    if let Some(pos_sup) = hits.iter().position(|h| h.id.as_str() == concat!("doc:docs/", "v2/plan/design/old-types.md")) {
        assert!(pos_plan < pos_sup, "plan doc should outrank superseded doc");
    }

    // Query specifically targeting a term only in `bottom.md` ("keyed") should 1-hop expand `refined-values.md`
    // via `referenced_by(doc:docs/plan/design/bottom.md)`.
    let hop_opts = QueryOpts::new("BLAKE3 keyed", 2000);
    let hop_res = search(&index, &hop_opts, a).expect("1-hop search should succeed");
    assert!(hop_res.hits.as_slice().iter().any(|h| {
        h.id.as_str() == "doc:docs/plan/design/refined-values.md" && h.via.is_some()
    }));
}

#[test]
fn dense_embedding_store_cosine_fusion_and_strict_errors() {
    let a = heap();
    let mut index = fixture_index(a);

    // Passing a dense vector when store is empty MUST fail explicitly (no silent fallback).
    let mut opts = QueryOpts::new("refinement", 2000);
    let qv = [1.0f32, 0.0, 0.0];
    opts.dense = Some(&qv);
    assert_eq!(search(&index, &opts, a).err(), Some(SearchError::NoEmbeddingsLoaded));

    // Populate embeddings with dim = 3.
    let mut store = EmbeddingStore::new_in(a);
    store.insert("crate:blaze-hvbox", &[0.99, 0.05, 0.0]).unwrap();
    store.insert("crate:blaze-ty", &[0.1, 0.99, 0.0]).unwrap();
    store.insert("doc:docs/plan/design/refined-values.md", &[0.0, 0.0, 1.0]).unwrap();
    // Dimension mismatch on insert is refused.
    assert_eq!(
        store.insert("crate:blaze-data", &[1.0, 2.0]),
        Err(EmbedError::DimensionMismatch { expected: 3, found: 2 })
    );
    // Exact cosine check.
    let cos = cosine_similarity(&[1.0, 0.0, 0.0], &[1.0, 0.0, 0.0]).unwrap();
    assert!((cos - 1.0).abs() < 1e-12);
    let orth = cosine_similarity(&[1.0, 0.0, 0.0], &[0.0, 1.0, 0.0]).unwrap();
    assert!(orth.abs() < 1e-12);

    index.embeddings = store;

    // Dimension mismatch on query is refused with typed error.
    let bad_q = [1.0f32, 0.0];
    opts.dense = Some(&bad_q);
    assert_eq!(
        search(&index, &opts, a).err(),
        Some(SearchError::Embed(EmbedError::DimensionMismatch { expected: 3, found: 2 }))
    );

    // Valid dense query strongly aligned with `crate:blaze-hvbox` surfaces it via dense/hybrid fusion.
    let hv_q = [1.0f32, 0.0, 0.0];
    let mut dense_opts = QueryOpts::new("sandbox", 2000);
    dense_opts.dense = Some(&hv_q);
    dense_opts.weights = Some(HybridWeights { bm25: 0.2, trigram: 0.1, dense: 0.7 });
    let res = search(&index, &dense_opts, a).expect("hybrid dense search should succeed");
    assert_eq!(res.hits[0].id.as_str(), "crate:blaze-hvbox");
    assert_eq!(res.hits[0].kind, NodeKind::Crate);
}

#[test]
fn token_budget_truncation_and_blaze_tab_round_trip() {
    let a = heap();
    let index = fixture_index(a);

    // Small token budget forces deterministic truncation and reports omitted count.
    let tight = QueryOpts::new("refinement serialization persistence blaze", 160);
    let res = search(&index, &tight, a).expect("tight budget search should succeed");
    assert!(res.used_tokens <= res.budget_tokens, "used {} > budget {}", res.used_tokens, res.budget_tokens);
    assert!(res.omitted > 0 || res.hits.len() <= res.total_candidates);

    // Render search, map, outline, and area to `blaze-tab` and verify lossless parse-back via `blaze_tab::read`!
    let search_val = search_result_to_value(&res, a);
    let search_tab = render_value(&search_val, OutputFormat::Tab, a).unwrap();
    assert!(search_tab.as_str().contains("[[rank kind status score"));
    let parsed_search = blaze_tab::read(search_tab.as_bytes(), blaze_tab::Limits::SHIPPED, a).unwrap();
    assert_eq!(parsed_search, search_val);
    assert!(estimate_tokens(search_tab.as_str()) <= tight.budget_tokens);

    let map_val = domain_map_to_value(
        index.domains.as_slice(),
        index.crates.len(),
        index.docs.len(),
        index.notes.len(),
        index.edges.len(),
        index.kb_summary(),
        a,
    );
    let map_tab = render_value(&map_val, OutputFormat::Tab, a).unwrap();
    let map_json = render_value(&map_val, OutputFormat::Json, a).unwrap();
    assert!(map_tab.as_str().contains("agents/LIVE_REALITY.md"));
    assert!(map_tab.as_str().contains("kb_fresh"));
    // `blaze-tab` must be strictly more compact than JSON!
    assert!(
        map_tab.len() < map_json.len(),
        "expected blaze-tab ({} B) < json ({} B)",
        map_tab.len(),
        map_json.len()
    );
    let parsed_map = blaze_tab::read(map_tab.as_bytes(), blaze_tab::Limits::SHIPPED, a).unwrap();
    assert_eq!(parsed_map, map_val);

    let outline = doc_outline(&index, "docs/plan/design/refined-values.md", a).unwrap();
    let outline_val = outline_to_value(&outline, a);
    let outline_tab = render_value(&outline_val, OutputFormat::Tab, a).unwrap();
    assert_eq!(blaze_tab::read(outline_tab.as_bytes(), blaze_tab::Limits::SHIPPED, a).unwrap(), outline_val);

    let area = area_report(&index, "blaze-ty", AreaOpts::default(), a).unwrap();
    assert!(area.found_crate);
    assert!(!area.design_docs.is_empty());
    assert!(!area.kb.is_empty());
    let area_val = area_to_value(&area, a);
    let area_tab = render_value(&area_val, OutputFormat::Tab, a).unwrap();
    assert_eq!(blaze_tab::read(area_tab.as_bytes(), blaze_tab::Limits::SHIPPED, a).unwrap(), area_val);
}

#[test]
fn incremental_blake3_reuse_and_cbor_round_trip() {
    let a = heap();
    let mut index = fixture_index(a);
    index.embeddings.insert("crate:blaze-ty", &[0.25, 0.75]).unwrap();

    // Deterministic CBOR encode -> decode -> re-encode must be byte-for-byte identical!
    let cbor1 = index.to_cbor();
    let loaded = CtxIndex::from_cbor(cbor1.as_slice(), a).expect("CBOR load should succeed");
    assert_eq!(loaded.schema_version, SCHEMA_VERSION);
    assert_eq!(loaded.crates.len(), index.crates.len());
    assert_eq!(loaded.docs.len(), index.docs.len());
    assert_eq!(loaded.notes.len(), index.notes.len());
    assert_eq!(loaded.edges.len(), index.edges.len());
    assert_eq!(loaded.embeddings.get("crate:blaze-ty"), Some(&[0.25f32, 0.75][..]));
    // Verify v2 fields survived CBOR round-trip intact.
    let loaded_plan = loaded
        .docs
        .as_slice()
        .iter()
        .find(|d| d.path.as_str() == "docs/plan/design/refined-values.md")
        .unwrap();
    assert_eq!(loaded_plan.phase.as_ref().map(Text::as_str), Some("partial"));
    assert_eq!(loaded_plan.unbuilt_count, 2);
    let loaded_stale = loaded
        .notes
        .as_slice()
        .iter()
        .find(|n| n.note_id.as_str() == "ty-stale-gotcha")
        .unwrap();
    assert!(!loaded_stale.fresh);
    assert_eq!(loaded_stale.line, 3);
    assert_eq!(loaded_stale.ptr(a).as_str(), "agents/kb/facts.jsonl#L3-L3");
    let cbor2 = loaded.to_cbor();
    assert_eq!(cbor1.as_slice(), cbor2.as_slice(), "CBOR encoding must be bit-for-bit deterministic");

    // Incremental update where 1 doc changes and 1 doc is removed should reuse all unchanged nodes.
    let updated_docs = [
        FileSnapshot {
            path: "docs/plan/design/refined-values.md",
            bytes: b"---\nstatus: current\nsummary: \"Updated refined values spec.\"\n---\n# Refined Values\nUpdated.\n",
        },
        FileSnapshot {
            path: "docs/plan/design/bottom.md",
            bytes: br#"---
status: current
summary: "The bottom item layer: keyed records, no in-memory dependency graph, sans-IO cores."
---
# The Bottom Layer

Everything kept is a record keyed by BLAKE3.
"#,
        },
    ];
    let snap2 = RepoSnapshot {
        excluded_paths: &[],
        crates: &[],
        docs: &updated_docs,
        kb_facts: None,
        kb_dead_ends: None,
        kb_baselines: None,
        anchor_sha256: &[],
    };
    let (index2, stats2) = CtxIndex::build_incremental(Some(&loaded), &snap2, a);
    assert_eq!(stats2.reused, 1, "unchanged bottom.md should be reused via BLAKE3 hash");
    assert_eq!(stats2.reindexed, 1, "changed refined-values.md should be reindexed");
    assert_eq!(stats2.removed, 11, "4 crates + 1 doc + 6 KB notes removed");
    assert_eq!(index2.docs.len(), 2);

    // Schema version mismatch is refused with typed CacheError::SchemaVersionMismatch.
    let bad_map = blaze_data::value!(in a; {"schema_version": 999u64});
    let bad_cbor = blaze_cbor::to_vec_in(&bad_map, a);
    match CtxIndex::from_cbor(bad_cbor.as_slice(), a) {
        Err(CacheError::SchemaVersionMismatch { found: 999, expected: SCHEMA_VERSION }) => {}
        other => panic!("expected SchemaVersionMismatch, got {:?}", other.err()),
    }
}

#[test]
fn kb_fresh_auto_surfacing_priority_and_budget_in_area_and_query() {
    let a = heap();
    let index = fixture_index(a);

    // Verify top-level KB summary counters (5 fresh: 2 anchored facts + 1 host-scoped fact +
    // 1 dead_end + 1 baseline; 1 stale: planted hash mismatch).
    let kb_sum = index.kb_summary();
    assert_eq!(kb_sum.fresh, 5);
    assert_eq!(kb_sum.stale, 1);
    assert_eq!(kb_sum.dead_ends, 1);
    assert_eq!(kb_sum.baselines, 1);

    // `area blaze-ty` surfaces fresh KB entries in priority order: DeadEnd > Gotcha > Invariant > Howto,
    // with exact Level-2 `agents/kb/<file>.jsonl#L<line>-L<line>` pointers and within budget.
    let area = area_report(&index, "blaze-ty", AreaOpts::default(), a).unwrap();
    assert_eq!(area.kb_stale_omitted, 1, "planted stale fact must increment kb_stale_omitted");
    assert_eq!(area.kb.len(), 3);
    assert_eq!(area.kb[0].kind.as_str(), "dead_end");
    assert_eq!(area.kb[0].note_id.as_str(), "ty-hashmap-dead-end");
    assert_eq!(area.kb[0].ptr.as_str(), "agents/kb/dead_ends.jsonl#L1-L1");
    assert_eq!(area.kb[1].kind.as_str(), "gotcha");
    assert_eq!(area.kb[1].note_id.as_str(), "ty-serial-gotcha");
    assert_eq!(area.kb[1].ptr.as_str(), "agents/kb/facts.jsonl#L1-L1");
    assert_eq!(area.kb[2].kind.as_str(), "howto");
    assert_eq!(area.kb[2].note_id.as_str(), "ty-test-howto");
    assert_eq!(area.kb[2].ptr.as_str(), "agents/kb/facts.jsonl#L2-L2");
    assert!(area.kb.len() <= AREA_KB_MAX_ENTRIES);

    // Verify `area` design_docs render `plan:partial` for refined-values.md.
    let plan_area_doc = area
        .design_docs
        .as_slice()
        .iter()
        .find(|d| d.path.as_str() == "docs/plan/design/refined-values.md")
        .unwrap();
    assert_eq!(plan_area_doc.status.as_str(), "plan:partial");

    // The rendered KB section must be present and fit the area budget.
    let area_val = area_to_value(&area, a);
    let kb_val = area_val.get("kb").expect("area must render its KB section");
    let kb_tab = render_value(kb_val, OutputFormat::Tab, a).unwrap();
    assert!(estimate_tokens(kb_tab.as_str()) <= AREA_KB_BUDGET_TOKENS, "area kb section exceeded 350 tokens");

    // `query` auto-surfaces fresh KB entries matching directly or via 1-hop `applies_to` within budget.
    let res = search(&index, &QueryOpts::new("blaze-ty CBOR refinement", 2000), a).unwrap();
    assert!(res.used_tokens <= res.budget_tokens);
    let kb_hits = || res.hits.as_slice().iter().filter(|h| h.kind.is_kb());
    assert!((1..=5).contains(&kb_hits().count()), "expected one to five fresh KB entries");
    assert!(kb_hits().any(|h| h.id.as_str() == "note:gotcha:ty-serial-gotcha"));
    assert!(kb_hits().any(|h| h.id.as_str() == "note:dead_end:ty-hashmap-dead-end"));
    assert!(kb_hits().all(|h| h.status.as_str() == "fresh"));
    assert!(kb_hits().all(|h| h.ptr.as_str().contains(".jsonl#L")));

    // Host-scoped invariant with empty `path_hashes` is fresh and surfaced in `area blaze-data`.
    let data_area = area_report(&index, "blaze-data", AreaOpts::default(), a).unwrap();
    assert!(data_area.kb.as_slice().iter().any(|n| {
        n.note_id.as_str() == "host-arm64-invariant" && n.kind.as_str() == "invariant" && n.state.as_str() == "fresh"
    }));
}

#[test]
fn planted_stale_kb_fact_excluded_by_default_and_surfaced_with_include_stale() {
    let a = heap();
    let index = fixture_index(a);

    // Verify anchor path scanner finds the anchored path from facts.jsonl.
    let sample_facts = br#"{"id":"x","path_hashes":{"crates/blaze-ty/src/lib.rs":"abababababababababababababababababababababababababababababababab"}}"#;
    let invalid = br#"{"path_hashes":{"../outside":"x","/root":"x","a/NUL":"x","a:b":"x"}}"#;
    let scanned = collect_kb_anchor_paths(&[sample_facts, invalid], a);
    assert_eq!(scanned.len(), 1);
    assert_eq!(scanned[0].as_str(), "crates/blaze-ty/src/lib.rs");

    // 1. Default `area` excludes the planted stale fact and increments `kb_stale_omitted`.
    let area_default = area_report(&index, "blaze-ty", AreaOpts::default(), a).unwrap();
    assert_eq!(area_default.kb_stale_omitted, 1);
    assert!(
        area_default.kb.as_slice().iter().all(|n| n.note_id.as_str() != "ty-stale-gotcha"),
        "planted stale fact must be excluded from area by default"
    );

    // 2. `area` with `include_stale: true` surfaces the planted stale fact marked `"stale"`.
    let area_stale = area_report(&index, "blaze-ty", AreaOpts { include_stale: true }, a).unwrap();
    assert_eq!(area_stale.kb_stale_omitted, 0);
    assert!(
        area_stale
            .kb
            .as_slice()
            .iter()
            .any(|n| n.note_id.as_str() == "ty-stale-gotcha" && n.state.as_str() == "stale"),
        "planted stale fact must surface in area when include_stale=true"
    );

    // 3. Default `query` directly naming the planted stale fact's unique token excludes it
    //    and increments `kb_stale_omitted`.
    let q_default = QueryOpts::new("QuantumFluxStale quantum-flux", 2000);
    let res_default = search(&index, &q_default, a).unwrap();
    assert_eq!(res_default.kb_stale_omitted, 1);
    assert!(
        res_default.hits.as_slice().iter().all(|h| h.id.as_str() != "note:gotcha:ty-stale-gotcha"),
        "planted stale fact must be excluded from query by default"
    );

    // 4. `query` with `include_stale: true` surfaces the planted stale fact.
    let mut q_stale = QueryOpts::new("QuantumFluxStale quantum-flux", 2000);
    q_stale.include_stale = true;
    let res_stale = search(&index, &q_stale, a).unwrap();
    assert_eq!(res_stale.kb_stale_omitted, 0);
    let stale_hit = res_stale
        .hits
        .as_slice()
        .iter()
        .find(|h| h.id.as_str() == "note:gotcha:ty-stale-gotcha")
        .expect("planted stale fact must surface in query when include_stale=true");
    assert_eq!(stale_hit.kind, NodeKind::Gotcha);
    assert_eq!(stale_hit.status.as_str(), "stale");
    assert_eq!(stale_hit.ptr.as_str(), "agents/kb/facts.jsonl#L3-L3");

    // 5. Changing an anchor SHA-256 while `facts.jsonl` bytes stay unchanged invalidates KB reuse
    //    and flips freshness cleanly (Rule 21).
    let facts_only = FileSnapshot {
        path: "agents/kb/facts.jsonl",
        bytes: br#"{"id":"flip-check","kind":"invariant","summary":"Anchored invariant.","detail":"Detail.","crates":["blaze-ty"],"symbols":[],"paths":["crates/blaze-ty/src/lib.rs"],"path_hashes":{"crates/blaze-ty/src/lib.rs":"abababababababababababababababababababababababababababababababab"}}"#,
    };
    let snap_fresh = RepoSnapshot {
        excluded_paths: &[],
        crates: &[],
        docs: &[],
        kb_facts: Some(facts_only),
        kb_dead_ends: None,
        kb_baselines: None,
        anchor_sha256: &[("crates/blaze-ty/src/lib.rs", ANCHOR_TY_LIB_HASH)],
    };
    let (idx_fresh, _) = CtxIndex::build_incremental(None, &snap_fresh, a);
    assert_eq!(idx_fresh.notes.len(), 1);
    assert_eq!(idx_fresh.notes[0].kind, NoteKind::Invariant);
    assert!(idx_fresh.notes[0].fresh);

    let snap_drifted = RepoSnapshot {
        excluded_paths: &[],
        crates: &[],
        docs: &[],
        kb_facts: Some(FileSnapshot { path: "agents/kb/facts.jsonl", bytes: snap_fresh.kb_facts.as_ref().unwrap().bytes }),
        kb_dead_ends: None,
        kb_baselines: None,
        anchor_sha256: &[("crates/blaze-ty/src/lib.rs", [0xee; 32])],
    };
    let (idx_drifted, drift_stats) = CtxIndex::build_incremental(Some(&idx_fresh), &snap_drifted, a);
    assert_eq!(drift_stats.reused, 0, "anchor hash drift must invalidate cached KB note");
    assert_eq!(drift_stats.reindexed, 1);
    assert!(!idx_drifted.notes[0].fresh, "fact must flip to stale after anchor file hash drifts");

    // Direct snapshots must not make an invalid anchor fresh even with a matching digest.
    let invalid_snapshot = RepoSnapshot {
        kb_facts: Some(FileSnapshot {
            path: "agents/kb/facts.jsonl",
            bytes: br#"{"id":"outside","summary":"Invalid anchor.","path_hashes":{"../outside":"abababababababababababababababababababababababababababababababab"}}"#,
        }),
        anchor_sha256: &[("../outside", ANCHOR_TY_LIB_HASH)],
        ..snap_drifted
    };
    let (invalid_index, _) = CtxIndex::build_incremental(None, &invalid_snapshot, a);
    assert_eq!(invalid_index.notes.len(), 1);
    assert!(!invalid_index.notes[0].fresh);
}

#[test]
fn doc_node_plan_phase_renders_plan_colon_phase() {
    const PARTIAL_DOC: &str = concat!("docs/", "v2/plan/design/partial-feature.md");
    const PLAIN_DOC: &str = concat!("docs/", "v2/plan/design/plain-plan.md");
    let a = heap();
    let docs = [
        FileSnapshot {
            path: PARTIAL_DOC,
            bytes: br#"---
status: plan
phase: partial
unbuilt: [crates/foo, crates/bar, crates/baz]
summary: "Partial feature plan with phase metadata."
---
# Partial Feature
Details about partial phase rendering.
"#,
        },
        FileSnapshot {
            path: PLAIN_DOC,
            bytes: br#"---
status: plan
summary: "Plan without explicit phase."
---
# Plain Plan
Details without phase.
"#,
        },
    ];
    let snap = RepoSnapshot {
        excluded_paths: &[],
        crates: &[],
        docs: &docs,
        kb_facts: None,
        kb_dead_ends: None,
        kb_baselines: None,
        anchor_sha256: &[],
    };
    let (index, _) = CtxIndex::build_incremental(None, &snap, a);

    let partial_outline = doc_outline(&index, "partial-feature.md", a).unwrap();
    assert_eq!(partial_outline.status.as_str(), "plan:partial");

    let plain_outline = doc_outline(&index, "plain-plan.md", a).unwrap();
    assert_eq!(plain_outline.status.as_str(), "plan");

    let res = search(&index, &QueryOpts::new("partial feature phase metadata", 2000), a).unwrap();
    let hit = res
        .hits
        .as_slice()
        .iter()
        .find(|h| h.id.as_str() == concat!("doc:docs/", "v2/plan/design/partial-feature.md"))
        .unwrap();
    assert_eq!(hit.status.as_str(), "plan:partial");

    let area = area_report(&index, "partial-feature", AreaOpts::default(), a).unwrap();
    let doc_row = area
        .design_docs
        .as_slice()
        .iter()
        .find(|d| d.path.as_str() == PARTIAL_DOC)
        .unwrap();
    assert_eq!(doc_row.status.as_str(), "plan:partial");
}

#[test]
fn domain_classifier_and_pure_core_math_accuracy() {
    for score in [5_000_000_000_000.125, f64::MAX] {
        assert_eq!(crate::math::round3(score), score);
    }
    assert_eq!(crate::classify_domain("blaze-c"), "backend");
    assert_eq!(crate::classify_domain("blaze-core"), "runtime-and-exec");
    assert_eq!(crate::classify_domain("blaze-cbor"), "data-and-formats");
    assert_eq!(crate::classify_domain("blaze-ctx"), "data-and-formats");
    assert_eq!(crate::classify_domain("blaze-columns"), "std-and-memory");
    assert_eq!(crate::classify_domain("blaze-build-script"), "storage-and-cache");
    assert_eq!(crate::classify_domain("blaze-ty"), "frontend");
    assert_eq!(crate::classify_domain("blaze-vt"), "ui-cad-and-site");

    for x in [0.001f64, 0.25, 0.5, 1.0, 2.0, 10.0, 1234.567, 1e9] {
        let got_sqrt = crate::math::sqrt_f64(x);
        let ref_sqrt = x.sqrt();
        assert!(
            ((got_sqrt - ref_sqrt) / ref_sqrt).abs() < 1e-13,
            "sqrt({x}): got {got_sqrt}, ref {ref_sqrt}"
        );
        let got_ln = crate::math::ln_f64(x);
        let ref_ln = x.ln();
        assert!(
            (got_ln - ref_ln).abs() < 1e-12,
            "ln({x}): got {got_ln}, ref {ref_ln}"
        );
    }
}

#[test]
fn unicode_queries_and_close_dense_scores_survive_cache_round_trip() {
    let a = heap();
    let docs = [
        FileSnapshot { path: "a.md", bytes: b"# Alpha" },
        FileSnapshot { path: "z.md", bytes: "# 數據庫\n\nnai\u{308}ve".as_bytes() },
    ];
    let snapshot = RepoSnapshot {
        crates: &[], docs: &docs, excluded_paths: &[], kb_facts: None,
        kb_dead_ends: None, kb_baselines: None, anchor_sha256: &[],
    };
    let (mut index, _) = CtxIndex::build_incremental(None, &snapshot, a);
    index.embeddings.insert("doc:a.md", &[1.0, 0.02]).unwrap();
    index.embeddings.insert("doc:z.md", &[1.0, 0.0]).unwrap();
    let restored = CtxIndex::from_cbor(index.to_cbor().as_slice(), a).unwrap();
    for term in ["数据", "naïve"] {
        let result = search(&restored, &QueryOpts::new(term, 2000), a).unwrap();
        assert_eq!(result.hits[0].id.as_str(), "doc:z.md");
        assert_eq!(result.sections[0].heading.as_str(), "數據庫");
    }
    let parts = tokenize("數據庫", a);
    assert_eq!(parts[0].as_str(), "数据");
    with alloc = a {
        let tris = guard(extract_trigrams(parts.as_slice()), a);
        assert!(tris.0.is_empty());
    }

    let mut opts = QueryOpts::new("", 2000);
    opts.dense = Some(&[1.0, 0.0]);
    opts.expand_hops = false;
    let result = search(&restored, &opts, a).unwrap();
    assert_eq!(result.hits[0].score, result.hits[1].score);
    assert_eq!(result.hits[0].id.as_str(), "doc:z.md");
    opts.max_hits = 1;
    assert_eq!(search(&restored, &opts, a).unwrap().hits[0].id.as_str(), "doc:z.md");
}

#[test]
fn cache_refuses_misdirected_ids_and_invalid_heading_pointers() {
    let a = heap();
    for fault in 0..5 {
        let mut index = fixture_index(a);
        with alloc = a {
            match fault {
                0 => index.crates.as_mut_slice()[0].id = Text::from_str("crate:wrong"),
                1 => index.docs.as_mut_slice()[0].id = Text::from_str("doc:wrong.md"),
                2 => index.notes.as_mut_slice()[0].id = Text::from_str("note:howto:wrong"),
                3 => index.docs.as_mut_slice()[0].headings.as_mut_slice()[0].level = 7,
                _ => index.docs.as_mut_slice()[0].headings.as_mut_slice()[0].end_line = u32::MAX,
            }
        }
        assert!(matches!(CtxIndex::from_cbor(index.to_cbor().as_slice(), a), Err(CacheError::Malformed(_))));
    }
}

fn source_index<'a>(src: &str, alloc: Alloc<'a>) -> CtxIndex<'a> {
    let crates = [CrateSnapshot {
        dir: "crates/shapes",
        cargo_toml: b"[package]\nname = \"shapes\"",
        entry_path: Some("crates/shapes/src/lib.rs"),
        entry_bytes: Some(src.as_bytes()),
    }];
    let snapshot = RepoSnapshot {
        crates: &crates,
        excluded_paths: &[],
        docs: &[],
        kb_facts: None,
        kb_dead_ends: None,
        kb_baselines: None,
        anchor_sha256: &[],
    };
    CtxIndex::build_incremental(None, &snapshot, alloc).0
}

#[test]
fn comptime_signatures_and_expression_terms_survive_cache_and_outline() {
    let counting = blaze_own::testing::Counting::new(heap());
    let erased = blaze_own::Erased::new(&counting);
    let a = erased.handle();
    {
        let src = r##"/* pub fn bogus() {} /* nested */ */
pub comptime fn Shape(
    T: type, transform: fn(T) -> T,
) -> type {
    input |> resolve(_, hint).match { Some(value) => finish(value), _ => fallback() }
}
comptime fn Hidden(T: type) -> type { T }
const TEXT: &str = r#"pub comptime fn Phantom() -> type {}"#;
pub fn after() {}
pub fn hidden() {}"##;
        let index = source_index(src, a);
        let bytes = index.to_cache_cbor().unwrap();
        let loaded = CtxIndex::from_cbor(bytes.as_slice(), a).unwrap();
        assert_eq!(loaded.to_cache_cbor().unwrap().as_slice(), bytes.as_slice());
        let area = area_report(&loaded, "shapes", AreaOpts::default(), a).unwrap();
        assert!(area.exports.iter().map(|e| e.name.as_str()).eq(["Shape", "after", "hidden"]));
        let signature = "pub comptime fn Shape(\n    T: type, transform: fn(T) -> T,\n) -> type";
        assert_eq!(area.exports[0].signature.as_str(), signature);
        assert_eq!(area.exports[0].ptr.as_str(), "crates/shapes/src/lib.rs#L2-L4");
        let outline = doc_outline(&loaded, "./crates/shapes/src/lib.rs", a).unwrap();
        assert_eq!(outline.headings.len(), 4);
        assert_eq!(outline.headings[0].heading.as_str(), signature);
        assert_eq!(outline.headings[0].lines, 3);
        assert_eq!(outline.headings[1].heading.as_str(), "comptime fn Hidden(T: type) -> type");
        for query in ["comptime fn Shape -> type", "Hidden", "|>", ".match", "resolve", "fallback"] {
            let result = search(&loaded, &QueryOpts::new(query, 2048), a).unwrap();
            assert_eq!(result.hits[0].id.as_str(), "crate:shapes");
            if query == "Hidden" {
                assert_eq!(result.hits[0].ptr.as_str(), "crates/shapes/src/lib.rs#L7-L7");
            }
        }
    }
    counting.assert_empty();
}

#[test]
fn operator_queries_distinguish_code_from_comments_and_literals() {
    let a = heap();
    let parts = tokenize("x|>resolve.match { _ => retry() }|>", a);
    assert!(parts.iter().map(Text::as_str).eq(["x", "|>", "resolve", ".match", "retry", "|>"]));
    let index = source_index(r#"//! x |> fake.match {}
pub use {one, two};
pub fn match_value() {
    let s = "x |> fake.match {}";
    let range = 0..match { true } { true => 1, false => 2 };
}"#, a);
    let area = area_report(&index, "shapes", AreaOpts::default(), a).unwrap();
    assert!(area.exports.iter().map(|item| item.name.as_str()).eq(["match_value"]));
    for query in ["|>", ".match"] {
        assert!(search(&index, &QueryOpts::new(query, 1024), a).unwrap().hits.is_empty());
    }
    assert!(matches!(search(&index, &QueryOpts::new("", 1024), a), Err(SearchError::EmptyQuery)));
    let empty = with alloc = a { guard(extract_trigrams(&[]), a) };
    assert!(empty.0.is_empty());
}

#[test]
fn restricted_comptime_signature_and_nested_operators_are_indexed_privately() {
    let a = heap();
    let src = r#"#[inline]
pub(crate) comptime fn Hidden<T>(x: T) -> type
where T: Copy {
    x |> first(_) |> second(_, 1).match {
        Some(v) => { v.match { _ => nested() } },
        _ => fallback(),
    }
}"#;
    let mut index = source_index(src, a);
    let outline = doc_outline(&index, "crates/shapes/src/lib.rs", a).unwrap();
    assert_eq!(outline.headings.len(), 1);
    assert_eq!(outline.headings[0].heading.as_str(), "pub(crate) comptime fn Hidden<T>(x: T) -> type\nwhere T: Copy");
    assert_eq!(outline.headings[0].ptr.as_str(), "crates/shapes/src/lib.rs#L2-L3");
    assert!(area_report(&index, "shapes", AreaOpts::default(), a).unwrap().exports.is_empty());
    for query in ["|>", ".match", "nested"] {
        assert_eq!(search(&index, &QueryOpts::new(query, 1024), a).unwrap().hits.len(), 1);
    }

    index.schema_version = 3;
    assert!(matches!(CtxIndex::from_cbor(index.to_cbor().as_slice(), a),
        Err(CacheError::SchemaVersionMismatch { found: 3, expected: 4 })));
    index.schema_version = SCHEMA_VERSION;
    index.crates[0].private_fns[0].end_line = 4;
    assert!(matches!(CtxIndex::from_cbor(index.to_cbor().as_slice(), a), Err(CacheError::Malformed(_))));
}

#[test]
fn entry_outline_keeps_functions_after_the_old_export_limit() {
    let a = heap();
    let src = with alloc = a {
        let mut src = Text::new();
        for n in 0..64 {
            let line = Text::formatted(format_args!("pub fn step{n}() {{}}\n"));
            src.push_str(line.as_str());
        }
        src.push_str("pub\ncomptime fn Last(T: type) -> type { T }");
        src
    };
    let index = source_index(src.as_str(), a);
    let outline = doc_outline(&index, "crates/shapes/src/lib.rs", a).unwrap();
    assert_eq!(outline.headings.len(), 65);
    assert_eq!(outline.headings[64].ptr.as_str(), "crates/shapes/src/lib.rs#L65-L66");
}

#[test]
fn nested_comments_hide_declarations_and_inner_docs_until_the_outer_close() {
    let a = heap();
    let mut src = with alloc = a {
        let mut text = Text::new();
        for _ in 0..4096 {
            text.push_str("/*");
        }
        text.push_str("\n//! fake docs/plan/fake.md\npub fn phantom() {}\n");
        for _ in 0..4095 {
            text.push_str("*/");
        }
        text
    };
    assert!(crate::source::inner_docs(src.as_str()).next().is_none());
    src.push_str("pub fn still_hidden() {} */\n  //! real\npub fn visible() {}");
    let index = source_index(src.as_str(), a);
    assert!(index.crates.as_slice().iter().any(|node| {
        node.summary.as_str() == "real"
            && node.design_docs.is_empty()
            && node.exports.as_slice().iter().map(|item| item.name.as_str()).eq(["visible"])
    }));
}

#[test]
fn raw_and_escaped_literals_keep_fake_docs_and_items_opaque() {
    let a = heap();
    let src = r#####"r####"α /* */ // "###
    //! fake
    pub fn hidden() {}"####;
br####""### /* pub fn hidden_byte() {}"####;
cr####"雪 "## // pub fn hidden_c() {}"####;
let ch = '\u{1F642}';
let text = "\"pub fn escaped() {}\\";
pub fn visible() {}
r####"unterminated "###
    //! also fake
    pub fn hidden_tail() {}"#####;
    assert!(crate::source::inner_docs(src).next().is_none());
    let index = source_index(src, a);
    assert!(index.crates.as_slice().iter().any(|node| {
        node.exports.as_slice().iter().map(|item| (item.name.as_str(), item.line)).eq([("visible", 8)])
    }));
    assert!(crate::source::inner_docs("b'x\n//! unfinished byte literal").next().is_none());
}

#[test]
fn cache_rejects_truncated_trailing_and_hostile_cbor() {
    let a = heap();
    let mut bytes = CtxIndex::empty_in(a).to_cbor();
    for end in 0..bytes.len() {
        assert!(bytes.as_slice().get(..end).is_some_and(|prefix| CtxIndex::from_cbor(prefix, a).is_err()));
    }
    with alloc = a { bytes.push(0); }
    assert!(CtxIndex::from_cbor(bytes.as_slice(), a).is_err());
    let hostile: &[&[u8]] = &[
        &[0xbb, 255, 255, 255, 255, 255, 255, 255, 255],
        &[0xa1, 0x61, b'x', 0x9b, 255, 255, 255, 255, 255, 255, 255, 255],
        &[0xa1, 0x61, 255, 0x00],
        &[0xa2, 0x61, b'x', 0x00, 0x61, b'x', 0x00],
    ];
    for bytes in hostile {
        assert!(matches!(CtxIndex::from_cbor(bytes, a), Err(CacheError::Cbor(_))));
    }
    for invalid_item in [0x00, 0xf5, 0xf6, 0x80] {
        let mut root = CtxIndex::empty_in(a).to_value(a);
        let Some(blaze_data::Value::List(crates)) = root.get_mut("crates") else {
            panic!("fixture needs a crates list")
        };
        let Ok(item) = blaze_cbor::read_in(&[invalid_item], blaze_cbor::Limits::SHIPPED, a) else {
            panic!("fixture item must be valid CBOR")
        };
        crates.push(item);
        let bytes = blaze_cbor::to_vec_in(&root, a);
        assert!(matches!(CtxIndex::from_cbor(bytes.as_slice(), a),
            Err(CacheError::Malformed(reason)) if reason.as_str() == "invalid cache structure"));
    }
}

#[test]
fn cache_rejects_unknown_edges_embeddings_and_zero_note_lines() {
    let a = heap();
    let mut index = fixture_index(a);
    assert!(index.embeddings.insert("crate:missing", &[1.0]).is_ok());
    assert!(index.to_cache_cbor().is_err());
    assert!(CtxIndex::from_cbor(index.to_cbor().as_slice(), a).is_err());

    let mut index = fixture_index(a);
    with alloc = a {
        let Some(edge) = index.edges.as_mut_slice().first_mut() else { panic!("fixture needs edges") };
        edge.to = Text::from_str("doc:absent.md");
    }
    assert!(index.to_cache_cbor().is_err());
    assert!(CtxIndex::from_cbor(index.to_cbor().as_slice(), a).is_err());

    let mut index = fixture_index(a);
    let Some(note) = index.notes.as_mut_slice().first_mut() else { panic!("fixture needs notes") };
    note.line = 0;
    assert!(CtxIndex::from_cbor(index.to_cbor().as_slice(), a).is_err());
}

#[test]
fn cache_rejects_impossible_dimensions_and_nonfinite_vector_bytes() {
    let a = heap();
    let mut index = CtxIndex::empty_in(a);
    index.embeddings = EmbeddingStore::with_dim_in(usize::MAX, a);
    assert!(matches!(index.to_cache_cbor(), Err(CacheError::Embed(EmbedError::MalformedCache))));
    assert!(matches!(CtxIndex::from_cbor(index.to_cbor().as_slice(), a),
        Err(CacheError::Embed(EmbedError::MalformedCache))));
    let mut store = EmbeddingStore::new_in(a);
    assert_eq!(store.insert("  ", &[1.0, 2.0]), Err(EmbedError::MalformedCache));
    assert!(store.insert("doc:test", &[1.0]).is_ok());
    for bad in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
        let mut value = store.to_value(a);
        let Some(blaze_data::Value::Bytes(raw)) = value.get_mut("vectors").and_then(|v| v.get_mut("doc:test"))
            else { panic!("fixture needs vector bytes") };
        for (dst, byte) in raw.as_mut_slice().iter_mut().zip(bad.to_le_bytes()) {
            *dst = byte;
        }
        assert!(matches!(EmbeddingStore::from_value(&value, a), Err(EmbedError::NonFiniteValue { index: 0 })));
    }
}
