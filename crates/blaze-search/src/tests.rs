//! Comprehensive `#![no_std]` unit tests for `blaze-search`.

use blaze_own::{Alloc, DropWith, LinearGuard, String, cap};

use crate::{
    ActorKind, BSG1_MAGIC, DEFAULT_FRECENCY_HALF_LIFE_MS, DocId, DocInput, DocKind, Edge,
    EdgeKind, EntityGraph, EventKind, FieldKind, FieldSlice, LedgerError, MAX_COCHANGE_GROUP,
    QueryBranch, ScriptKind, SearchEngine, SearchQuery, SignalEvent, SignalLedger, dominant_script,
    fold_text_in, for_each_token, query_signature,
};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn collect_tokens(text: &str) -> LinearGuard<cap::Vec<cap::String>, impl FnOnce(cap::Vec<cap::String>)> {
    let a = heap();
    let mut out = LinearGuard::new(cap::Vec::<cap::String>::new(), move |v| v.drop_with_alloc_elems(a));
    for_each_token(text, |tok, _, _, _| with alloc = a {
        out.push(cap::String::from_str(tok));
    });
    out
}

fn has_token(tokens: &[cap::String], needle: &str) -> bool {
    tokens.iter().any(|t| t.as_str() == needle)
}

#[test]
fn unicode_diacritics_ligatures_greek_cyrillic_and_cjk_folding() {
    let a = heap();

    // Latin/European diacritics & ligatures
    assert_eq!(fold_text_in("Café Über Résumé Naïve Niño Ångström", a).as_str(), "cafe uber resume naive nino angstrom");
    assert_eq!(fold_text_in("Straße Œuvre Æther", a).as_str(), "strasse oeuvre aether");
    // Fullwidth ASCII compatibility
    assert_eq!(fold_text_in("ＢＬＡＺＥ１２３", a).as_str(), "blaze123");
    // Greek & Cyrillic lowercasing (with Greek final sigma folding)
    assert_eq!(fold_text_in("ΑΛΓΟΡΙΘΜΟΣ", a).as_str(), "αλγοριθμοσ");
    assert_eq!(fold_text_in("Поиск ПОИСК", a).as_str(), "поиск поиск");

    // Japanese Katakana -> Hiragana (preserving prolonged mark)
    assert_eq!(fold_text_in("インスタ", a).as_str(), "いんすた");
    assert_eq!(fold_text_in("ストーリー", a).as_str(), "すとーりー");
    assert_eq!(fold_text_in("インスタ", a).as_str(), fold_text_in("いんすた", a).as_str());
    assert_eq!(fold_text_in("ストーリー", a).as_str(), fold_text_in("すとーりー", a).as_str());

    // Traditional -> Simplified Hanzi
    assert_eq!(fold_text_in("數據庫軟件網絡", a).as_str(), "数据库软件网络");
    assert_eq!(fold_text_in("編譯檢索歷史記錄", a).as_str(), "编译检索历史记录");

    // CJK bigrams + single-char CJK
    let cjk = collect_tokens("投稿写真登录 鍵");
    assert!(has_token(&cjk, "投稿"));
    assert!(has_token(&cjk, "稿写"));
    assert!(has_token(&cjk, "写真"));
    assert!(has_token(&cjk, "登录"));
    assert!(has_token(&cjk, "键"));

    // Identifier splitting: CamelCase, acronym boundary, snake_case, kebab-case, path/seg
    let camel = collect_tokens("parseHTTPServer");
    assert!(has_token(&camel, "parse"));
    assert!(has_token(&camel, "http"));
    assert!(has_token(&camel, "server"));
    assert!(has_token(&camel, "parsehttpserver"));

    let snake = collect_tokens("search_engine_v2");
    assert!(has_token(&snake, "search"));
    assert!(has_token(&snake, "engine"));
    assert!(has_token(&snake, "v2"));
    assert!(has_token(&snake, "search_engine_v2"));

    let kebab = collect_tokens("cross-script-query");
    assert!(has_token(&kebab, "cross"));
    assert!(has_token(&kebab, "script"));
    assert!(has_token(&kebab, "query"));
    assert!(has_token(&kebab, "cross-script-query"));

    let path = collect_tokens("crates/blaze-search/src");
    assert!(has_token(&path, "crates"));
    assert!(has_token(&path, "blaze"));
    assert!(has_token(&path, "search"));
    assert!(has_token(&path, "src"));
    assert!(has_token(&path, "crates/blaze-search/src"));

    // Script detection
    assert_eq!(dominant_script("hello café world"), ScriptKind::Latin);
    assert_eq!(dominant_script("インスタのストーリー"), ScriptKind::Kana);
    assert_eq!(dominant_script("数据库软件网络"), ScriptKind::Han);
    assert_eq!(dominant_script("Поиск по документам"), ScriptKind::Cyrillic);
}

#[test]
fn blaze_operators_separate_search_terms_without_shifting_offsets() {
    let source = "pub comptime fn shape()->type { input|>resolve.match {} }";
    let mut expected = ["pub", "comptime", "fn", "shape", "type", "input", "resolve", "match"]
        .into_iter();
    for_each_token(source, |term, start, end, _| {
        assert_eq!(Some(term), expected.next());
        assert_eq!(source.get(start..end), Some(term));
    });
    assert_eq!(expected.next(), None);
}

#[test]
fn allocation_refusal_preserves_document_ids_and_old_postings() {
    let a = heap();
    let events = blaze_own::testing::every_failure(&a, |allocator| {
        let mut engine = SearchEngine::new_in(allocator);
        let original = DocInput {
            uri: "file://stable",
            namespace: "old",
            kind: DocKind::File,
            updated_ms: 0,
            fields: &[FieldSlice::new(FieldKind::Title, "original")],
        };
        let id = match engine.upsert_doc(original) {
            Ok(id) => id,
            Err(err) => {
                assert!(matches!(err, crate::IndexError::Allocation(_)));
                assert_eq!(engine.doc_count(), 0);
                assert_eq!(engine.doc_by_uri(original.uri), None);
                return Err(err);
            }
        };
        let replacement = DocInput {
            namespace: "a much longer replacement namespace",
            fields: &[FieldSlice::new(FieldKind::Title, "many new independent terms for replacement")],
            ..original
        };
        match engine.upsert_doc(replacement) {
            Ok(updated) => {
                assert_eq!(updated, id);
                Ok(())
            }
            Err(err) => {
                assert!(matches!(err, crate::IndexError::Allocation(_)));
                assert_eq!(engine.doc_by_uri(original.uri), Some(id));
                let old = engine.search(a, &SearchQuery::simple("original", 0));
                assert!(matches!(old.hits.as_slice(), [hit] if hit.namespace.as_str() == "old"));
                old.drop_with(a);
                assert_eq!(engine.upsert_doc(replacement), Ok(id));
                Err(err)
            }
        }
    });
    assert!(matches!(events, Ok(1..)), "{events:?}");
}

#[test]
fn empty_search_and_zero_limit_preserve_match_metadata() {
    let a = heap();
    let mut engine = SearchEngine::new_in(a);
    let query = SearchQuery::simple("router", 0).with_limit(0);
    let empty = engine.search(a, &query).with_elapsed_us(7);
    assert!(empty.hits.is_empty());
    assert!(empty.facets.top_namespaces.is_empty());
    let mut report = String::new_in(a);
    let Ok(()) = empty.format_explain(&mut report) else { panic!("write empty report") };
    assert_eq!(report.as_str(), "matched=0 returned=0 elapsed_us=7\n");
    empty.drop_with(a);

    let Ok(_) = engine.upsert_doc(DocInput {
        uri: "file://router",
        namespace: "core",
        kind: DocKind::File,
        updated_ms: 0,
        fields: &[FieldSlice::new(FieldKind::Title, "router")],
    }) else { panic!("index router") };
    let limited = engine.search(a, &query);
    assert!(limited.hits.is_empty());
    assert_eq!(limited.total_matched, 1);
    let Some(facet) = limited.facets.top_namespaces.first() else { panic!("namespace before truncation") };
    assert_eq!((facet.label.as_str(), facet.count), ("core", 1));
    limited.drop_with(a);
}

#[test]
fn personalized_ranks_handle_empty_oversized_and_invalid_seeds() {
    let a = heap();
    let graph = EntityGraph::new_in(a);
    with alloc = a {
        for count in [0, usize::MAX] {
            let ranks = graph.personalized_pagerank(count, &[], 0.85, 20, 1e-4);
            assert!(ranks.is_empty());
        }
        let seeds = [(DocId(0), f32::NAN), (DocId(1), -1.0), (DocId(2), 1.0)];
        let ranks = graph.personalized_pagerank(2, &seeds, 0.85, 20, 1e-4);
        let global = graph.compute_pagerank(2, 0.85, 20, 1e-4);
        assert_eq!(ranks.as_slice(), global.as_slice());
    }
}

#[test]
fn multi_branch_cross_language_llm_rrf_without_translating_corpus() {
    let a = heap();
    let mut engine = SearchEngine::new_in(a);
    let now = 1_700_000_000_000u64;

    let Ok(en_id) = engine.upsert_doc(DocInput {
        uri: "note://en/instagram-story",
        namespace: "social",
        kind: DocKind::Note,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "Instagram Story Archive Guide"),
            FieldSlice::new(FieldKind::Body, "How to save and schedule a photo story post."),
        ],
    }) else { panic!("index test document") };
    let Ok(ja_id) = engine.upsert_doc(DocInput {
        uri: "note://ja/insta-story",
        namespace: "social",
        kind: DocKind::Note,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "インスタのストーリー投稿メモ"),
            FieldSlice::new(FieldKind::Body, "写真のストーリーを保存する手順。"),
        ],
    }) else { panic!("index test document") };
    let Ok(es_id) = engine.upsert_doc(DocInput {
        uri: "note://es/historia-ig",
        namespace: "social",
        kind: DocKind::Note,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "Guía de historias y publicación"),
            FieldSlice::new(FieldKind::Body, "Cómo archivar una foto en la historia rápida."),
        ],
    }) else { panic!("index test document") };
    let Ok(_unrelated) = engine.upsert_doc(DocInput {
        uri: "note://en/compiler",
        namespace: "dev",
        kind: DocKind::Note,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "Register Allocation Notes"),
            FieldSlice::new(FieldKind::Body, "Chordal graph coloring over SSA form."),
        ],
    }) else { panic!("index test document") };

    // Multi-branch query generated by an LLM: English + Hiragana Japanese (matching Katakana doc!) + accent-stripped Spanish
    let branches = [
        QueryBranch::new("instagram story photo", Some("en"), 1.0),
        QueryBranch::new("いんすた すとーりー 投稿", Some("ja"), 1.0),
        QueryBranch::new("historia publicacion foto", Some("es"), 1.0),
    ];
    let resp = engine.search(a, &SearchQuery::multi_branch(&branches, now).with_limit(10));

    assert_eq!(resp.total_matched, 3);
    assert_eq!(resp.hits.len(), 3);
    for id in [en_id, ja_id, es_id] {
        assert!(resp.hits.iter().any(|hit| hit.doc_id == id));
    }
    // Verify script facets capture both Latin (en + es) and Kana (ja)
    assert!(resp.facets.top_scripts.iter().any(|f| f.label.as_str() == "latin" && f.count == 2));
    assert!(resp.facets.top_scripts.iter().any(|f| f.label.as_str() == "kana" && f.count == 1));
    resp.drop_with(a);
}

#[test]
fn oov_invented_word_with_navboost_and_cochange_beats_static_competitor() {
    let a = heap();
    let mut engine = SearchEngine::new_in(a);
    let now = 1_700_000_000_000u64;

    // Order-independent normalized query signature check
    assert_eq!(
        query_signature("xyzzynova protocol"),
        query_signature("Protocol XYZZYNOVA!")
    );
    assert_eq!(
        query_signature("instagram story"),
        query_signature("Story Instagram!")
    );

    // Doc A has higher raw term repetition of the brand-new OOV word "xyzzynova"
    let Ok(noisy_dup) = engine.upsert_doc(DocInput {
        uri: "file://scratch/xyzzynova_draft.md",
        namespace: "scratch",
        kind: DocKind::File,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "xyzzynova xyzzynova draft"),
            FieldSlice::new(FieldKind::Body, "xyzzynova protocol draft notes"),
        ],
    }) else { panic!("index test document") };
    // Doc B is the real canonical doc, initially fewer repetitions
    let Ok(canonical) = engine.upsert_doc(DocInput {
        uri: "file://docs/xyzzynova_spec.md",
        namespace: "core",
        kind: DocKind::File,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "xyzzynova spec"),
            FieldSlice::new(FieldKind::Body, "authoritative protocol specification"),
        ],
    }) else { panic!("index test document") };
    let Ok(helper1) = engine.upsert_doc(DocInput {
        uri: "file://src/xyzzynova_codec.rs",
        namespace: "core",
        kind: DocKind::File,
        updated_ms: now,
        fields: &[FieldSlice::new(FieldKind::Body, "codec implementation")],
    }) else { panic!("index test document") };
    let Ok(helper2) = engine.upsert_doc(DocInput {
        uri: "file://src/xyzzynova_wire.rs",
        namespace: "core",
        kind: DocKind::File,
        updated_ms: now,
        fields: &[FieldSlice::new(FieldKind::Body, "wire framing")],
    }) else { panic!("index test document") };

    // Before signals, the noisy draft with repeated title term outranks canonical
    let before = engine.search(a, &SearchQuery::simple("xyzzynova protocol", now));
    assert_eq!(before.hits.first().map(|h| h.doc_id), Some(noisy_dup));

    // Add live Navboost feedback (VoteUp + Cite on canonical, Skip on noisy_dup) & co-change edges
    let qsig = query_signature("Protocol XYZZYNOVA!");
    engine.record_vote(now - 60_000, ActorKind::Human, "Protocol XYZZYNOVA!", canonical, true);
    engine.record_event(SignalEvent {
        ts_ms: now - 30_000,
        actor: ActorKind::Llm,
        kind: EventKind::Cite,
        doc_id: canonical,
        query_sig: Some(qsig),
    });
    engine.record_event(SignalEvent {
        ts_ms: now - 30_000,
        actor: ActorKind::Human,
        kind: EventKind::Skip,
        doc_id: noisy_dup,
        query_sig: Some(qsig),
    });
    engine.add_cochange_group(&[canonical, helper1, helper2], 1.5);

    // After Navboost + co-change signals (zero embeddings!), canonical lifts cleanly to #1
    let after = engine.search(a, &SearchQuery::simple("xyzzynova protocol", now));
    let Some(top) = after.hits.first() else { panic!("expected top hit") };
    assert_eq!(top.doc_id, canonical);
    assert!(top.breakdown.navboost_vote > 0.0);
    assert!(top.breakdown.frecency > 0.0);
    assert!(top.breakdown.graph_authority > after.hits[1].breakdown.graph_authority);
    after.drop_with(a);
    before.drop_with(a);
}

#[test]
fn pagerank_hub_beats_isolated_duplicate_and_ppr_biases_neighborhood() {
    let a = heap();
    let mut engine = SearchEngine::new_in(a);
    let now = 1_700_000_000_000u64;

    // Two lexically identical docs: hub_doc and isolated_doc
    let Ok(isolated_doc) = engine.upsert_doc(DocInput {
        uri: "file://legacy/router.rs",
        namespace: "legacy",
        kind: DocKind::File,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "Request Router"),
            FieldSlice::new(FieldKind::Body, "dispatch http request handler"),
        ],
    }) else { panic!("index test document") };
    let Ok(hub_doc) = engine.upsert_doc(DocInput {
        uri: "file://core/router.rs",
        namespace: "core",
        kind: DocKind::File,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "Request Router"),
            FieldSlice::new(FieldKind::Body, "dispatch http request handler"),
        ],
    }) else { panic!("index test document") };
    // Six callers import/call hub_doc
    for idx in 0..6u32 {
        let mut uri = String::from_str_in("file://core/caller_", a);
        uri.push(char::from_digit(idx, 10).unwrap_or('0'));
        uri.push_str(".rs");
        let Ok(caller) = engine.upsert_doc(DocInput {
            uri: uri.as_str(),
            namespace: "core",
            kind: DocKind::File,
            updated_ms: now,
            fields: &[FieldSlice::new(FieldKind::Body, "delegates incoming traffic")],
        }) else { panic!("index test document") };
        engine.add_edge(Edge { src: caller, dst: hub_doc, kind: EdgeKind::Import, weight: 1.0 });
    }
    // Focal doc in legacy cluster linked to isolated_doc
    let Ok(legacy_focal) = engine.upsert_doc(DocInput {
        uri: "file://legacy/app.rs",
        namespace: "legacy",
        kind: DocKind::File,
        updated_ms: now,
        fields: &[FieldSlice::new(FieldKind::Body, "legacy entry point")],
    }) else { panic!("index test document") };
    engine.add_edge(Edge {
        src: legacy_focal,
        dst: isolated_doc,
        kind: EdgeKind::Call,
        weight: 2.0,
    });

    // Global PageRank: central hub outranks isolated duplicate
    let global_resp = engine.search(a, &SearchQuery::simple("request router", now));
    assert_eq!(global_resp.hits.len(), 2);
    assert_eq!(global_resp.hits[0].doc_id, hub_doc);
    assert!(
        global_resp.hits[0].breakdown.graph_authority
            > global_resp.hits[1].breakdown.graph_authority
    );

    // Personalized PageRank seeded at legacy_focal flips authority toward legacy neighborhood
    let ppr_resp = engine.search(
        a,
        &SearchQuery::simple("request router", now).with_focal_seeds(&[(legacy_focal, 1.0)]),
    );
    assert_eq!(ppr_resp.hits[0].doc_id, isolated_doc);
    assert!(
        ppr_resp.hits[0].breakdown.graph_authority > ppr_resp.hits[1].breakdown.graph_authority
    );

    // Verify bounded co-change cap prevents quadratic edge blowup
    let mut g = EntityGraph::new_in(a);
    let mut huge_commit = [DocId(0); 100];
    for (slot, id) in huge_commit.iter_mut().zip(0u32..) {
        *slot = DocId(id);
    }
    g.add_cochange_group(&huge_commit, 1.0);
    assert_eq!(g.edge_count(), MAX_COCHANGE_GROUP * (MAX_COCHANGE_GROUP - 1));
    ppr_resp.drop_with(a);
    global_resp.drop_with(a);
}

#[test]
fn frecency_exponential_decay_and_bsg1_roundtrip_and_checksum_rejection() {
    let a = heap();
    let mut ledger = SignalLedger::new_in(a);
    let t0 = 1_700_000_000_000u64;
    let hl = DEFAULT_FRECENCY_HALF_LIFE_MS;
    let doc = DocId(42);
    let qsig = query_signature("memory allocator");

    ledger.record_event(SignalEvent {
        ts_ms: t0,
        actor: ActorKind::Human,
        kind: EventKind::Edit,
        doc_id: doc,
        query_sig: None,
    });
    ledger.record_event(SignalEvent {
        ts_ms: t0,
        actor: ActorKind::Llm,
        kind: EventKind::DwellMs(15_000),
        doc_id: doc,
        query_sig: Some(qsig),
    });
    ledger.record_event(SignalEvent {
        ts_ms: t0,
        actor: ActorKind::Human,
        kind: EventKind::Commit,
        doc_id: DocId(7),
        query_sig: None,
    });
    ledger.record_vote(t0, ActorKind::Llm, "memory allocator", doc, true);
    ledger.record_vote(t0, ActorKind::Human, "memory allocator", DocId(7), false);
    ledger.record_event(SignalEvent {
        ts_ms: t0,
        actor: ActorKind::Human,
        kind: EventKind::Open,
        doc_id: DocId(9),
        query_sig: None,
    });
    ledger.record_event(SignalEvent {
        ts_ms: t0,
        actor: ActorKind::Llm,
        kind: EventKind::Cite,
        doc_id: DocId(9),
        query_sig: Some(qsig),
    });
    ledger.record_event(SignalEvent {
        ts_ms: t0,
        actor: ActorKind::Human,
        kind: EventKind::Skip,
        doc_id: DocId(9),
        query_sig: Some(qsig),
    });

    // Exact half-life decay: score(t0 + hl) == 0.5 * score(t0), score(t0 + 2*hl) == 0.25 * score(t0)
    let s0 = ledger.frecency_score(doc, t0, hl);
    let s1 = ledger.frecency_score(doc, t0 + hl, hl);
    let s2 = ledger.frecency_score(doc, t0 + 2 * hl, hl);
    assert!(s0 > 5.0);
    assert!(blaze_math::absf(s1 - s0 * 0.5) < 1e-4);
    assert!(blaze_math::absf(s2 - s0 * 0.25) < 1e-4);

    // BSG1 binary round-trip
    let encoded = ledger.encode_bsg1();
    assert_eq!(encoded.as_slice().get(..4), Some(BSG1_MAGIC.as_slice()));
    assert_eq!(&encoded.as_slice()[4..6], &2u16.to_le_bytes());
    let Ok(decoded) = SignalLedger::decode_bsg1(encoded.as_slice(), a) else { panic!("valid BSG1 decode") };
    assert_eq!(decoded.frecency_score(doc, t0, hl), s0);
    assert!(decoded.navboost_score(qsig, DocId(7), t0, hl) < 0.0);
    assert_eq!(decoded.navboost_score(qsig, DocId(u32::MAX), t0, hl), 0.0);
    assert_eq!(decoded.events(), ledger.events());

    // Bit-flip corruption must fail BLAKE3 checksum
    with alloc = a {
        let mut bytes = cap::Vec::from_slice(encoded.as_slice());
        if let Some(byte) = bytes.get_mut(16) {
            *byte ^= 0x01;
        }
        assert_eq!(
            SignalLedger::decode_bsg1(bytes.as_slice(), a).err(),
            Some(LedgerError::ChecksumMismatch)
        );

        // Invalid magic, truncated, trailing bytes
        bytes.as_mut_slice().copy_from_slice(encoded.as_slice());
        if let Some(b0) = bytes.get_mut(0) {
            *b0 = b'X';
        }
        assert_eq!(
            SignalLedger::decode_bsg1(bytes.as_slice(), a).err(),
            Some(LedgerError::InvalidMagic)
        );
        assert_eq!(
            SignalLedger::decode_bsg1(encoded.as_slice().get(..20).unwrap_or(&[]), a).err(),
            Some(LedgerError::Truncated)
        );
        bytes.as_mut_slice().copy_from_slice(encoded.as_slice());
        bytes.push(0xFF);
        assert_eq!(
            SignalLedger::decode_bsg1(bytes.as_slice(), a).err(),
            Some(LedgerError::TrailingBytes)
        );
    }
}

#[test]
fn heterogeneous_entities_filters_upsert_external_rrf_and_llm_formatters() {
    let a = heap();
    let mut engine = SearchEngine::new_in(a);
    let now = 1_700_000_000_000u64;

    let Ok(file_id) = engine.upsert_doc(DocInput {
        uri: "file://crates/blaze-search/src/engine.rs",
        namespace: "repo",
        kind: DocKind::File,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Path, "crates/blaze-search/src/engine.rs"),
            FieldSlice::new(FieldKind::Body, "multi-signal ranking engine with navboost"),
        ],
    }) else { panic!("index test document") };
    let Ok(msg_id) = engine.upsert_doc(DocInput {
        uri: "slack://eng/1234",
        namespace: "chat",
        kind: DocKind::Message,
        updated_ms: now - 10_000,
        fields: &[
            FieldSlice::new(FieldKind::Author, "alice"),
            FieldSlice::new(FieldKind::Body, "navboost ranking shipped today!"),
        ],
    }) else { panic!("index test document") };
    let Ok(note_id) = engine.upsert_doc(DocInput {
        uri: "note://arch/search",
        namespace: "notes",
        kind: DocKind::Note,
        updated_ms: now - 20_000,
        fields: &[
            FieldSlice::new(FieldKind::Title, "Search Ranking Architecture"),
            FieldSlice::new(FieldKind::Tag, "navboost pagerank"),
        ],
    }) else { panic!("index test document") };
    let Ok(mem_id) = engine.upsert_doc(DocInput {
        uri: "mem://agent/search-prefs",
        namespace: "agent",
        kind: DocKind::Memory,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "User prefers blaze-tab for ranking explain"),
            FieldSlice::new(FieldKind::Body, "Use navboost and pagerank signals"),
        ],
    }) else { panic!("index test document") };

    // Upsert existing URI preserves DocId and replaces stale text cleanly
    let Ok(same_id) = engine.upsert_doc(DocInput {
        uri: "mem://agent/search-prefs",
        namespace: "agent",
        kind: DocKind::Memory,
        updated_ms: now,
        fields: &[
            FieldSlice::new(FieldKind::Title, "User prefers blaze-tab output"),
            FieldSlice::new(FieldKind::Body, "Always emit navboost ranking breakdown"),
        ],
    }) else { panic!("index test document") };
    assert_eq!(same_id, mem_id);
    assert_eq!(engine.doc_count(), 4);
    assert_eq!(engine.doc_by_uri("mem://agent/search-prefs"), Some(mem_id));

    // Heterogeneous query matches all 4 entity kinds
    let external_dense = [(mem_id, 0.95f32), (note_id, 0.70f32)];
    let resp = engine
        .search(
            a,
            &SearchQuery::simple("navboost ranking", now)
                .with_external_scores(&external_dense),
        )
        .with_elapsed_us(42);

    assert_eq!(resp.total_matched, 4);
    assert_eq!(resp.hits.len(), 4);
    assert_eq!(resp.elapsed_us, 42);
    assert_eq!(resp.facets.top_kinds.len(), 4);

    // Every hit's ScoreBreakdown sums to total
    for hit in resp.hits.iter() {
        let b = hit.breakdown;
        let sum = b.lexical
            + b.rrf
            + b.graph_authority
            + b.frecency
            + b.navboost_vote
            + b.recency
            + b.external;
        assert!(blaze_math::absf(sum - b.total) < 1e-4);
        assert!(blaze_math::absf(hit.score - b.total) < 1e-6);
    }

    // Filtered query by DocKind::Message returns only the chat message
    let only_msg = engine.search(
        a,
        &SearchQuery::simple("navboost ranking", now)
            .with_kind(DocKind::Message)
            .with_namespace("chat"),
    );
    assert_eq!(only_msg.total_matched, 1);
    assert_eq!(only_msg.hits[0].doc_id, msg_id);

    // External scorer callback hook works alongside slice scores
    let boosted = engine.search(
        a,
        &SearchQuery::simple("navboost ranking", now)
            .with_external_scorer(&|id| if id == file_id { 10.0 } else { 0.0 }),
    );
    assert_eq!(boosted.hits[0].doc_id, file_id);
    assert!(boosted.hits[0].breakdown.external >= 4.9);

    // Verify blaze-tab, JSON, and --explain formatters produce clean structured output
    let Ok(tab) = resp.format_tab(a) else { panic!("format_tab failed") };
    assert!(tab.as_str().contains("file://crates/blaze-search/src/engine.rs"));
    assert!(tab.as_str().contains("slack://eng/1234"));
    assert!(tab.as_str().contains("[[")); // tabular compression header

    let Ok(json) = resp.format_json(a) else { panic!("format_json failed") };
    assert!(json.as_str().contains("\"total_matched\":4"));
    assert!(json.as_str().contains("\"elapsed_us\":42"));
    assert!(json.as_str().contains("mem://agent/search-prefs"));

    let mut explain = String::new_in(a);
    let Ok(()) = resp.format_explain(&mut explain) else { panic!("format_explain failed") };
    assert!(explain.as_str().contains("matched=4 returned=4 elapsed_us=42"));
    assert!(explain.as_str().contains("nav="));
    assert!(explain.as_str().contains("auth="));
    struct HeaderOnly {
        complete: bool,
    }
    impl core::fmt::Write for HeaderOnly {
        fn write_str(&mut self, text: &str) -> core::fmt::Result {
            if self.complete {
                return Err(core::fmt::Error);
            }
            self.complete = text.contains('\n');
            Ok(())
        }
    }
    let mut sink = HeaderOnly { complete: false };
    assert_eq!(resp.format_explain(&mut sink), Err(core::fmt::Error));
    boosted.drop_with(a);
    only_msg.drop_with(a);
    resp.drop_with(a);
}

#[test]
fn unicode_word_boundaries_preserve_source_offsets_and_cjk_pairs() {
    let input = "nai\u{308}ve،Ｆｏｏ＿Ｂａｒ";
    let mut count = 0;
    for_each_token(input, |term, start, end, _| {
        let expected = [
            ("naive", "nai\u{308}ve"), ("foo", "Ｆｏｏ"), ("bar", "Ｂａｒ"),
            ("foo_bar", "Ｆｏｏ＿Ｂａｒ"),
        ];
        assert_eq!((term, &input[start..end]), expected[count]);
        count += 1;
    });
    assert_eq!(count, 4);
    assert_eq!(query_signature(input), query_signature("naïve Foo_Bar"));

    let mut run = String::from_str_in("", heap());
    for _ in 0..128 {
        run.push('山');
    }
    run.push_str("𠀀川");
    let mut pairs = 0;
    for_each_token(run.as_str(), |term, start, end, script| {
        assert_eq!(script, ScriptKind::Han);
        assert_eq!(term, &run.as_str()[start..end]);
        assert_eq!(term.chars().count(), 2);
        if pairs == 127 {
            assert_eq!(term, "山𠀀");
        }
        pairs += 1;
    });
    assert_eq!(pairs, 129);

    let mut long = String::from_str_in("", heap());
    for _ in 0..255 {
        long.push('a');
    }
    long.push_str("βz");
    let clipped = collect_tokens(long.as_str());
    assert_eq!(clipped.len(), 1);
    assert_eq!(clipped[0].as_str(), &long.as_str()[..255]);
}

#[test]
fn acronym_lookahead_ignores_accents_without_shifting_source_offsets() {
    for text in ["HTTPÉcole", "HTTPE\u{301}cole", "HTTPE\u{301}\u{308}cole"] {
        let expected = [("http", 0, 4), ("ecole", 4, text.len()), ("httpecole", 0, text.len())];
        let mut count = 0;
        for_each_token(text, |term, start, end, _| {
            assert_eq!((term, start, end), expected[count]);
            count += 1;
        });
        assert_eq!(count, expected.len());
    }
}

#[test]
fn folded_tokens_supply_cross_accent_trigrams_for_unicode_indexes() {
    for text in ["naive", "naïve", "nai\u{308}ve"] {
        let tokens = collect_tokens(text);
        assert_eq!(tokens.len(), 1);
        let mut trigrams = tokens[0].as_str().as_bytes().windows(3);
        assert_eq!(trigrams.next(), Some(b"nai".as_slice()));
        assert_eq!(trigrams.next(), Some(b"aiv".as_slice()));
        assert_eq!(trigrams.next(), Some(b"ive".as_slice()));
        assert_eq!(trigrams.next(), None);
    }
}

#[test]
fn legacy_bsg1_validates_votes_but_keeps_only_frecency_events() {
    let a = heap();
    let mut ledger = SignalLedger::new_in(a);
    ledger.record_vote(1, ActorKind::Human, "search", DocId(7), true);
    let edit = SignalEvent {
        ts_ms: 2,
        actor: ActorKind::Human,
        kind: EventKind::Edit,
        doc_id: DocId(7),
        query_sig: None,
    };
    ledger.record_event(edit);
    ledger.record_vote(3, ActorKind::Llm, "search", DocId(7), false);
    let open = SignalEvent { ts_ms: 4, kind: EventKind::Open, ..edit };
    ledger.record_event(open);
    let mut bytes = ledger.encode_bsg1();
    let body_len = bytes.len() - blaze_blake3::OUT_LEN;
    let (body, checksum) = bytes.as_mut_slice().split_at_mut(body_len);
    body[4..6].copy_from_slice(&1u16.to_le_bytes());
    checksum.copy_from_slice(&blaze_blake3::hash(body));
    let Ok(decoded) = SignalLedger::decode_bsg1(bytes.as_slice(), a) else { panic!("valid v1 ledger") };
    assert_eq!(decoded.events(), &[edit, open]);
    let upgraded = decoded.encode_bsg1();
    assert_eq!(&upgraded.as_slice()[4..6], &2u16.to_le_bytes());

    // The first vote's event tag follows the 12-byte header, timestamp, doc ID and actor.
    bytes.as_mut_slice()[12 + 13] = 99;
    assert_eq!(
        SignalLedger::decode_bsg1(bytes.as_slice(), a).err(),
        Some(LedgerError::ChecksumMismatch)
    );
    let (body, checksum) = bytes.as_mut_slice().split_at_mut(body_len);
    checksum.copy_from_slice(&blaze_blake3::hash(body));
    assert_eq!(
        SignalLedger::decode_bsg1(bytes.as_slice(), a).err(),
        Some(LedgerError::UnknownEventTag(99))
    );
}

#[test]
fn bsg1_rejects_unknown_versions() {
    let a = heap();
    let mut bytes = SignalLedger::new_in(a).encode_bsg1();
    let body_len = bytes.len() - blaze_blake3::OUT_LEN;
    for version in [0u16, 3, 99] {
        let (body, checksum) = bytes.as_mut_slice().split_at_mut(body_len);
        body[4..6].copy_from_slice(&version.to_le_bytes());
        checksum.copy_from_slice(&blaze_blake3::hash(body));
        assert_eq!(
            SignalLedger::decode_bsg1(bytes.as_slice(), a).err(),
            Some(LedgerError::UnsupportedVersion(version))
        );
    }
}

#[test]
fn overflow_distinguishes_short_tokens_with_equal_fnv_moments() {
    let signature = |suffix: &str| {
        let mut query = String::from_str_in("", heap());
        // Fill the exact set with 64 distinct tokens before the suffix.
        for n in 0u8..64 {
            query.push(char::from(b'0' + n / 10));
            query.push(char::from(b'0' + n % 10));
            query.push(' ');
        }
        query.push_str(suffix);
        query_signature(query.as_str())
    };
    assert_ne!(signature("m n h k"), signature("l o i j"));
    assert_eq!(signature("m n h k"), signature("k h n m"));
}

#[test]
fn reordered_long_query_finds_persisted_vote() {
    let a = heap();
    let mut tokens = String::from_str_in("", a);
    for ch in '一'..='乿' {
        tokens.push(ch);
        tokens.push(' ');
    }
    let mut first = String::from_str_in("search ", a);
    first.push_str(tokens.as_str());
    tokens.push_str("search");
    let mut ledger = SignalLedger::new_in(a);
    ledger.record_vote(1, ActorKind::Human, first.as_str(), DocId(7), true);
    let bytes = ledger.encode_bsg1();
    let Ok(loaded) = SignalLedger::decode_bsg1(bytes.as_slice(), a) else { panic!("valid persisted vote") };
    assert!(loaded.navboost_score(query_signature(tokens.as_str()), DocId(7), 1, 100) > 0.0);
}

#[test]
fn external_ranking_counts_one_valid_rank_per_document() {
    let output = heap();
    let mut engine = SearchEngine::new_in(output);
    for uri in ["a", "b", "c"] {
        let Ok(_) = engine.upsert_doc(DocInput {
            uri, namespace: "test", kind: DocKind::Note, updated_ms: 1, fields: &[],
        }) else { panic!("index test document") };
    }
    let a = DocId(0);
    let b = DocId(1);
    let c = DocId(2);
    let clean = [(a, 0.9), (b, 0.7)];
    let noisy = [
        (b, 0.7), (a, 0.8), (a, 0.9), (a, 0.9), (c, f32::NAN),
        (c, f32::INFINITY), (c, -1.0), (c, f32::from_bits(1)), (DocId(99), 1.0),
    ];
    let expected = engine.search(output, &SearchQuery::simple("", 1).with_external_scores(&clean));
    let actual = engine.search(output, &SearchQuery::simple("", 1).with_external_scores(&noisy));
    assert_eq!(actual.total_matched, 2);
    assert_eq!(actual.hits.len(), 2);
    for (hit, reference) in actual.hits.iter().zip(expected.hits.iter()) {
        assert_eq!(hit.doc_id, reference.doc_id);
        assert_eq!(hit.breakdown, reference.breakdown);
        assert!(hit.score.is_finite());
    }
    actual.drop_with(output);
    expected.drop_with(output);
}

#[test]
fn extreme_fusion_keeps_finite_scores_and_stable_id_ties_after_upsert() {
    let output = heap();
    let mut engine = SearchEngine::new_in(output);
    for uri in ["first", "second", "first"] {
        let Ok(_) = engine.upsert_doc(DocInput {
            uri, namespace: "test", kind: DocKind::Note, updated_ms: 1,
            fields: &[FieldSlice::new(FieldKind::Body, "HTTPServer")],
        }) else { panic!("index test document") };
    }
    let branches = [
        QueryBranch::new("http", None, f32::MAX),
        QueryBranch::new("server", None, f32::MAX),
        QueryBranch::new("http", None, f32::NAN),
    ];
    let weights = crate::SignalWeights {
        lexical: f32::MAX, recency: f32::INFINITY, ..crate::SignalWeights::DEFAULT
    };
    let response = engine.search(output, &SearchQuery::multi_branch(&branches, 1)
        .with_weights(weights).with_rrf_k(f32::MAX));
    assert_eq!(response.hits.len(), 2);
    for (i, hit) in response.hits.iter().enumerate() {
        assert_eq!(hit.doc_id.index(), i);
        assert_eq!(hit.score, f32::MAX);
        assert_eq!(hit.breakdown.rrf, f32::MAX);
        assert_eq!(hit.breakdown.recency, 0.0);
        assert_eq!(hit.matched_terms.len(), 2);
    }
    response.drop_with(output);
}

#[test]
fn cochange_group_counts_each_peer_once() {
    let mut graph = EntityGraph::new_in(heap());
    graph.add_cochange_group(&[DocId(2), DocId(1), DocId(1), DocId(0)], 1.0);
    let mut reference = EntityGraph::new_in(heap());
    reference.add_cochange_group(&[DocId(0), DocId(1), DocId(2)], 1.0);
    assert_eq!(graph.edges(), reference.edges());
    assert_eq!(graph.edge_count(), 6);
}

#[test]
fn parallel_edges_preserve_small_contributions_and_dangling_mass() {
    let mut graph = EntityGraph::new_in(heap());
    let edge = Edge { src: DocId(0), dst: DocId(1), kind: EdgeKind::Link, weight: 1.0 };
    for weight in [0.0, -1.0, f32::NAN, f32::INFINITY] {
        graph.add_edge(Edge { weight, ..edge });
    }
    graph.add_edge(Edge { dst: DocId(0), ..edge });
    assert_eq!(graph.edge_count(), 0);
    with alloc = heap() {
        let single = graph.compute_pagerank(1, f32::NAN, 10, 0.0);
        assert_eq!(single.as_slice(), &[1.0]);

        graph.add_edge(edge);
        for _ in 0..1024 {
            graph.add_edge(Edge { weight: 1.0 / 67_108_864.0, ..edge });
        }
        // Two dangling documents redistribute 2/3 of the initial mass evenly.
        // At d = 0.75 the normalized base is 0.75, with another 0.75 at doc 1.
        let first = graph.compute_pagerank(3, 0.75, 1, 0.0);
        assert_eq!(first.len(), 3);
        for (&rank, target) in first.iter().zip([0.75, 1.5, 0.75]) {
            assert!(blaze_math::absf(rank - target) < 1e-6);
        }
        let mut reference = EntityGraph::new_in(heap());
        reference.add_edge(edge);
        for damping in [f32::MAX, -1.0, f32::NAN, 0.85] {
            let ranks = graph.compute_pagerank(3, damping, 50, 0.0);
            let expected = reference.compute_pagerank(3, damping, 50, 0.0);
            assert_eq!(ranks.len(), 3);
            assert_eq!(expected.len(), 3);
            for (&rank, &target) in ranks.iter().zip(expected.iter()) {
                assert!(blaze_math::absf(rank - target) < 1e-6);
            }
            assert!(ranks.iter().all(|r| r.is_finite() && *r >= 0.0));
        }
    }
}

#[test]
fn repeated_multiscript_queries_keep_stable_scores_and_offsets() {
    let a = heap();
    let mut engine = SearchEngine::new_in(a);
    let text = "café שלום \u{30000}中";
    assert!(engine.upsert_doc(DocInput {
        uri: "unicode", namespace: "test", kind: DocKind::Note, updated_ms: 0,
        fields: &[
            FieldSlice::new(FieldKind::Body, text),
            FieldSlice::new(FieldKind::Title, "café"),
        ],
    }).is_ok());
    let mut repeated = String::new_in(a);
    for _ in 0..1024 {
        repeated.push_str("\u{30000}中 שלום cafe\u{301} 🦀\u{10ffff} ");
    }
    let expected = engine.search(a, &SearchQuery::simple(text, 0));
    let actual = engine.search(a, &SearchQuery::simple(repeated.as_str(), 0));
    assert_eq!(actual.total_matched, 1);
    assert_eq!(actual.hits.len(), 1);
    for hit in actual.hits.iter() {
        assert_eq!(hit.matched_terms.len(), 3);
        assert_eq!(Some(hit.score), expected.hits.first().map(|h| h.score));
    }
    assert_eq!(query_signature(text), query_signature(repeated.as_str()));
    let mut han_span = None;
    for_each_token(text, |token, start, end, script| {
        if script == ScriptKind::Han {
            assert!(han_span.is_none());
            assert_eq!(text.get(start..end), Some(token));
            han_span = Some((start, end));
        }
    });
    assert_eq!(han_span, Some(("café שלום ".len(), text.len())));
    assert_eq!(ScriptKind::classify_char('\u{31350}'), ScriptKind::Han);
    actual.drop_with(a);
    expected.drop_with(a);
    let empty = engine.search(a, &SearchQuery::simple(" \t\n\u{3000}", 0));
    assert_eq!(empty.total_matched, 0);
    empty.drop_with(a);
}

#[test]
fn nested_word_splits_keep_absolute_utf8_offsets() {
    let input = "山 Foo＿parseHTTPServer!";
    let mut expected = [
        ("山", 0, 3),
        ("foo", 4, 7),
        ("parse", 10, 15),
        ("http", 15, 19),
        ("server", 19, 25),
        ("parsehttpserver", 10, 25),
        ("foo_parsehttpserver", 4, 25),
    ].into_iter();
    for_each_token(input, |term, start, end, _| {
        assert_eq!(expected.next(), Some((term, start, end)));
    });
    assert_eq!(expected.next(), None);
}

#[test]
fn score_rounding_at_subnormal_boundaries() {
    for (bits, expected) in [
        (0x3690_0000_0000_0000, 0),
        (0x3690_0000_0000_0001, 1),
        (0x3800_0000_0000_0000, 0x0040_0000),
        (0x3810_0000_0000_0000, 0x0080_0000),
        (0x3820_0000_0000_0000, 0x0100_0000),
        (0x3fff_ffff_ffff_ffff, 0x4000_0000),
        (0xc7ef_ffff_ffff_ffff, 0xff80_0000),
    ] {
        assert_eq!(crate::f64_to_f32(f64::from_bits(bits)).to_bits(), expected);
    }
}

#[test]
fn bad_second_record_releases_the_partial_ledger() {
    let mut ledger = SignalLedger::new_in(heap());
    let event = SignalEvent { ts_ms: 1, actor: ActorKind::Human, kind: EventKind::Edit, doc_id: DocId(7), query_sig: None };
    ledger.record_event(event);
    ledger.record_event(SignalEvent { ts_ms: 2, ..event });
    let mut bytes = ledger.encode_bsg1();
    let body_len = bytes.len() - blaze_blake3::OUT_LEN;
    let (body, checksum) = bytes.as_mut_slice().split_at_mut(body_len);
    // Event tag in the second 28-byte record after the 12-byte header.
    body[12 + 28 + 13] = 99;
    checksum.copy_from_slice(&blaze_blake3::hash(body));

    let counting = blaze_own::testing::Counting::new(heap());
    assert_eq!(SignalLedger::decode_bsg1(bytes.as_slice(), &counting).err(), Some(LedgerError::UnknownEventTag(99)));
    counting.check().unwrap();
}
