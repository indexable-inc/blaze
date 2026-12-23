//! Generic multi-signal [`SearchEngine`], multi-branch cross-language RRF, and LLM-first
//! structured output (`blaze-data::Value`, `blaze-tab`, `blaze-json`, and `--explain`).

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;

use blaze_data::{ArrayBuilder, Int, Map as DataMap, ToValue, Value};
use blaze_hash::cap::{Map, OrderMap, OrderSet};
use blaze_own::cap::{self, BrandedVec};
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, Erased, LinearGuard, String, replace_linear};

use crate::graph::{EntityGraph, authority_boost};
use crate::model::{ActorKind, DocId, DocInput, DocKind, Edge, FieldKind, SignalEvent};
use crate::{narrow, u64_to_f64};
use crate::normalize::{ScriptKind, dominant_script_from_counts, for_each_token};
use crate::signals::{
    DEFAULT_FRECENCY_HALF_LIFE_MS, DEFAULT_NAVBOOST_HALF_LIFE_MS, SignalLedger, decay_factor,
    query_signature,
};

/// Default Reciprocal Rank Fusion smoothing constant $k$.
pub const DEFAULT_RRF_K: f32 = 60.0;

// Bound eager reservations independently of the number of results emitted.
const MAX_INITIAL_ROWS: usize = 4096;

/// Default half-life for document recency decay (30 days in milliseconds).
pub const DEFAULT_RECENCY_HALF_LIFE_MS: u64 = 30 * 24 * 60 * 60 * 1000;

/// BM25F term-frequency saturation parameter.
const BM25_K1: f32 = 1.2;

/// BM25F field-length normalization parameter.
const BM25_B: f32 = 0.75;

/// Default PageRank damping factor.
const DEFAULT_PAGERANK_DAMPING: f32 = 0.85;

/// Default maximum PageRank power-iteration rounds.
const DEFAULT_PAGERANK_ITERS: usize = 30;

/// Default PageRank convergence L1 epsilon.
const DEFAULT_PAGERANK_EPS: f32 = 1e-5;

/// Single branch of a multi-branch (e.g. cross-language LLM-expanded) search query.
#[derive(Clone, Copy, Debug)]
pub struct QueryBranch<'a> {
    pub terms: &'a str,
    pub lang_hint: Option<&'a str>,
    pub weight: f32,
}

impl<'a> QueryBranch<'a> {
    /// Creates a query branch with an optional language hint and weight.
    #[inline]
    pub const fn new(terms: &'a str, lang_hint: Option<&'a str>, weight: f32) -> Self {
        Self { terms, lang_hint, weight }
    }
}

/// Signal fusion weights for [`SearchQuery`].
/// A non-finite weight disables that signal.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SignalWeights {
    pub lexical: f32,
    pub graph_authority: f32,
    pub frecency: f32,
    pub navboost_vote: f32,
    pub recency: f32,
    pub external: f32,
}

impl SignalWeights {
    /// Balanced 2040 multi-signal default weights.
    pub const DEFAULT: Self = Self {
        lexical: 1.0,
        graph_authority: 0.45,
        frecency: 0.35,
        navboost_vote: 0.65,
        recency: 0.15,
        external: 0.50,
    };
}

impl Default for SignalWeights {
    #[inline]
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Generic multi-signal search request supporting single queries, multi-branch cross-language
/// LLM queries, facet filters, Personalized PageRank seeds, and plug-in external scores.
pub struct SearchQuery<'a> {
    pub text: &'a str,
    pub branches: &'a [QueryBranch<'a>],
    pub kind: Option<DocKind>,
    pub namespace: Option<&'a str>,
    pub script: Option<ScriptKind>,
    pub now_ms: u64,
    pub limit: usize,
    pub rrf_k: f32,
    pub weights: SignalWeights,
    pub frecency_half_life_ms: u64,
    pub navboost_half_life_ms: u64,
    pub recency_half_life_ms: u64,
    pub focal_seeds: &'a [(DocId, f32)],
    /// One dense ranking. Only the strongest positive normal score per document counts.
    pub external_scores: Option<&'a [(DocId, f32)]>,
    pub external_scorer: Option<&'a dyn Fn(DocId) -> f32>,
}

impl<'a> SearchQuery<'a> {
    /// Constructs a single-query search with balanced multi-signal defaults.
    pub const fn simple(text: &'a str, now_ms: u64) -> Self {
        Self {
            text,
            branches: &[],
            kind: None,
            namespace: None,
            script: None,
            now_ms,
            limit: 20,
            rrf_k: DEFAULT_RRF_K,
            weights: SignalWeights::DEFAULT,
            frecency_half_life_ms: DEFAULT_FRECENCY_HALF_LIFE_MS,
            navboost_half_life_ms: DEFAULT_NAVBOOST_HALF_LIFE_MS,
            recency_half_life_ms: DEFAULT_RECENCY_HALF_LIFE_MS,
            focal_seeds: &[],
            external_scores: None,
            external_scorer: None,
        }
    }

    /// Constructs a multi-branch (e.g. cross-language LLM) RRF search query.
    pub const fn multi_branch(branches: &'a [QueryBranch<'a>], now_ms: u64) -> Self {
        Self {
            text: "",
            branches,
            kind: None,
            namespace: None,
            script: None,
            now_ms,
            limit: 20,
            rrf_k: DEFAULT_RRF_K,
            weights: SignalWeights::DEFAULT,
            frecency_half_life_ms: DEFAULT_FRECENCY_HALF_LIFE_MS,
            navboost_half_life_ms: DEFAULT_NAVBOOST_HALF_LIFE_MS,
            recency_half_life_ms: DEFAULT_RECENCY_HALF_LIFE_MS,
            focal_seeds: &[],
            external_scores: None,
            external_scorer: None,
        }
    }

    #[inline]
    pub const fn with_limit(mut self, limit: usize) -> Self {
        self.limit = limit;
        self
    }

    #[inline]
    pub const fn with_kind(mut self, kind: DocKind) -> Self {
        self.kind = Some(kind);
        self
    }

    #[inline]
    pub const fn with_namespace(mut self, namespace: &'a str) -> Self {
        self.namespace = Some(namespace);
        self
    }

    #[inline]
    pub const fn with_script(mut self, script: ScriptKind) -> Self {
        self.script = Some(script);
        self
    }

    #[inline]
    pub const fn with_weights(mut self, weights: SignalWeights) -> Self {
        self.weights = weights;
        self
    }

    #[inline]
    pub const fn with_rrf_k(mut self, rrf_k: f32) -> Self {
        self.rrf_k = rrf_k;
        self
    }

    #[inline]
    pub const fn with_focal_seeds(mut self, seeds: &'a [(DocId, f32)]) -> Self {
        self.focal_seeds = seeds;
        self
    }

    #[inline]
    pub const fn with_external_scores(mut self, scores: &'a [(DocId, f32)]) -> Self {
        self.external_scores = Some(scores);
        self
    }

    #[inline]
    pub const fn with_external_scorer(mut self, scorer: &'a dyn Fn(DocId) -> f32) -> Self {
        self.external_scorer = Some(scorer);
        self
    }
}

/// Transparent additive per-signal breakdown explaining why a hit ranked where it did.
///
/// Components and their total saturate at the finite bounds of `f32`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ScoreBreakdown {
    pub lexical: f32,
    pub rrf: f32,
    pub graph_authority: f32,
    pub frecency: f32,
    pub navboost_vote: f32,
    pub recency: f32,
    pub external: f32,
    pub total: f32,
}

/// Single ranked search hit with transparent signal breakdown and matched normalized terms.
#[blaze::linear]
pub struct SearchHit {
    pub doc_id: DocId,
    pub uri: cap::String,
    pub namespace: cap::String,
    pub kind: DocKind,
    pub script: ScriptKind,
    pub score: f32,
    pub breakdown: ScoreBreakdown,
    pub matched_terms: cap::Vec<cap::String>,
}

/// Facet bucket label and match count.
#[blaze::linear]
pub struct FacetCount {
    pub label: cap::String,
    pub count: usize,
}

/// Aggregated facets over all documents matching a query (before `limit` truncation).
#[blaze::linear]
pub struct SearchFacets {
    pub top_kinds: cap::Vec<FacetCount>,
    pub top_namespaces: cap::Vec<FacetCount>,
    pub top_scripts: cap::Vec<FacetCount>,
}

/// Complete typed search response with hits, facets, match count, and LLM-first formatters.
#[blaze::linear]
pub struct SearchResponse {
    pub hits: cap::Vec<SearchHit>,
    pub facets: SearchFacets,
    pub total_matched: usize,
    pub elapsed_us: u64,
}

impl<'a> DropWith<Alloc<'a>> for SearchHit {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.uri.drop_with(alloc);
        self.namespace.drop_with(alloc);
        self.matched_terms.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for FacetCount {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.label.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for SearchFacets {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.top_kinds.drop_with_alloc_elems(alloc);
        self.top_namespaces.drop_with_alloc_elems(alloc);
        self.top_scripts.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for SearchResponse {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.hits.drop_with_alloc_elems(alloc);
        self.facets.drop_with(alloc);
    }
}

impl SearchResponse {
    /// Stamps caller-measured execution time (preserving sans-IO determinism inside [`SearchEngine`]).
    #[inline]
    #[blaze::consumes]
    pub fn with_elapsed_us(mut self, elapsed_us: u64) -> Self {
        self.elapsed_us = elapsed_us;
        self
    }

    /// Formats the search response as compact LLM-first `blaze-tab` text.
    pub fn format_tab<'a>(
        &self,
        alloc: Alloc<'a>,
    ) -> Result<String<Alloc<'a>>, blaze_tab::WriteError<Alloc<'a>>> {
        let value = self.to_value(alloc);
        blaze_tab::write_pretty(&value, alloc)
    }

    /// Formats the search response as deterministic RFC 8259 JSON text.
    pub fn format_json<A: Allocator + Clone>(&self, alloc: A) -> Result<String<A>, blaze_json::WriteError<A>> {
        let value = self.to_value(alloc.clone());
        blaze_json::to_string_in(&value, blaze_json::WriteOptions::COMPACT, alloc)
    }

    /// Formats a human- and LLM-readable `--explain` report detailing every signal contribution.
    pub fn format_explain(&self, out: &mut impl fmt::Write) -> fmt::Result {
        writeln!(
            out,
            "matched={} returned={} elapsed_us={}",
            self.total_matched,
            self.hits.len(),
            self.elapsed_us
        )?;
        for (rank, hit) in (1usize..).zip(self.hits.iter()) {
            let b = hit.breakdown;
            write!(
                out,
                "#{rank} [{kind}|{script}] {uri} (ns={ns}, id={id}) total={total:.4} \
                 [lex={lex:.4} rrf={rrf:.4} auth={auth:.4} frec={frec:.4} nav={nav:.4} rec={rec:.4} ext={ext:.4}] terms=",
                kind = hit.kind.as_str(),
                script = hit.script.as_str(),
                uri = hit.uri.as_str(),
                ns = hit.namespace.as_str(),
                id = hit.doc_id.0,
                total = b.total,
                lex = b.lexical,
                rrf = b.rrf,
                auth = b.graph_authority,
                frec = b.frecency,
                nav = b.navboost_vote,
                rec = b.recency,
                ext = b.external,
            )?;
            for (ti, term) in hit.matched_terms.iter().enumerate() {
                if ti > 0 {
                    out.write_char(',')?;
                }
                out.write_str(term.as_str())?;
            }
            out.write_char('\n')?;
        }
        Ok(())
    }

    /// Converts hits and facets into structured values in the wire allocator.
    pub fn to_value<B: Allocator + Clone>(&self, alloc: B) -> Value<B> {
        let mut root = DataMap::new_in(alloc.clone());
        root.insert(
            String::from_str_in("total_matched", alloc.clone()),
            Value::Int(Int::from_u64(u64::try_from(self.total_matched).unwrap_or(u64::MAX))),
        );
        root.insert(
            String::from_str_in("elapsed_us", alloc.clone()),
            Value::Int(Int::from_u64(self.elapsed_us)),
        );

        let mut hits_list = ArrayBuilder::with_capacity(self.hits.len().min(MAX_INITIAL_ROWS), alloc.clone());
        for hit in self.hits.iter() {
            let mut row = DataMap::new_in(alloc.clone());
            row.insert(
                String::from_str_in("doc_id", alloc.clone()),
                Value::Int(Int::from_u64(u64::from(hit.doc_id.0))),
            );
            row.insert(
                String::from_str_in("uri", alloc.clone()),
                Value::Text(String::from_str_in(hit.uri.as_str(), alloc.clone())),
            );
            row.insert(
                String::from_str_in("namespace", alloc.clone()),
                Value::Text(String::from_str_in(hit.namespace.as_str(), alloc.clone())),
            );
            row.insert(
                String::from_str_in("kind", alloc.clone()),
                Value::Text(String::from_str_in(hit.kind.as_str(), alloc.clone())),
            );
            row.insert(
                String::from_str_in("script", alloc.clone()),
                Value::Text(String::from_str_in(hit.script.as_str(), alloc.clone())),
            );
            row.insert(
                String::from_str_in("score", alloc.clone()),
                Value::Float(round4(hit.score)),
            );
            row.insert(
                String::from_str_in("lexical", alloc.clone()),
                Value::Float(round4(hit.breakdown.lexical)),
            );
            row.insert(
                String::from_str_in("rrf", alloc.clone()),
                Value::Float(round4(hit.breakdown.rrf)),
            );
            row.insert(
                String::from_str_in("authority", alloc.clone()),
                Value::Float(round4(hit.breakdown.graph_authority)),
            );
            row.insert(
                String::from_str_in("frecency", alloc.clone()),
                Value::Float(round4(hit.breakdown.frecency)),
            );
            row.insert(
                String::from_str_in("navboost", alloc.clone()),
                Value::Float(round4(hit.breakdown.navboost_vote)),
            );
            row.insert(
                String::from_str_in("recency", alloc.clone()),
                Value::Float(round4(hit.breakdown.recency)),
            );
            row.insert(
                String::from_str_in("external", alloc.clone()),
                Value::Float(round4(hit.breakdown.external)),
            );

            let mut terms =
                ArrayBuilder::with_capacity(hit.matched_terms.len().min(MAX_INITIAL_ROWS), alloc.clone());
            for t in hit.matched_terms.iter() {
                terms.push_value(Value::Text(String::from_str_in(t.as_str(), alloc.clone())));
            }
            row.insert(
                String::from_str_in("matched_terms", alloc.clone()),
                terms.build(),
            );
            hits_list.push_value(Value::Map(row));
        }
        root.insert(String::from_str_in("hits", alloc.clone()), hits_list.build());

        let mut facets_map = DataMap::new_in(alloc.clone());
        facets_map.insert(
            String::from_str_in("top_kinds", alloc.clone()),
            facets_to_value_in(&self.facets.top_kinds, alloc.clone()),
        );
        facets_map.insert(
            String::from_str_in("top_namespaces", alloc.clone()),
            facets_to_value_in(&self.facets.top_namespaces, alloc.clone()),
        );
        facets_map.insert(
            String::from_str_in("top_scripts", alloc.clone()),
            facets_to_value_in(&self.facets.top_scripts, alloc.clone()),
        );
        root.insert(String::from_str_in("facets", alloc), Value::Map(facets_map));

        Value::Map(root)
    }
}

impl<A: Allocator + Clone> ToValue<A> for SearchResponse {
    fn to_value(&self, alloc: A) -> Value<A> {
        SearchResponse::to_value(self, alloc)
    }
}

fn facets_to_value_in<B: Allocator + Clone>(
    facets: &[FacetCount],
    alloc: B,
) -> Value<B> {
    let mut list = ArrayBuilder::with_capacity(facets.len().min(MAX_INITIAL_ROWS), alloc.clone());
    for fc in facets {
        let mut m = DataMap::new_in(alloc.clone());
        m.insert(
            String::from_str_in("label", alloc.clone()),
            Value::Text(String::from_str_in(fc.label.as_str(), alloc.clone())),
        );
        m.insert(
            String::from_str_in("count", alloc.clone()),
            Value::Int(Int::from_u64(u64::try_from(fc.count).unwrap_or(u64::MAX))),
        );
        list.push_value(Value::Map(m));
    }
    list.build()
}

#[inline]
fn round4(x: f32) -> f64 {
    if !x.is_finite() {
        return 0.0;
    }
    blaze_math::round(f64::from(x) * 10_000.0) / 10_000.0
}

#[inline]
fn signed_log1p(x: f32) -> f32 {
    if !x.is_finite() || x == 0.0 {
        return 0.0;
    }
    let mag = blaze_math::lnf(1.0 + blaze_math::absf(x));
    if x < 0.0 { -mag } else { mag }
}

/// The index cannot allocate storage, assign an ID or represent a posting offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexError {
    Allocation(AllocFailure),
    DocumentIndex(core::num::TryFromIntError),
    TermIndex(core::num::TryFromIntError),
    DocumentIdsExhausted,
    TermIdsExhausted,
}

/// Inverted-index posting storing per-field term frequencies for BM25F.
#[derive(Clone, Copy, Debug)]
struct Posting {
    doc_id: DocId,
    field_tf: [u16; FieldKind::COUNT],
    // Backlink into this document's indexed_terms for constant-time swap removal.
    doc_slot: u32,
}

/// Indexed document metadata + owned term list for clean O(doc_terms) re-indexing on upsert.
struct DocRecord {
    namespace: cap::String,
    kind: DocKind,
    script: ScriptKind,
    updated_ms: u64,
    field_lengths: [u32; FieldKind::COUNT],
    // (term ID, slot in that term's posting list)
    indexed_terms: cap::Vec<(u32, u32)>,
}

// Own the index buffers independently so callers can still move out graph or ledger.
struct InvertedIndex<A: Allocator> {
    // Both collections append in DocId order. Replacements update records in place.
    doc_ids: OrderMap<cap::String, DocId>,
    docs: cap::Vec<DocRecord>,
    terms: OrderMap<cap::String, u32>,
    postings: cap::Vec<cap::Vec<Posting>>,
    total_field_lengths: [u64; FieldKind::COUNT],
    alloc: A,
}

impl<A: Allocator> Drop for InvertedIndex<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        let alloc = owner.handle();
        while let Some(doc) = self.docs.pop() {
            doc.namespace.drop_with(alloc);
            doc.indexed_terms.drop_with(alloc);
        }
        replace_linear(&mut self.docs, cap::Vec::new()).drop_with(alloc);
        while let Some((uri, _)) = self.doc_ids.pop() {
            uri.drop_with(alloc);
        }
        replace_linear(&mut self.doc_ids, OrderMap::new()).drop_with(alloc);
        while let Some((term, _)) = self.terms.pop() {
            term.drop_with(alloc);
        }
        replace_linear(&mut self.terms, OrderMap::new()).drop_with(alloc);
        replace_linear(&mut self.postings, cap::Vec::new()).drop_with_alloc_elems(alloc);
    }
}

/// Candidate accumulator during a search query.
struct CandidateAcc<T> {
    lexical_raw: f64,
    rrf_raw: f64,
    external_raw: f32,
    matched_term_ids: T,
}

/// Generic, multi-signal, cross-script search engine.
///
/// Combines BM25F lexical scoring, multi-branch cross-language RRF, sparse PageRank /
/// Personalized PageRank authority, exponentially decayed behavioral frecency & dwell time,
/// live Navboost query-document voting, document recency, and optional external/dense scores.
pub struct SearchEngine<A: Allocator + Clone> {
    index: InvertedIndex<A>,
    pub graph: EntityGraph<A>,
    pub ledger: SignalLedger<A>,
}

impl<A: Allocator + Clone> SearchEngine<A> {
    /// Creates an empty search engine backed by `alloc`.
    pub fn new_in(alloc: A) -> Self {
        Self {
            graph: EntityGraph::new_in(alloc.clone()),
            ledger: SignalLedger::new_in(alloc.clone()),
            index: InvertedIndex {
                doc_ids: OrderMap::new(),
                docs: cap::Vec::new(),
                terms: OrderMap::new(),
                postings: cap::Vec::new(),
                total_field_lengths: [0; FieldKind::COUNT],
                alloc,
            },
        }
    }

    /// Number of indexed documents.
    #[inline]
    pub fn doc_count(&self) -> usize {
        self.index.docs.len()
    }

    /// Looks up a document ID by its URI.
    #[inline]
    pub fn doc_by_uri(&self, uri: &str) -> Option<DocId> {
        self.index.doc_ids.get(uri).copied()
    }

    /// Inserts a new document or replaces an existing document with the same URI in place
    /// (preserving its [`DocId`] so graph edges and behavioral events remain attached).
    ///
    /// Allocation refusal or ID exhaustion leaves any previous document searchable.
    pub fn upsert_doc(&mut self, input: DocInput<'_>) -> Result<DocId, IndexError> {
        let existing = self.doc_by_uri(input.uri);
        let doc_id = match existing {
            Some(id) => id,
            None => DocId(
                u32::try_from(self.index.docs.len()).map_err(IndexError::DocumentIndex)?,
            ),
        };
        let initial_terms = self.index.terms.len();
        // Tokenize all fields into per-term per-field counts and track dominant script.
        let scratch = Erased::new(self.index.alloc.clone());
        with alloc = scratch.handle() {
            let mut doc_terms = Map::<u32, [u16; FieldKind::COUNT]>::new();
            let mut field_lengths = [0u32; FieldKind::COUNT];
            let mut script_counts = [0u32; 9];

            let mut failure = None;
            for field in input.fields {
                let f_idx = field.kind.index();
                for ch in field.text.chars() {
                    let sc = ScriptKind::classify_char(ch);
                    if sc != ScriptKind::Other {
                        if let Some(c) = script_counts.get_mut(sc.index()) {
                            *c = c.saturating_add(1);
                        }
                    }
                }
                for_each_token(field.text, |tok, _, _, _| with alloc = scratch.handle() {
                    if failure.is_some() || tok.is_empty() {
                        return;
                    }
                    if let Some(len_slot) = field_lengths.get_mut(f_idx) {
                        *len_slot = len_slot.saturating_add(1);
                    }
                    let term_id = match self.intern_term(tok) {
                        Ok(id) => id,
                        Err(err) => {
                            failure = Some(err);
                            return;
                        }
                    };
                    let counts = match doc_terms.try_entry(term_id) {
                        Ok(entry) => entry.or_insert([0u16; FieldKind::COUNT]),
                        Err(refused) => {
                            failure = Some(IndexError::Allocation(refused.why));
                            return;
                        }
                    };
                    if let Some(c) = counts.get_mut(f_idx) {
                        *c = c.saturating_add(1);
                    }
                });
                if failure.is_some() {
                    break;
                }
            }

            let prepared = match failure {
                Some(err) => Err(err),
                None => self.prepare_doc(&input, doc_id, existing.is_some(), &doc_terms),
            };
            if let Err(error) = prepared {
                // No posting or document has changed. Remove only this attempt's new terms.
                let owner = Erased::new(&self.index.alloc);
                let storage = owner.handle();
                while self.index.terms.len() > initial_terms {
                    let (term, _) = self.index.terms.pop().ok_or(IndexError::TermIdsExhausted)?;
                    term.drop_with(storage);
                    self.index.postings.pop().drop_with(storage);
                }
                return Err(error);
            }
            if let Some(id) = existing {
                self.remove_doc_postings(id)?;
            }
            let index = &mut self.index;
            let owner = Erased::new(&index.alloc);
            let dominant = dominant_script_from_counts(&script_counts);
            for (total, &added) in index.total_field_lengths.iter_mut().zip(field_lengths.iter()) {
                *total = total.saturating_add(u64::from(added));
            }

            let Some(rec) = index.docs.get_mut_at(doc_id.index()) else {
                return Err(IndexError::DocumentIdsExhausted);
            };
            if existing.is_some() {
                with alloc = owner.handle() {
                    rec.namespace.clear();
                    rec.namespace.push_str(input.namespace);
                }
            }
            for (&term_id, &field_tf) in doc_terms.iter() {
                let term_index = usize::try_from(term_id).map_err(IndexError::TermIndex)?;
                let Some(list) = index.postings.get_mut_at(term_index) else {
                    return Err(IndexError::TermIdsExhausted);
                };
                // Each pair is unique and both IDs fit in u32. Neither list contains
                // this pair yet, so each length is strictly below 2^32.
                let doc_slot = u32::try_from(rec.indexed_terms.len())
                    .map_err(IndexError::TermIndex)?;
                let slot = u32::try_from(list.len())
                    .map_err(IndexError::DocumentIndex)?;
                with alloc = owner.handle() {
                    rec.indexed_terms.push((term_id, slot));
                    list.push(Posting { doc_id, field_tf, doc_slot });
                }
            }

            rec.kind = input.kind;
            rec.script = dominant;
            rec.updated_ms = input.updated_ms;
            rec.field_lengths = field_lengths;

            Ok(doc_id)
        }
    }

    // Reserve every destination before detaching the old postings. A failed growth
    // can change spare capacity but cannot change any logical document or backlink.
    fn prepare_doc(
        &mut self,
        input: &DocInput<'_>,
        id: DocId,
        replacing: bool,
        terms: &Map<u32, [u16; FieldKind::COUNT]>,
    ) -> Result<(), IndexError> {
        let index = &mut self.index;
        let owner = Erased::new(&index.alloc);
        with alloc = owner.handle() {
            for (&tid, _) in terms.iter() {
                let at = usize::try_from(tid).map_err(IndexError::TermIndex)?;
                let Some(list) = index.postings.get_mut_at(at) else {
                    return Err(IndexError::TermIdsExhausted);
                };
                list.try_reserve(1).map_err(IndexError::Allocation)?;
            }
            if replacing {
                let Some(rec) = index.docs.get_mut_at(id.index()) else {
                    return Err(IndexError::DocumentIdsExhausted);
                };
                let extra = terms.len().saturating_sub(rec.indexed_terms.len());
                rec.indexed_terms.try_reserve(extra).map_err(IndexError::Allocation)?;
                let bytes = input.namespace.len().saturating_sub(rec.namespace.len());
                rec.namespace.try_reserve(bytes).map_err(IndexError::Allocation)?;
            } else {
                index.doc_ids.try_reserve(1).map_err(IndexError::Allocation)?;
                index.docs.try_reserve(1).map_err(IndexError::Allocation)?;
                let namespace = cap::String::try_from_str(input.namespace)
                    .map_err(IndexError::Allocation)?;
                let indexed_terms = cap::Vec::<(u32, u32)>::try_with_capacity(terms.len())
                    .map_err(IndexError::Allocation)?;
                let uri = cap::String::try_from_str(input.uri).map_err(IndexError::Allocation)?;
                index.doc_ids.insert(uri, id);
                index.docs.push(DocRecord {
                    namespace,
                    kind: input.kind,
                    script: ScriptKind::Other,
                    updated_ms: input.updated_ms,
                    field_lengths: [0; FieldKind::COUNT],
                    indexed_terms,
                });
            }
            Ok(())
        }
    }

    /// Removes old inverted-index postings and field-length totals for `doc_id` before re-indexing.
    fn remove_doc_postings(&mut self, doc_id: DocId) -> Result<(), IndexError> {
        let Some(rec) = self.index.docs.get_mut_at(doc_id.index()) else {
            return Err(IndexError::DocumentIdsExhausted);
        };
        let old_lengths = rec.field_lengths;
        for (total, &sub) in self.index.total_field_lengths.iter_mut().zip(old_lengths.iter()) {
            *total = total.saturating_sub(u64::from(sub));
        }
        loop {
            let Some(rec) = self.index.docs.get_mut_at(doc_id.index()) else {
                return Err(IndexError::DocumentIdsExhausted);
            };
            let Some((term_id, slot)) = rec.indexed_terms.pop() else { break };
            let term_index = usize::try_from(term_id).map_err(IndexError::TermIndex)?;
            let Some(list) = self.index.postings.get_mut_at(term_index) else {
                return Err(IndexError::TermIdsExhausted);
            };
            let index = usize::try_from(slot).map_err(IndexError::DocumentIndex)?;
            if index >= list.len() {
                return Err(IndexError::DocumentIdsExhausted);
            }
            list.remove_swap(index);
            if let Some(moved) = list.get(index) {
                let doc_slot = usize::try_from(moved.doc_slot)
                    .map_err(IndexError::TermIndex)?;
                let Some(moved_rec) = self.index.docs.get_mut_at(moved.doc_id.index()) else {
                    return Err(IndexError::DocumentIdsExhausted);
                };
                let backlink = moved_rec.indexed_terms.get_mut(doc_slot)
                    .ok_or(IndexError::TermIdsExhausted)?;
                backlink.1 = slot;
            }
        }
        Ok(())
    }

    /// Interns a folded term and returns its dense term ID.
    fn intern_term(&mut self, term: &str) -> Result<u32, IndexError> {
        let index = &mut self.index;
        if let Some(&id) = index.terms.get(term) {
            return Ok(id);
        }
        let id = u32::try_from(index.terms.len()).map_err(IndexError::TermIndex)?;
        let owner = Erased::new(&index.alloc);
        with alloc = owner.handle() {
            index.terms.try_reserve(1).map_err(IndexError::Allocation)?;
            index.postings.try_reserve(1).map_err(IndexError::Allocation)?;
            let key = cap::String::try_from_str(term).map_err(IndexError::Allocation)?;
            index.terms.insert(key, id);
            index.postings.push(cap::Vec::new());
        }
        Ok(id)
    }

    /// Adds a directed relationship edge and marks cached PageRank authority dirty.
    #[inline]
    pub fn add_edge(&mut self, edge: Edge) {
        self.graph.add_edge(edge);
    }

    /// Adds a bounded co-change group and marks cached PageRank authority dirty.
    #[inline]
    pub fn add_cochange_group(&mut self, docs: &[DocId], weight: f32) {
        self.graph.add_cochange_group(docs, weight);
    }

    /// Records a raw behavioral signal event in the ledger.
    #[inline]
    pub fn record_event(&mut self, event: SignalEvent) {
        self.ledger.record_event(event);
    }

    /// Records a live query-document thumbs-up/down vote in the ledger.
    #[inline]
    pub fn record_vote(
        &mut self,
        ts_ms: u64,
        actor: ActorKind,
        query: &str,
        doc_id: DocId,
        up: bool,
    ) {
        self.ledger.record_vote(ts_ms, actor, query, doc_id, up);
    }

    /// Recomputes cached global PageRank authority across all indexed documents.
    /// An empty result above the graph's working budget caches uniform authority (1.0).
    pub fn recompute_authority(&mut self) {
        self.graph.refresh_authority(
            self.index.docs.len(),
            DEFAULT_PAGERANK_DAMPING,
            DEFAULT_PAGERANK_ITERS,
            DEFAULT_PAGERANK_EPS,
        );
    }

    /// Returns the cached global PageRank authority for `doc_id` (recomputing lazily if dirty).
    pub fn authority_of(&mut self, doc_id: DocId) -> f32 {
        if self.graph.authority_doc_count != Some(self.index.docs.len()) {
            self.recompute_authority();
        }
        self.graph.authority.get(doc_id.index()).copied().unwrap_or(1.0)
    }

    /// Checks whether `rec` passes the query's optional facet filters.
    #[inline]
    fn matches_filters(rec: &DocRecord, query: &SearchQuery<'_>) -> bool {
        if let Some(kind) = query.kind {
            if rec.kind != kind {
                return false;
            }
        }
        if let Some(ns) = query.namespace {
            if rec.namespace.as_str() != ns {
                return false;
            }
        }
        if let Some(script) = query.script {
            if rec.script != script {
                return false;
            }
        }
        true
    }

    /// Executes a multi-signal search over the indexed corpus.
    /// Release the response with `drop_with` and the same output allocator.
    pub fn search(&mut self, output: Alloc<'_>, query: &SearchQuery<'_>) -> SearchResponse {
        let doc_count = self.index.docs.len();
        if doc_count == 0 {
            return SearchResponse {
                hits: cap::Vec::new(),
                facets: SearchFacets {
                    top_kinds: cap::Vec::new(),
                    top_namespaces: cap::Vec::new(),
                    top_scripts: cap::Vec::new(),
                },
                total_matched: 0,
                elapsed_us: 0,
            };
        }

        // Ensure authority vector is ready (global cached or seed-biased PPR).
        let personalized = !query.focal_seeds.is_empty();
        if !personalized && self.graph.authority_doc_count != Some(doc_count) {
            self.recompute_authority();
        }
        let ranks = if personalized {
            with alloc = output {
                self.graph.personalized_pagerank(
                    doc_count,
                    query.focal_seeds,
                    DEFAULT_PAGERANK_DAMPING,
                    DEFAULT_PAGERANK_ITERS,
                    DEFAULT_PAGERANK_EPS,
                )
            }
        } else {
            cap::Vec::new()
        };
        let authority = if personalized { ranks.as_slice() } else { self.graph.authority.as_slice() };
        let owner = Erased::new(&self.index.alloc);
        BrandedAlloc::scope(&self.index.alloc, |cx| {
            with alloc = owner.handle() { self.rank(query, authority, cx, &output) }
        })
    }

    fn rank(
        &self,
        query: &SearchQuery<'_>,
        authority_slice: &[f32],
        cx: &BrandedAlloc<'_, &A>,
        // By reference, so that only `alloc` can end the maps of this function.
        output: &Alloc<'_>,
    ) -> SearchResponse using alloc: Alloc<'_> {
        let doc_count = self.index.docs.len();
        let single_branch = [QueryBranch::new(query.text, None, 1.0)];
        let branches: &[QueryBranch<'_>] = if !query.branches.is_empty() {
            query.branches
        } else {
            &single_branch
        };

        let rrf_k = if query.rrf_k.is_finite() && query.rrf_k > 0.0 {
            query.rrf_k
        } else {
            DEFAULT_RRF_K
        };

        // Precompute average field lengths across corpus.
        let n_f64 = u64_to_f64(u64::try_from(doc_count).unwrap_or(u64::MAX));
        let mut avg_field_len = [1.0f32; FieldKind::COUNT];
        for (dst, &total) in avg_field_len.iter_mut().zip(self.index.total_field_lengths.iter()) {
            let avg = u64_to_f64(total) / n_f64;
            *dst = if avg > 0.0 { narrow(avg) } else { 1.0 };
        }

        let new_candidate = || CandidateAcc {
            lexical_raw: 0.0,
            rrf_raw: 0.0,
            external_raw: 0.0,
            matched_term_ids: LinearGuard::new(BrandedVec::<u32>::new(), |v| v.drop_with(cx)),
        };
        let mut candidates = Map::<DocId, CandidateAcc<_>>::new();

        // Collect unique query signatures for Navboost lookup across main query + branches.
        let mut query_sigs = OrderSet::new();
        let main_sig = query_signature(query.text);
        if main_sig != 0 {
            query_sigs.insert(main_sig);
        }

        // Filters are shared by all branches. A term's first posting walk therefore
        // records every matching document, even if later branches score it again.
        let mut last_branch = Map::new();
        let mut branch_terms = LinearGuard::new(BrandedVec::new(), |v| v.drop_with(cx));
        let mut ranked = LinearGuard::new(BrandedVec::new(), |v| v.drop_with(cx));
        for (branch_idx, branch) in branches.iter().enumerate() {
            if !branch.weight.is_normal() || branch.weight <= 0.0 {
                continue;
            }
            let b_sig = query_signature(branch.terms);
            if b_sig != 0 {
                query_sigs.insert(b_sig);
            }

            // Collect unique term IDs for this branch.
            branch_terms.clear();
            {
                // Only here, so that one binding can end the maps of this loop.
                let scratch = alloc;
                for_each_token(branch.terms, |tok, _, _, _| with alloc = scratch {
                    if let Some(&tid) = self.index.terms.get(tok) {
                        let previous = last_branch.insert(tid, branch_idx);
                        if previous != Some(branch_idx) {
                            branch_terms.push(cx, (tid, previous.is_none()));
                        }
                    }
                });
            }
            if branch_terms.is_empty() {
                continue;
            }

            // Floating-point sums must visit the same terms in the same
            // order for every permutation of a bag-of-words query.
            branch_terms.sort_unstable_by_key(|entry| entry.0);
            let mut branch_scores = Map::<DocId, f32>::new();

            for &(tid, first_branch) in branch_terms.iter() {
                let term_index = usize::try_from(tid).unwrap_or(usize::MAX);
                let Some(posting_list) = self.index.postings.get(term_index) else {
                    continue;
                };
                if posting_list.is_empty() {
                    continue;
                }
                let df = u64_to_f64(u64::try_from(posting_list.len()).unwrap_or(u64::MAX));
                let idf = narrow(blaze_math::ln(1.0 + (n_f64 - df + 0.5) / (df + 0.5)));

                for posting in posting_list.iter() {
                    let Some(rec) = self.index.docs.get(posting.doc_id.index()) else {
                        continue;
                    };
                    if !Self::matches_filters(rec, query) {
                        continue;
                    }

                    let mut weighted_tf = 0.0f32;
                    for fk in FieldKind::ALL {
                        let fi = fk.index();
                        let tf = posting.field_tf.get(fi).copied().unwrap_or(0);
                        if tf == 0 {
                            continue;
                        }
                        let dl = narrow(f64::from(rec.field_lengths.get(fi).copied().unwrap_or(1)));
                        let avg_dl = avg_field_len.get(fi).copied().unwrap_or(1.0);
                        let norm = 1.0 - BM25_B + BM25_B * (dl / avg_dl);
                        weighted_tf += fk.weight() * (f32::from(tf) / norm);
                    }
                    let term_score =
                        idf * (weighted_tf * (BM25_K1 + 1.0)) / (weighted_tf + BM25_K1);

                    *branch_scores.entry(posting.doc_id).or_insert(0.0) += term_score;

                    if first_branch {
                        let cand = candidates.entry(posting.doc_id).or_insert_with(new_candidate);
                        cand.matched_term_ids.push(cx, tid);
                    }
                }
            }

            // Rank this branch's docs by descending BM25F score (ties broken by DocId ascending).
            ranked.clear();
            ranked.reserve(cx, branch_scores.len().min(MAX_INITIAL_ROWS));
            for (&doc_id, &score) in branch_scores.iter() {
                ranked.push(cx, (doc_id, score));
            }
            ranked.sort_unstable_by(|a, b| {
                cmp_f32_desc(a.1, b.1).then_with(|| a.0.cmp(&b.0))
            });

            for (&(doc_id, bm25f), rank) in ranked.iter().zip(1u64..=u64::MAX) {
                let rank_one = u64_to_f64(rank);
                let weight = f64::from(branch.weight);
                let rrf_contrib = weight / (f64::from(rrf_k) + rank_one);
                if let Some(cand) = candidates.get_mut(&doc_id) {
                    cand.lexical_raw += weight * f64::from(bm25f);
                    cand.rrf_raw += rrf_contrib;
                }
            }
        }

        // Fuse optional external/dense scores (both slice & callback hook).
        if let Some(ext_slice) = query.external_scores {
            ranked.clear();
            ranked.reserve(cx, ext_slice.len().min(doc_count).min(MAX_INITIAL_ROWS));
            for &(doc_id, score) in ext_slice {
                if !score.is_normal() || score <= 0.0 {
                    continue;
                }
                let Some(rec) = self.index.docs.get(doc_id.index()) else {
                    continue;
                };
                if !Self::matches_filters(rec, query) {
                    continue;
                }
                let cand = candidates.entry(doc_id).or_insert_with(new_candidate);
                cand.external_raw = cand.external_raw.max(score);
            }
            // Only distinct documents consume scratch space and rank slots.
            for (&doc_id, cand) in candidates.iter() {
                if cand.external_raw > 0.0 {
                    ranked.push(cx, (doc_id, cand.external_raw));
                }
            }
            ranked.sort_unstable_by(|a, b| {
                cmp_f32_desc(a.1, b.1).then_with(|| a.0.cmp(&b.0))
            });
            for (&(doc_id, score), rank) in ranked.iter().zip(1u64..=u64::MAX) {
                if let Some(cand) = candidates.get_mut(&doc_id) {
                    let rank = u64_to_f64(rank);
                    let ext_rrf = (rrf_k + 1.0) / (rrf_k + narrow(rank));
                    cand.external_raw = blaze_math::lnf(1.0 + score) + ext_rrf;
                }
            }
        }

        drop(ranked);
        drop(branch_terms);

        if let Some(scorer) = query.external_scorer {
            // A callback can observe call order even through an immutable Fn.
            let mut ordered = LinearGuard::new(
                BrandedVec::with_capacity_in(cx, candidates.len().min(MAX_INITIAL_ROWS)),
                |v| v.drop_with(cx),
            );
            for (&doc_id, cand) in candidates.iter_mut() {
                ordered.push(cx, (doc_id, cand));
            }
            ordered.sort_unstable_by_key(|entry| entry.0);
            for (doc_id, cand) in ordered.iter_mut() {
                let s = scorer(*doc_id);
                if s.is_normal() {
                    cand.external_raw += s;
                }
            }
        }

        // Score all candidates and accumulate facet counts across all matches.
        let mut kind_counts = [0usize; 9];
        let mut script_counts = [0usize; 9];
        let mut ns_counts = Map::<&str, usize>::new();

        // Here, because this map belongs to `alloc` and the response to `output`.
        for (&doc_id, _) in candidates.iter() {
            if self.index.doc_ids.get_index(doc_id.index()).is_none() {
                continue;
            }
            let Some(rec) = self.index.docs.get(doc_id.index()) else {
                continue;
            };

            // Facet statistics count each candidate at most once.
            if let Some(c) = kind_counts.get_mut(rec.kind.index()) {
                *c = c.saturating_add(1);
            }
            if let Some(c) = script_counts.get_mut(rec.script.index()) {
                *c = c.saturating_add(1);
            }
            let count = ns_counts.entry(rec.namespace.as_str()).or_insert(0);
            *count = count.saturating_add(1);
        }

        with alloc = *output {
            self.respond(query, authority_slice, rrf_k, &candidates, &query_sigs, &kind_counts, &script_counts, &ns_counts)
        }
    }

    /// The hits and facets of a query. A function of its own, so that a panic finds one allocator to free them with.
    fn respond<T: core::ops::Deref<Target: core::ops::Deref<Target = [u32]>>>(
        &self,
        query: &SearchQuery<'_>,
        authority_slice: &[f32],
        rrf_k: f32,
        candidates: &Map<DocId, CandidateAcc<T>>,
        query_sigs: &OrderSet<u64>,
        kind_counts: &[usize; 9],
        script_counts: &[usize; 9],
        ns_counts: &Map<&str, usize>,
    ) -> SearchResponse using alloc: Alloc<'_> {
        let w = query.weights;
        let mut scored = cap::Vec::with_capacity(candidates.len().min(MAX_INITIAL_ROWS));

        for (&doc_id, cand) in candidates.iter() {
            let Some((uri, _)) = self.index.doc_ids.get_index(doc_id.index()) else {
                continue;
            };
            let Some(rec) = self.index.docs.get(doc_id.index()) else {
                continue;
            };

            let pr = authority_slice.get(doc_id.index()).copied().unwrap_or(1.0);
            let raw_frecency =
                self.ledger
                    .frecency_score(doc_id, query.now_ms, query.frecency_half_life_ms);
            let mut raw_navboost = 0.0f32;
            for &sig in query_sigs.iter() {
                raw_navboost += self.ledger.navboost_score(
                    sig,
                    doc_id,
                    query.now_ms,
                    query.navboost_half_life_ms,
                );
            }
            raw_navboost = raw_navboost.clamp(-5.0, 5.0);
            let raw_recency =
                decay_factor(rec.updated_ms, query.now_ms, query.recency_half_life_ms);

            // Wide products prevent finite branch and signal weights overflowing
            // before the log or cancelling in the sum as infinity - infinity.
            let weighted = |weight: f32, value: f64| {
                if weight.is_finite() { f64::from(weight) * value } else { 0.0 }
            };
            let lexical = weighted(w.lexical, blaze_math::ln(1.0 + cand.lexical_raw));
            let rrf = weighted(w.lexical, cand.rrf_raw * (f64::from(rrf_k) + 1.0));
            let graph_authority = weighted(w.graph_authority, f64::from(authority_boost(pr)));
            let frecency = weighted(w.frecency, f64::from(signed_log1p(raw_frecency)));
            let navboost_vote = weighted(w.navboost_vote, f64::from(raw_navboost));
            let recency = weighted(w.recency, f64::from(raw_recency));
            let external = weighted(w.external, f64::from(cand.external_raw));
            let total = narrow(
                lexical + rrf + graph_authority + frecency + navboost_vote + recency + external,
            );
            // Signed zero and underflow must tie by document ID.
            let total = if total.is_normal() { total } else { 0.0 };

            let mut matched_terms = cap::Vec::with_capacity(cand.matched_term_ids.len().min(MAX_INITIAL_ROWS));
            for &tid in cand.matched_term_ids.iter() {
                if let Some((t, _)) = self.index.terms.get_index(usize::try_from(tid).unwrap_or(usize::MAX)) {
                    matched_terms.push(cap::String::from_str(t.as_str()));
                }
            }
            matched_terms.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));

            scored.push(SearchHit {
                doc_id,
                uri: cap::String::from_str(uri.as_str()),
                namespace: cap::String::from_str(rec.namespace.as_str()),
                kind: rec.kind,
                script: rec.script,
                score: total,
                breakdown: ScoreBreakdown {
                    lexical: narrow(lexical),
                    rrf: narrow(rrf),
                    graph_authority: narrow(graph_authority),
                    frecency: narrow(frecency),
                    navboost_vote: narrow(navboost_vote),
                    recency: narrow(recency),
                    external: narrow(external),
                    total,
                },
                matched_terms,
            });
        }

        scored.sort_unstable_by(|a, b| {
            cmp_f32_desc(a.score, b.score).then_with(|| a.doc_id.cmp(&b.doc_id))
        });
        // Truncating the backing vector alone would leak each discarded hit's strings.
        while scored.len() > query.limit {
            scored.pop().drop_with(alloc);
        }

        let top_kinds = build_enum_facets(
            DocKind::ALL.iter().map(|k| (k.as_str(), kind_counts.get(k.index()).copied().unwrap_or(0))),
        );
        let top_scripts = build_enum_facets(
            ScriptKind::ALL
                .iter()
                .map(|s| (s.as_str(), script_counts.get(s.index()).copied().unwrap_or(0))),
        );
        let mut top_namespaces =
            cap::Vec::with_capacity(ns_counts.len().min(MAX_INITIAL_ROWS));
        for (&ns, &count) in ns_counts.iter() {
            top_namespaces.push(FacetCount {
                label: cap::String::from_str(ns),
                count,
            });
        }
        top_namespaces.sort_unstable_by(|a, b| {
            b.count.cmp(&a.count).then_with(|| a.label.as_str().cmp(b.label.as_str()))
        });

        SearchResponse {
            hits: scored,
            facets: SearchFacets { top_kinds, top_namespaces, top_scripts },
            total_matched: candidates.len(),
            elapsed_us: 0,
        }
    }
}

fn build_enum_facets<'a>(
    items: impl Iterator<Item = (&'a str, usize)>,
) -> cap::Vec<FacetCount> using alloc: Alloc<'_> {
    let mut out = cap::Vec::new();
    for (label, count) in items {
        if count > 0 {
            out.push(FacetCount {
                label: cap::String::from_str(label),
                count,
            });
        }
    }
    out.sort_unstable_by(|a, b| {
        b.count.cmp(&a.count).then_with(|| a.label.as_str().cmp(b.label.as_str()))
    });
    out
}

#[inline]
fn cmp_f32_desc(a: f32, b: f32) -> Ordering {
    b.total_cmp(&a)
}
