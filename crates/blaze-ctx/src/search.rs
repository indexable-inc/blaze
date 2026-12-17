//! Hybrid retrieval engine: identifier-aware BM25 + character 3-grams + pluggable dense embeddings
//! + 1-hop graph expansion + token-budgeted result packing + `outline` and `area` queries.

use core::fmt;

use blaze_data::ToValue;
use blaze_own::cap::{BTreeMap, BTreeSet};
use blaze_own::{Alloc, DropWith};
use blaze_tool_rt::guarded::{Guarded, Scratch, guard};

use crate::Text;
use crate::embed::EmbedError;
use crate::format::{render_tab, search_result_to_value};
use crate::graph::{EdgeKind, expand_1hop};
use crate::math::{ln_f64, round3};
use crate::tree::{AgentNoteNode, CrateNode, CrateStatus, CtxIndex, DocNode, DocStatus, NoteKind, format_slice_ptr};

/// Default token budget when none is specified by the caller.
pub const DEFAULT_BUDGET_TOKENS: usize = 2000;
/// Default maximum number of ranked hits considered before budget packing.
pub const DEFAULT_MAX_HITS: usize = 24;
/// Maximum fresh KB entries attached to an `area` report.
pub const AREA_KB_MAX_ENTRIES: usize = 5;
/// Maximum rendered `blaze-tab` tokens budgeted for the `area` KB section.
pub const AREA_KB_BUDGET_TOKENS: usize = 350;
/// Maximum KB entries surfaced in a `query` result.
pub const QUERY_KB_MAX_ENTRIES: usize = 5;
/// Percentage of `budget_tokens` reserved for KB entries in `query`.
pub const QUERY_KB_BUDGET_PCT: usize = 20;

/// BM25 tuning constants (standard Robertson/Okapi values).
const BM25_K1: f64 = 1.2;
const BM25_B: f64 = 0.75;

/// Fusion weights combining lexical BM25, character 3-gram overlap, and dense cosine similarity.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct HybridWeights {
    pub bm25: f64,
    pub trigram: f64,
    pub dense: f64,
}

impl HybridWeights {
    /// Default lexical-only weights (when `QueryOpts::dense` is `None`).
    pub const LEXICAL: HybridWeights = HybridWeights { bm25: 0.70, trigram: 0.30, dense: 0.0 };
    /// Default hybrid lexical + dense weights (when `QueryOpts::dense` is `Some`).
    pub const HYBRID: HybridWeights = HybridWeights { bm25: 0.45, trigram: 0.20, dense: 0.35 };
}

/// Options controlling a [`search`] query.
pub struct QueryOpts<'q> {
    pub query: &'q str,
    pub budget_tokens: usize,
    pub max_hits: usize,
    pub expand_hops: bool,
    /// When `false` (default), stale KB entries are excluded (`0.0` weight).
    pub include_stale: bool,
    /// Optional dense embedding vector for hybrid retrieval.
    /// When `Some`, the index MUST hold matching-dimension embeddings or [`SearchError`] is returned.
    pub dense: Option<&'q [f32]>,
    /// Only finite fused scores are eligible for ranking and graph expansion.
    pub weights: Option<HybridWeights>,
}

impl<'q> QueryOpts<'q> {
    /// Creates standard lexical + 1-hop query options with the given token budget.
    pub fn new(query: &'q str, budget_tokens: usize) -> Self {
        Self {
            query,
            budget_tokens,
            max_hits: DEFAULT_MAX_HITS,
            expand_hops: true,
            include_stale: false,
            dense: None,
            weights: None,
        }
    }
}

/// Options controlling an [`area_report`] lookup.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct AreaOpts {
    /// When `false` (default), stale KB entries are omitted and counted in `kb_stale_omitted`.
    pub include_stale: bool,
}

/// Typed search errors (Rule 3: no silent fallback on dense query mismatch).
#[derive(PartialEq, Eq, Debug)]
pub enum SearchError<'a> {
    EmptyQuery,
    NoEmbeddingsLoaded,
    Embed(EmbedError),
    BudgetRender(blaze_tab::WriteError<Alloc<'a>>),
    BudgetSize,
    DigitCount(core::num::TryFromIntError),
}

impl fmt::Display for SearchError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SearchError::EmptyQuery => f.write_str("search query contains no indexable tokens"),
            SearchError::NoEmbeddingsLoaded => {
                f.write_str("dense query vector provided, but index has no embeddings loaded")
            }
            SearchError::Embed(e) => write!(f, "{e}"),
            SearchError::BudgetRender(e) => write!(f, "failed to render results for budgeting: {e}"),
            SearchError::BudgetSize => f.write_str("invalid search budget size or prefix"),
            SearchError::DigitCount(e) => write!(f, "invalid token count width: {e}"),
        }
    }
}

impl core::error::Error for SearchError<'_> {}

/// Concept kind of a ranked search hit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NodeKind {
    Crate,
    Doc,
    Invariant,
    Gotcha,
    Howto,
    DeadEnd,
    Baseline,
}

impl NodeKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            NodeKind::Crate => "crate",
            NodeKind::Doc => "doc",
            NodeKind::Invariant => "invariant",
            NodeKind::Gotcha => "gotcha",
            NodeKind::Howto => "howto",
            NodeKind::DeadEnd => "dead_end",
            NodeKind::Baseline => "baseline",
        }
    }

    pub const fn is_kb(self) -> bool {
        !matches!(self, NodeKind::Crate | NodeKind::Doc)
    }
}

/// One ranked concept hit returned in a [`SearchResult`].
pub struct SearchHit<'a> {
    pub rank: u32,
    pub kind: NodeKind,
    pub id: Text<'a>,
    pub status: Text<'a>,
    pub domain: Text<'a>,
    pub score: f64,
    pub match_source: Text<'a>,
    pub ptr: Text<'a>,
    pub summary: Text<'a>,
    pub via: Option<Text<'a>>,
}

/// A pinpointed Markdown heading section matching the query (`path#Lstart-Lend`).
pub struct SectionHit<'a> {
    pub doc_path: Text<'a>,
    pub doc_status: Text<'a>,
    pub heading: Text<'a>,
    pub ptr: Text<'a>,
    pub score: f64,
}

/// Token-budgeted search output ready for `blaze-tab` or JSON rendering.
pub struct SearchResult<'a> {
    pub query: Text<'a>,
    pub budget_tokens: usize,
    pub used_tokens: usize,
    pub total_candidates: usize,
    pub omitted: usize,
    pub kb_stale_omitted: u32,
    pub hits: Scratch<'a, SearchHit<'a>>,
    pub sections: Scratch<'a, SectionHit<'a>>,
}

/// Heading outline entry for `blaze-ctx outline`.
pub struct OutlineEntry<'a> {
    pub level: u8,
    pub heading: Text<'a>,
    pub ptr: Text<'a>,
    pub lines: u32,
}

/// Full document outline report for `blaze-ctx outline`.
pub struct OutlineReport<'a> {
    pub path: Text<'a>,
    pub status: Text<'a>,
    pub date: Option<Text<'a>>,
    pub title: Text<'a>,
    pub summary: Text<'a>,
    pub line_count: u32,
    pub headings: Scratch<'a, OutlineEntry<'a>>,
}

/// Export item row in an [`AreaReport`].
pub struct AreaExport<'a> {
    pub kind: Text<'a>,
    pub name: Text<'a>,
    pub signature: Text<'a>,
    pub ptr: Text<'a>,
}

/// Linked doc row in an [`AreaReport`].
pub struct AreaDoc<'a> {
    pub status: Text<'a>,
    pub path: Text<'a>,
    pub title: Text<'a>,
    pub ptr: Text<'a>,
    pub relation: Text<'a>,
}

/// Linked agent note row in an [`AreaReport`].
pub struct AreaNote<'a> {
    pub kind: Text<'a>,
    pub note_id: Text<'a>,
    pub state: Text<'a>,
    pub ptr: Text<'a>,
    pub summary: Text<'a>,
}

/// Focused subsystem report for `blaze-ctx area <crate-or-topic>`.
pub struct AreaReport<'a> {
    pub target: Text<'a>,
    pub found_crate: bool,
    pub crate_name: Option<Text<'a>>,
    pub status: Option<Text<'a>>,
    pub domain: Text<'a>,
    pub ptr: Option<Text<'a>>,
    pub summary: Option<Text<'a>>,
    pub deps: Scratch<'a, Text<'a>>,
    pub dependents: Scratch<'a, Text<'a>>,
    pub exports: Scratch<'a, AreaExport<'a>>,
    pub design_docs: Scratch<'a, AreaDoc<'a>>,
    pub kb: Scratch<'a, AreaNote<'a>>,
    pub kb_stale_omitted: u32,
}

// ---------------------------------------------------------------------------
// Identifier-Aware Tokenization & Character 3-Grams
// ---------------------------------------------------------------------------

/// Splits `text` into lowercase identifier-aware tokens.
///
/// Handles `snake_case`, `CamelCase`, `HTTPServer` (`http`, `server`), `kebab-case`,
/// Rust `::` paths, POSIX `/` paths, Unicode folding and CJK bigrams.
pub fn tokenize<'a>(text: &str, alloc: Alloc<'a>) -> Scratch<'a, Text<'a>> {
    let mut out: Scratch<'a, Text<'a>> = with alloc = alloc { Scratch::new() };
    // Preserve syntax in order alongside the shared search normalizer's word parts.
    let mut pipes = text.match_indices("|>").peekable();
    bstd::search::engine::normalize::for_each_token_part(text, |token, start, end, _| {
        with alloc = alloc {
            while pipes.peek().is_some_and(|&(at, _)| at < start) {
                let _ = pipes.next();
                out.push(Text::from_str("|>"));
            }
            if token == "match" && text.get(..start).is_some_and(|prefix| prefix.ends_with('.')) {
                out.push(Text::from_str(".match"));
                return;
            }
            // Search bounds its stack tokens. Keep Ctx's unbounded ASCII identifiers.
            let full_source = text.get(start..end).filter(|s| s.len() > token.len() && s.is_ascii());
            if let Some(source) = full_source {
                let mut full = Text::new();
                for byte in source.bytes() {
                    full.push(char::from(byte.to_ascii_lowercase()));
                }
                out.push(full);
            } else {
                out.push(Text::from_str(token));
            }
        }
    });
    with alloc = alloc {
        for _ in pipes {
            out.push(Text::from_str("|>"));
        }
    }
    out
}

/// Extracts unique lowercase ASCII character 3-grams from `tokens`.
pub fn extract_trigrams(tokens: &[Text<'_>]) -> BTreeSet<[u8; 3]> using alloc: Alloc<'_> {
    let mut tris = BTreeSet::new();
    visit_trigrams(tokens, |tri| with alloc = alloc { tris.insert(tri); });
    tris
}

fn visit_trigrams(tokens: &[Text<'_>], mut visit: impl FnMut([u8; 3])) {
    for tok in tokens {
        for win in tok.as_bytes().windows(3) {
            if win.is_ascii() {
                if let [a, b, c] = win {
                    visit([*a, *b, *c]);
                }
            }
        }
    }
}

/// Keep corpus statistics independent of the display rank's u32 limit.
fn score_count(count: usize) -> f64 {
    let [a, b, c, d, e, f, g, h] = blaze_own::blaze_int::Cast::<usize, u64>::widen(count).to_le_bytes();
    let low = u32::from_le_bytes([a, b, c, d]);
    let high = u32::from_le_bytes([e, f, g, h]);
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

/// Computes query-focused character 3-gram overlap in `[0.0, 1.0]`.
fn trigram_similarity(query_tris: &BTreeSet<[u8; 3]>, doc_tris: &BTreeSet<[u8; 3]>) -> f64 {
    if query_tris.is_empty() || doc_tris.is_empty() {
        return 0.0;
    }
    let mut shared = 0usize;
    for tri in query_tris.iter() {
        if doc_tris.contains(tri) {
            shared += 1;
        }
    }
    if shared == 0 {
        return 0.0;
    }
    let shared = score_count(shared);
    let query_len = score_count(query_tris.len());
    let coverage = shared / query_len;
    let dice = (2.0 * shared) / (query_len + score_count(doc_tris.len()));
    0.75 * coverage + 0.25 * dice
}

/// Deterministic LLM token count estimator (`ceil(bytes / 4)`).
pub fn estimate_tokens(text: &str) -> usize {
    tokens_for_bytes(text.len())
}

fn tokens_for_bytes(bytes: usize) -> usize {
    bytes / 4 + usize::from(bytes % 4 != 0)
}

fn is_stopword(tok: &str) -> bool {
    matches!(
        tok,
        "the" | "and" | "for" | "with" | "that" | "this" | "from" | "are" | "was" | "not" | "into" | "have" | "has"
    )
}

// ---------------------------------------------------------------------------
// Internal Search Document Representation
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum NodeRef<'idx, 'storage> {
    Crate(&'idx CrateNode<'storage>),
    Doc(&'idx DocNode<'storage>),
    Note(&'idx AgentNoteNode<'storage>),
}

impl<'idx> NodeRef<'idx, '_> {
    fn id(&self) -> &'idx str {
        match self {
            NodeRef::Crate(c) => c.id.as_str(),
            NodeRef::Doc(d) => d.id.as_str(),
            NodeRef::Note(n) => n.id.as_str(),
        }
    }

    fn kind(&self) -> NodeKind {
        match self {
            NodeRef::Crate(_) => NodeKind::Crate,
            NodeRef::Doc(_) => NodeKind::Doc,
            NodeRef::Note(n) => match n.kind {
                NoteKind::Invariant => NodeKind::Invariant,
                NoteKind::Gotcha => NodeKind::Gotcha,
                NoteKind::Howto => NodeKind::Howto,
                NoteKind::DeadEnd => NodeKind::DeadEnd,
                NoteKind::Baseline => NodeKind::Baseline,
            },
        }
    }

    fn status_in<'a>(&self) -> Text<'a> using alloc: Alloc<'a> {
        match self {
            NodeRef::Crate(c) => Text::from_str(c.status.as_str()),
            NodeRef::Doc(d) => d.effective_status(alloc),
            NodeRef::Note(n) => Text::from_str(if n.fresh { "fresh" } else { "stale" }),
        }
    }

    fn domain(&self) -> &'idx str {
        match self {
            NodeRef::Crate(c) => c.domain.as_str(),
            NodeRef::Doc(d) => d.domain.as_str(),
            NodeRef::Note(n) => n.domain.as_str(),
        }
    }

    fn summary(&self) -> &'idx str {
        match self {
            NodeRef::Crate(c) => c.summary.as_str(),
            NodeRef::Doc(d) => d.summary.as_str(),
            NodeRef::Note(n) => n.summary.as_str(),
        }
    }

    fn default_ptr<'a>(&self, alloc: Alloc<'a>) -> Text<'a> {
        match self {
            NodeRef::Crate(c) => format_slice_ptr(c.entry_file.as_str(), 1, c.entry_lines, alloc),
            NodeRef::Doc(d) => format_slice_ptr(d.path.as_str(), 1, d.line_count, alloc),
            NodeRef::Note(n) => n.ptr(alloc),
        }
    }

    fn freshness_multiplier(&self, include_stale: bool) -> f64 {
        match self {
            NodeRef::Crate(c) => match c.status {
                CrateStatus::Live => 1.05,
                CrateStatus::Experimental => 0.90,
                CrateStatus::Parked => 0.65,
            },
            NodeRef::Doc(d) => match d.status {
                DocStatus::Current => 1.06,
                DocStatus::Plan => 1.04,
                DocStatus::Unmarked => 0.95,
                DocStatus::Record => 0.85,
                DocStatus::Superseded => 0.55,
            },
            NodeRef::Note(n) => {
                if !n.fresh {
                    return if include_stale { 0.70 } else { 0.0 };
                }
                match n.kind {
                    NoteKind::DeadEnd => 1.08,
                    NoteKind::Gotcha => 1.05,
                    NoteKind::Invariant => 1.03,
                    NoteKind::Howto => 1.01,
                    NoteKind::Baseline => 0.96,
                }
            }
        }
    }
}

struct PreparedDoc<'a, 'idx, 'storage> {
    node: NodeRef<'idx, 'storage>,
    /// Weighted term frequencies: title/name/exports (3.0), summary/area/tags (2.0), body/detail (1.0).
    tf: Guarded<'a, BTreeMap<Text<'a>, f64>>,
    weighted_len: f64,
    /// Trigrams of high-signal fields (title, name, headings, summary, tags).
    trigrams: Guarded<'a, BTreeSet<[u8; 3]>>,
}

fn add_weighted_tokens<'a>(
    text: &str,
    weight: f64,
    tf: &mut BTreeMap<Text<'a>, f64>,
    len_acc: &mut f64,
    tris_target: Option<&mut BTreeSet<[u8; 3]>>,
) using alloc: Alloc<'a> {
    let toks = tokenize(text, alloc);
    if let Some(tris) = tris_target {
        visit_trigrams(toks.as_slice(), |tri| with alloc = alloc { tris.insert(tri); });
    }
    for tok in toks {
        *len_acc += weight;
        if let Some(v) = tf.get_mut(tok.as_str()) {
            *v += weight;
        } else {
            tf.insert(tok, weight);
        }
    }
}

fn prepare_corpus<'a, 'idx, 'storage>(
    index: &'idx CtxIndex<'storage>,
) -> Scratch<'a, PreparedDoc<'a, 'idx, 'storage>> using alloc: Alloc<'a> {
    let total = index.crates.len().saturating_add(index.docs.len()).saturating_add(index.notes.len());
    let mut corpus = Scratch::with_capacity(total.min(crate::tree::MAX_CACHE_RESERVE));

    for c in index.crates.as_slice() {
        let mut tf = guard(BTreeMap::new(), alloc);
        let mut wlen = 0.0f64;
        let mut tris = guard(BTreeSet::new(), alloc);
        add_weighted_tokens(c.name.as_str(), 3.0, &mut tf.0, &mut wlen, Some(&mut tris.0));
        add_weighted_tokens(c.path.as_str(), 2.5, &mut tf.0, &mut wlen, Some(&mut tris.0));
        add_weighted_tokens(c.summary.as_str(), 2.0, &mut tf.0, &mut wlen, Some(&mut tris.0));
        add_weighted_tokens(c.domain.as_str(), 1.5, &mut tf.0, &mut wlen, Some(&mut tris.0));
        for ex in c.exports.as_slice() {
            add_weighted_tokens(ex.name.as_str(), 2.2, &mut tf.0, &mut wlen, Some(&mut tris.0));
        }
        for item in c.private_fns.as_slice() {
            add_weighted_tokens(item.name.as_str(), 1.8, &mut tf.0, &mut wlen, Some(&mut tris.0));
        }
        add_weighted_tokens(c.source_terms.as_str(), 0.5, &mut tf.0, &mut wlen, None);
        for dep in c.deps.as_slice() {
            add_weighted_tokens(dep.as_str(), 0.8, &mut tf.0, &mut wlen, None);
        }
        for doc in c.design_docs.as_slice() {
            add_weighted_tokens(doc.as_str(), 1.2, &mut tf.0, &mut wlen, None);
        }
        corpus.push(PreparedDoc { node: NodeRef::Crate(c), tf, weighted_len: wlen, trigrams: tris });
    }

    for d in index.docs.as_slice() {
        let mut tf = guard(BTreeMap::new(), alloc);
        let mut wlen = 0.0f64;
        let mut tris = guard(BTreeSet::new(), alloc);
        add_weighted_tokens(d.path.as_str(), 3.0, &mut tf.0, &mut wlen, Some(&mut tris.0));
        add_weighted_tokens(d.title.as_str(), 3.0, &mut tf.0, &mut wlen, Some(&mut tris.0));
        add_weighted_tokens(d.summary.as_str(), 2.2, &mut tf.0, &mut wlen, Some(&mut tris.0));
        add_weighted_tokens(d.domain.as_str(), 1.2, &mut tf.0, &mut wlen, None);
        for h in d.headings.as_slice() {
            add_weighted_tokens(h.title.as_str(), 2.2, &mut tf.0, &mut wlen, Some(&mut tris.0));
            add_weighted_tokens(h.excerpt.as_str(), 1.1, &mut tf.0, &mut wlen, None);
        }
        for c in d.mentioned_crates.as_slice() {
            add_weighted_tokens(c.as_str(), 1.2, &mut tf.0, &mut wlen, None);
        }
        add_weighted_tokens(d.body_terms.as_str(), 1.0, &mut tf.0, &mut wlen, None);
        corpus.push(PreparedDoc { node: NodeRef::Doc(d), tf, weighted_len: wlen, trigrams: tris });
    }

    for n in index.notes.as_slice() {
        let mut tf = guard(BTreeMap::new(), alloc);
        let mut wlen = 0.0f64;
        let mut tris = guard(BTreeSet::new(), alloc);
        add_weighted_tokens(n.note_id.as_str(), 2.5, &mut tf.0, &mut wlen, Some(&mut tris.0));
        add_weighted_tokens(n.area.as_str(), 2.4, &mut tf.0, &mut wlen, Some(&mut tris.0));
        add_weighted_tokens(n.summary.as_str(), 2.2, &mut tf.0, &mut wlen, Some(&mut tris.0));
        for t in n.tags.as_slice() {
            add_weighted_tokens(t.as_str(), 2.0, &mut tf.0, &mut wlen, Some(&mut tris.0));
        }
        for p in n.paths.as_slice() {
            add_weighted_tokens(p.as_str(), 2.2, &mut tf.0, &mut wlen, Some(&mut tris.0));
        }
        for sym in n.symbols.as_slice() {
            add_weighted_tokens(sym.as_str(), 2.5, &mut tf.0, &mut wlen, Some(&mut tris.0));
        }
        add_weighted_tokens(n.detail.as_str(), 1.0, &mut tf.0, &mut wlen, None);
        corpus.push(PreparedDoc { node: NodeRef::Note(n), tf, weighted_len: wlen, trigrams: tris });
    }

    corpus
}

// ---------------------------------------------------------------------------
// Hybrid Search + 1-Hop Graph Expansion + Budget Packing
// ---------------------------------------------------------------------------

/// Runs hybrid retrieval over `index`, expanding 1 hop through the concept graph and packing the
/// highest-signal slice within `opts.budget_tokens`.
/// If even the query and metadata exceed the budget, returns no hits or sections and reports
/// their mandatory metadata cost in `used_tokens`.
pub fn search<'a>(
    index: &CtxIndex<'_>,
    opts: &QueryOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<SearchResult<'a>, SearchError<'a>> {
    with alloc = alloc {
        let raw_tokens = tokenize(opts.query, alloc);
        let mut query_tokens: Scratch<'a, Text<'a>> = Scratch::new();
        let all_stopwords = raw_tokens.iter().all(|t| is_stopword(t.as_str()));
        for t in raw_tokens {
            if all_stopwords || !is_stopword(t.as_str()) {
                query_tokens.push(t);
            }
        }
        if query_tokens.is_empty() && opts.dense.is_none() {
            return Err(SearchError::EmptyQuery);
        }

        // Strict dense validation (Rule 3: never silently ignore a dense query vector).
        if let Some(qvec) = opts.dense {
            if index.embeddings.is_empty() {
                return Err(SearchError::NoEmbeddingsLoaded);
            }
            index.embeddings.validate_query(qvec).map_err(SearchError::Embed)?;
        }

        let weights = opts.weights.unwrap_or(match opts.dense {
            Some(_) => HybridWeights::HYBRID,
            None => HybridWeights::LEXICAL,
        });

        let corpus = prepare_corpus(index);
        let n_docs = corpus.len();
        if n_docs == 0 {
            return pack_to_budget(
                opts.query, opts.budget_tokens, 0, 0, Scratch::new(), Scratch::new(), Scratch::new(),
            );
        }

        let query_tris = extract_trigrams(query_tokens.as_slice());
        let mut unique_qterms = BTreeSet::<Text<'a>>::new();
        for t in query_tokens {
            unique_qterms.insert(t);
        }

        // Compute corpus average weighted length & document frequencies for query terms.
        let mut total_len = 0.0f64;
        let mut df = BTreeMap::<&str, usize>::new();
        for doc in corpus.as_slice() {
            total_len += doc.weighted_len;
            for qterm in unique_qterms.iter() {
                if doc.tf.0.contains_key(qterm.as_str()) {
                    if let Some(c) = df.get_mut(qterm.as_str()) {
                        *c += 1;
                    } else {
                        df.insert(qterm.as_str(), 1);
                    }
                }
            }
        }
        let n_docs = score_count(n_docs);
        let avgdl = (total_len / n_docs).max(1.0);

        // Precompute IDF per query term.
        let mut idf = BTreeMap::<&str, f64>::new();
        for qterm in unique_qterms.iter() {
            let freq = score_count(df.get(qterm.as_str()).copied().unwrap_or(0));
            let num = n_docs - freq + 0.5;
            let den = freq + 0.5;
            let val = ln_f64((num / den) + 1.0).max(0.0);
            idf.insert(qterm.as_str(), val);
        }
        df.drop_with(alloc);

        // Score every node in the corpus.
        struct ScoredCand<'b, 'idx, 'storage> {
            node: NodeRef<'idx, 'storage>,
            score: f64,
            match_source: &'static str,
            best_ptr: Text<'b>,
            via: Option<Text<'b>>,
        }

        let mut nodes_by_id = BTreeMap::<&str, NodeRef<'_, '_>>::new();
        let mut scored: Scratch<'a, ScoredCand<'a, '_, '_>> = Scratch::new();
        let mut section_hits: Scratch<'a, SectionHit<'a>> = Scratch::new();
        let mut stale_counted = BTreeSet::<&str>::new();
        let mut kb_stale_omitted = 0u32;

        let threshold = if opts.dense.is_some() { 0.08 } else { 0.12 };
        let query = opts.query.trim();
        let operator_only = opts.dense.is_none() && matches!(query, "|>" | ".match");

        for doc in corpus.as_slice() {
            let node_id = doc.node.id();
            nodes_by_id.insert(node_id, doc.node);

            // A crate summary can quote an operator from a //! comment, and
            // "match" shares three trigrams with ".match". Require an actual
            // source token for direct crate hits on an operator alone.
            if operator_only {
                let found = match doc.node {
                    NodeRef::Crate(c) => c.source_terms.as_str().split_ascii_whitespace().any(|word| word == query),
                    NodeRef::Doc(_) | NodeRef::Note(_) => doc.tf.0.contains_key(query),
                };
                if !found {
                    continue;
                }
            }

            // 1. BM25 score.
            let mut bm25_raw = 0.0f64;
            let mut matched_terms = 0usize;
            for qterm in unique_qterms.iter() {
                if let Some(&freq) = doc.tf.0.get(qterm.as_str()) {
                    matched_terms += 1;
                    let term_idf = idf.get(qterm.as_str()).copied().unwrap_or(0.0);
                    let norm = BM25_K1 * (1.0 - BM25_B + BM25_B * (doc.weighted_len / avgdl));
                    bm25_raw += term_idf * (freq * (BM25_K1 + 1.0)) / (freq + norm);
                }
            }
            // Normalize BM25 into [0, 1) smoothly while preserving rank differences.
            let bm25_norm = if bm25_raw > 0.0 {
                bm25_raw / (bm25_raw + 3.5)
            } else {
                0.0
            };
            // Bonus when multiple distinct query terms co-occur in the same node.
            let term_cov = if !unique_qterms.is_empty() {
                score_count(matched_terms) / score_count(unique_qterms.len())
            } else {
                0.0
            };

            // 2. Character 3-gram overlap.
            let tri_sim = trigram_similarity(&query_tris, &doc.trigrams.0);

            // 3. Optional dense cosine similarity.
            let dense_sim = match opts.dense {
                Some(qvec) => match index.embeddings.cosine(node_id, qvec) {
                    Ok(score) => score.unwrap_or(0.0).max(0.0),
                    Err(error) => {
                        stale_counted.drop_with(alloc);
                        nodes_by_id.drop_with(alloc);
                        idf.drop_with(alloc);
                        unique_qterms.drop_with(alloc);
                        query_tris.drop_with(alloc);
                        return Err(SearchError::Embed(error));
                    }
                },
                None => 0.0,
            };

            // Exact-name boost if query directly names the crate/doc stem (scaled gently so multi-term
            // matches are not drowned out by a single-word filename match).
            let exact_boost = if query_mentions_node_exact(opts.query, &doc.node) { 0.16 } else { 0.0 };

            let raw_score = weights.bm25 * (0.60 * bm25_norm + 0.40 * term_cov)
                + weights.trigram * tri_sim
                + weights.dense * dense_sim
                + exact_boost;

            let mult = doc.node.freshness_multiplier(opts.include_stale);
            if mult == 0.0 {
                if raw_score.is_finite() && raw_score >= threshold && stale_counted.insert(node_id) {
                    kb_stale_omitted = kb_stale_omitted.saturating_add(1);
                }
                continue;
            }

            let combined = raw_score * mult;

            // Filter noise (require meaningful lexical or dense match).
            if !combined.is_finite() || combined < threshold {
                continue;
            }

            let match_source = match (bm25_raw > 0.0, tri_sim >= 0.25, dense_sim > 0.2) {
                (true, true | false, true) => "hybrid",
                (false, true | false, true) => "dense",
                (true, true, false) => "bm25+tri",
                (true, false, false) => "bm25",
                (false, true, false) => "trigram",
                (false, false, false) => "exact",
            };

            // Point exact symbol queries at the declaration and document matches at their headings.
            let mut best_ptr = doc.node.default_ptr(alloc);
            if let NodeRef::Crate(c) = doc.node {
                let items = c.exports.iter().chain(c.private_fns.iter());
                if let Some(item) = items.filter(|item| item.name.as_str().eq_ignore_ascii_case(query))
                    .min_by_key(|item| item.name.as_str() != query)
                {
                    best_ptr = format_slice_ptr(c.entry_file.as_str(), item.line, item.end_line, alloc);
                }
            }
            if let NodeRef::Doc(d) = doc.node {
                let mut best_h_score = 0.0f64;
                for h in d.headings.as_slice() {
                    let hs = score_heading(h.title.as_str(), h.excerpt.as_str(), &unique_qterms, &query_tris);
                    if hs > 0.18 {
                        let ptr = format_slice_ptr(d.path.as_str(), h.start_line, h.end_line, alloc);
                        if hs > best_h_score {
                            best_h_score = hs;
                            best_ptr = Text::from_str(ptr.as_str());
                        }
                        section_hits.push(SectionHit {
                            doc_path: Text::from_str(d.path.as_str()),
                            doc_status: d.effective_status(alloc),
                            heading: Text::from_str(h.title.as_str()),
                            ptr,
                            score: hs * combined,
                        });
                    }
                }
            }

            scored.push(ScoredCand {
                node: doc.node,
                score: combined,
                match_source,
                best_ptr,
                via: None,
            });
        }

        idf.drop_with(alloc);
        unique_qterms.drop_with(alloc);
        query_tris.drop_with(alloc);
        scored.sort_unstable_by(|a, b| {
            b.score
                .total_cmp(&a.score)
                .then_with(|| a.node.id().cmp(b.node.id()))
        });

        // 4. 1-hop graph expansion from top seeds (including top crate/doc seeds for `AppliesTo` KB surfacing).
        if opts.expand_hops && !scored.is_empty() {
            let mut seeds: Scratch<'a, (&str, f64)> = Scratch::new();
            let mut seed_ids = BTreeSet::<&str>::new();
            for c in scored.as_slice().iter().take(6) {
                let sid = c.node.id();
                if seed_ids.insert(sid) {
                    seeds.push((sid, c.score));
                }
            }
            let mut primary_seed_count = 0usize;
            for c in scored.as_slice() {
                if !c.node.kind().is_kb() {
                    primary_seed_count += 1;
                    let sid = c.node.id();
                    if seed_ids.insert(sid) {
                        seeds.push((sid, c.score));
                    }
                    if primary_seed_count >= 6 {
                        break;
                    }
                }
            }

            seed_ids.drop_with(alloc);
            let neighbors = expand_1hop(index.edges.as_slice(), seeds.as_slice(), 16, alloc);

            // Track already-scored IDs so we annotate or append neighbors cleanly.
            let mut present = BTreeSet::<&str>::new();
            for c in scored.as_slice() {
                present.insert(c.node.id());
            }

            for nb in neighbors {
                if present.contains(nb.node_id.as_str()) {
                    continue;
                }
                if let Some(&node) = nodes_by_id.get(nb.node_id.as_str()) {
                    let mult = node.freshness_multiplier(opts.include_stale);
                    if mult == 0.0 {
                        continue;
                    }
                    let adj = nb.score * mult;
                    let ptr = node.default_ptr(alloc);
                    scored.push(ScoredCand {
                        node,
                        score: adj,
                        match_source: "graph-1hop",
                        best_ptr: ptr,
                        via: Some(nb.via),
                    });
                    present.insert(node.id());
                }
            }

            // Account for stale KB entries that apply to top crate/doc seeds:
            // count them in `kb_stale_omitted` when `include_stale == false`, or surface them when `true`.
            for n in index.notes.as_slice() {
                if n.fresh {
                    continue;
                }
                let mut best_seed: Option<(&str, f64)> = None;
                for &(sid, sscore) in seeds.as_slice() {
                    let matches = if let Some(cname) = sid.strip_prefix("crate:") {
                        note_matches_crate_name(n, cname)
                    } else if let Some(dpath) = sid.strip_prefix("doc:") {
                        note_matches_doc_path(n, dpath)
                    } else {
                        false
                    };
                    if matches && best_seed.map_or(true, |(_, prev)| sscore > prev) {
                        best_seed = Some((sid, sscore));
                    }
                }
                if let Some((sid, sscore)) = best_seed {
                    if !opts.include_stale {
                        if stale_counted.insert(n.id.as_str()) {
                            kb_stale_omitted = kb_stale_omitted.saturating_add(1);
                        }
                    } else if !present.contains(n.id.as_str()) {
                        let Some(&node) = nodes_by_id.get(n.id.as_str()) else {
                            continue;
                        };
                        let adj = sscore
                            * EdgeKind::AppliesTo.expansion_weight()
                            * node.freshness_multiplier(true);
                        let ptr = n.ptr(alloc);
                        scored.push(ScoredCand {
                            node,
                            score: adj,
                            match_source: "graph-1hop",
                            best_ptr: ptr,
                            via: Some(Text::formatted(format_args!("kb_for({sid})"))),
                        });
                        present.insert(n.id.as_str());
                    }
                }
            }

            present.drop_with(alloc);
            scored.sort_unstable_by(|a, b| {
                b.score
                    .total_cmp(&a.score)
                    .then_with(|| a.node.id().cmp(b.node.id()))
            });
        }

        stale_counted.drop_with(alloc);
        nodes_by_id.drop_with(alloc);
        let total_candidates = scored.len();
        let cap = opts.max_hits.max(1);

        // Partition into primary (crate/doc) and KB candidates so fresh KB entries get a reserved
        // budget slice (up to 20% of `budget_tokens`, max 5 entries) without crowding out primary hits.
        let mut primary_cands: Scratch<'a, ScoredCand<'a, '_, '_>> = Scratch::new();
        let mut kb_cands: Scratch<'a, ScoredCand<'a, '_, '_>> = Scratch::new();
        for cand in scored {
            if cand.node.kind().is_kb() {
                kb_cands.push(cand);
            } else {
                primary_cands.push(cand);
            }
        }

        // Partitioning retained the score and ID order of the primary candidates.
        if primary_cands.len() > cap {
            primary_cands.truncate(cap);
        }

        kb_cands.sort_unstable_by(|a, b| {
            let (af, ap) = match a.node {
                NodeRef::Note(n) => (n.fresh, n.kind.kb_priority()),
                NodeRef::Crate(_) | NodeRef::Doc(_) => (true, 4),
            };
            let (bf, bp) = match b.node {
                NodeRef::Note(n) => (n.fresh, n.kind.kb_priority()),
                NodeRef::Crate(_) | NodeRef::Doc(_) => (true, 4),
            };
            bf.cmp(&af)
                .then_with(|| b.score.total_cmp(&a.score))
                .then_with(|| ap.cmp(&bp))
                .then_with(|| a.node.id().cmp(b.node.id()))
        });
        if kb_cands.len() > QUERY_KB_MAX_ENTRIES {
            kb_cands.truncate(QUERY_KB_MAX_ENTRIES);
        }

        section_hits.sort_unstable_by(|a, b| {
            b.score
                .total_cmp(&a.score)
                .then_with(|| a.ptr.as_str().cmp(b.ptr.as_str()))
        });
        if section_hits.len() > 12 {
            section_hits.truncate(12);
        }
        for section in section_hits.as_mut_slice() {
            section.score = round3(section.score);
        }

        // 5. Build SearchHit lists and pack strictly inside `opts.budget_tokens`.
        let mut primary_hits: Scratch<'a, SearchHit<'a>> =
            Scratch::with_capacity(primary_cands.len().min(crate::tree::MAX_CACHE_RESERVE));
        for cand in primary_cands {
            let node = &cand.node;
            primary_hits.push(SearchHit {
                rank: 0,
                kind: node.kind(),
                id: Text::from_str(node.id()),
                status: node.status_in(),
                domain: Text::from_str(node.domain()),
                score: cand.score,
                match_source: Text::from_str(cand.match_source),
                ptr: cand.best_ptr,
                summary: Text::from_str(node.summary()),
                via: cand.via,
            });
        }

        let mut kb_hits: Scratch<'a, SearchHit<'a>> =
            Scratch::with_capacity(kb_cands.len().min(crate::tree::MAX_CACHE_RESERVE));
        for cand in kb_cands {
            let node = &cand.node;
            kb_hits.push(SearchHit {
                rank: 0,
                kind: node.kind(),
                id: Text::from_str(node.id()),
                status: node.status_in(),
                domain: Text::from_str(node.domain()),
                score: cand.score,
                match_source: Text::from_str(cand.match_source),
                ptr: cand.best_ptr,
                summary: Text::from_str(node.summary()),
                via: cand.via,
            });
        }

        pack_to_budget(
            opts.query,
            opts.budget_tokens,
            total_candidates,
            kb_stale_omitted,
            primary_hits,
            kb_hits,
            section_hits,
        )
    }
}

fn score_heading<'a>(
    title: &str,
    excerpt: &str,
    query_terms: &BTreeSet<Text<'_>>,
    query_tris: &BTreeSet<[u8; 3]>,
) -> f64 using alloc: Alloc<'a> {
    let title_toks = tokenize(title, alloc);
    let exc_toks = tokenize(excerpt, alloc);
    let mut title_terms = BTreeSet::new();
    let mut exc_terms = BTreeSet::new();
    for t in title_toks.as_slice() {
        title_terms.insert(t.as_str());
    }
    for t in exc_toks.as_slice() {
        exc_terms.insert(t.as_str());
    }
    let mut title_hits = 0usize;
    let mut exc_hits = 0usize;
    for q in query_terms.iter() {
        if title_terms.contains(q.as_str()) {
            title_hits += 1;
        }
        if exc_terms.contains(q.as_str()) {
            exc_hits += 1;
        }
    }
    let denom = score_count(query_terms.len().max(1));
    let lex = 0.65 * (score_count(title_hits) / denom) + 0.35 * (score_count(exc_hits) / denom);
    exc_terms.drop_with(alloc);
    title_terms.drop_with(alloc);
    let tris = extract_trigrams(title_toks.as_slice());
    let tri = trigram_similarity(query_tris, &tris);
    tris.drop_with(alloc);
    0.70 * lex + 0.30 * tri
}

fn query_mentions_node_exact(query: &str, node: &NodeRef<'_, '_>) -> bool {
    let needle = match node {
        NodeRef::Crate(c) => c.name.as_str(),
        NodeRef::Doc(d) => d
            .path
            .as_str()
            .rsplit('/')
            .next()
            .unwrap_or(d.path.as_str())
            .strip_suffix(".md")
            .unwrap_or(d.path.as_str()),
        NodeRef::Note(n) => n.note_id.as_str(),
    };
    if needle.len() < 3 {
        return false;
    }
    let qb = query.as_bytes();
    let nb = needle.as_bytes();
    if nb.len() > qb.len() {
        return false;
    }
    qb.windows(nb.len()).any(|w| {
        w.iter()
            .zip(nb.iter())
            .all(|(a, b)| a.to_ascii_lowercase() == b.to_ascii_lowercase())
    })
}

fn note_matches_crate_name(n: &AgentNoteNode<'_>, crate_name: &str) -> bool {
    if n.tags.as_slice().iter().any(|t| t.as_str() == crate_name) {
        return true;
    }
    for p in n.paths.as_slice() {
        if let Some(rest) = p.as_str().strip_prefix("crates/") {
            let head = rest.split('/').next().unwrap_or(rest);
            if head == crate_name {
                return true;
            }
        }
    }
    false
}

fn note_matches_doc_path(n: &AgentNoteNode<'_>, doc_path: &str) -> bool {
    n.tags.as_slice().iter().any(|t| t.as_str() == doc_path)
        || n.paths.as_slice().iter().any(|p| p.as_str() == doc_path)
}

/// Greedily packs primary hits, reserved KB hits (up to 20% of `budget_tokens`, max 5 entries),
/// and sections so the rendered `blaze-tab` output fits inside `budget_tokens`.
fn pack_to_budget<'a>(
    query: &str,
    budget_tokens: usize,
    total_candidates: usize,
    kb_stale_omitted: u32,
    primary_hits: Scratch<'a, SearchHit<'a>>,
    kb_hits: Scratch<'a, SearchHit<'a>>,
    all_sections: Scratch<'a, SectionHit<'a>>,
) -> Result<SearchResult<'a>, SearchError<'a>> using alloc: Alloc<'a> {
    let kb_budget = (budget_tokens / 100) * QUERY_KB_BUDGET_PCT
        + (budget_tokens % 100) * QUERY_KB_BUDGET_PCT / 100;
    let mut kept_primary = primary_hits;
    let mut kept_kb = kb_hits;
    let mut kept_sections = all_sections;

    // Enforce the 20% KB budget reservation cap (allowing 1 KB hit if no primary hits matched).
    while !kept_kb.is_empty() && !(kept_primary.is_empty() && kept_kb.len() == 1) {
        let ranked_kb = merge_ranked_hits(&[], kept_kb.as_slice());
        let kb_val = ranked_kb.as_slice().to_value(alloc);
        let rendered_kb = render_tab(&kb_val, alloc).map_err(SearchError::BudgetRender)?;
        let raw_tokens = estimate_tokens(rendered_kb.as_str());
        let marginal_tokens = if kept_primary.is_empty() {
            raw_tokens
        } else {
            raw_tokens.saturating_sub(14)
        };
        if marginal_tokens <= kb_budget {
            break;
        }
        kept_kb.pop();
    }

    // Probe prefixes instead of rebuilding the entire table once per discarded primary hit.
    // Every hit shares eight fields. Two or more hits always form a table, and an
    // additional row costs more than the possible one-digit decrease in omitted.
    let mut primary_count = kept_primary.len();
    let mut last_fit = 0;
    let mut first_over = primary_count.checked_add(1).ok_or(SearchError::BudgetSize)?;
    loop {
        let prefix = kept_primary.as_slice().get(..primary_count).ok_or(SearchError::BudgetSize)?;
        let hits = merge_ranked_hits(prefix, kept_kb.as_slice());
        let mut probe = SearchResult {
            query: Text::from_str(query),
            budget_tokens,
            used_tokens: 0,
            total_candidates,
            omitted: total_candidates.saturating_sub(hits.len()),
            kb_stale_omitted,
            hits,
            sections: kept_sections,
        };
        let val = search_result_to_value(&probe, alloc);
        let rendered = render_tab(&val, alloc).map_err(SearchError::BudgetRender)?;
        probe.used_tokens = estimate_tokens(rendered.as_str());
        // The probe rendered a single '0'. Account for the extra decimal digits
        // until writing the count no longer changes its own token estimate.
        loop {
            let extra = usize::try_from(probe.used_tokens.max(1).ilog10()).map_err(SearchError::DigitCount)?;
            let bytes = rendered.len().checked_add(extra).ok_or(SearchError::BudgetSize)?;
            let actual = tokens_for_bytes(bytes);
            if actual == probe.used_tokens {
                break;
            }
            probe.used_tokens = actual;
        }
        if probe.used_tokens <= budget_tokens {
            if first_over - primary_count <= 1 {
                return Ok(probe);
            }
            last_fit = primary_count;
            primary_count += (first_over - primary_count) / 2;
        } else if probe.sections.len() > 4 {
            probe.sections.pop();
        } else if primary_count > 1 {
            first_over = primary_count;
            primary_count = last_fit + (first_over - last_fit) / 2;
        } else if !probe.sections.is_empty() {
            probe.sections.pop();
        } else if !kept_kb.is_empty() && (kept_kb.len() > 1 || !kept_primary.is_empty()) {
            kept_kb.pop();
        } else {
            // Even a single hit exceeded a tiny budget: truncate its summary so we still stay within budget.
            let sole = kept_primary.first_mut().or_else(|| kept_kb.first_mut());
            if let Some(first) = sole.filter(|h| h.summary.len() > 40) {
                let cut = bstd::safety::truncate_utf8(first.summary.as_str(), first.summary.len() / 2).len();
                first.summary.truncate(cut);
                first.summary.push_str("...");
            } else if primary_count == 1 {
                first_over = 1;
                primary_count = 0;
                kept_primary.clear();
            } else if !kept_kb.is_empty() {
                kept_kb.pop();
            } else {
                // The query and metadata alone exceed the budget.
                return Ok(probe);
            }
        }
        kept_sections = probe.sections;
    }
}

fn merge_ranked_hits<'a>(
    primary: &[SearchHit<'_>],
    kb: &[SearchHit<'_>],
) -> Scratch<'a, SearchHit<'a>> using alloc: Alloc<'a> {
    let total = primary.len().saturating_add(kb.len());
    let mut out = Scratch::with_capacity(total.min(crate::tree::MAX_CACHE_RESERVE));
    for h in primary.iter().chain(kb.iter()) {
        out.push(clone_hit(h));
    }
    out.sort_unstable_by(|a, b| {
        b.score
            .total_cmp(&a.score)
            .then_with(|| a.id.as_str().cmp(b.id.as_str()))
    });
    for (i, h) in out.as_mut_slice().iter_mut().enumerate() {
        h.rank = u32::try_from(i.saturating_add(1)).unwrap_or(u32::MAX);
        // Display precision must not turn a close result into an ID tie.
        h.score = round3(h.score);
    }
    out
}

fn clone_hit<'a>(h: &SearchHit<'_>) -> SearchHit<'a> using alloc: Alloc<'a> {
    SearchHit {
        rank: h.rank,
        kind: h.kind,
        id: Text::from_str(h.id.as_str()),
        status: Text::from_str(h.status.as_str()),
        domain: Text::from_str(h.domain.as_str()),
        score: h.score,
        match_source: Text::from_str(h.match_source.as_str()),
        ptr: Text::from_str(h.ptr.as_str()),
        summary: Text::from_str(h.summary.as_str()),
        via: h.via.as_ref().map(|v| with alloc = alloc { Text::from_str(v.as_str()) }),
    }
}

// ---------------------------------------------------------------------------
// Outline & Area Queries
// ---------------------------------------------------------------------------

/// Outline a crate entry by repository path or look up a Markdown document by path or suffix.
pub fn doc_outline<'a>(index: &CtxIndex<'_>, doc_path: &str, alloc: Alloc<'a>) -> Option<OutlineReport<'a>> {
    with alloc = alloc {
        let norm = doc_path.trim_start_matches("./");
        if norm.ends_with(".rs") {
            let c = index.crates.iter().find(|c| c.entry_file.as_str() == norm)?;
            let mut items = Scratch::new();
            for item in c.exports.iter().chain(c.private_fns.iter()) {
                items.push(item);
            }
            items.sort_unstable_by_key(|item| item.line);
            let mut headings = Scratch::with_capacity(items.len());
            for item in items {
                headings.push(OutlineEntry {
                    level: 1,
                    heading: Text::from_str(item.signature.as_str()),
                    ptr: format_slice_ptr(norm, item.line, item.end_line, alloc),
                    lines: item.end_line.saturating_sub(item.line).saturating_add(1),
                });
            }
            return Some(OutlineReport {
                path: Text::from_str(norm),
                status: Text::from_str(c.status.as_str()),
                date: None,
                title: Text::from_str(c.name.as_str()),
                summary: Text::from_str(c.summary.as_str()),
                line_count: c.entry_lines,
                headings,
            });
        }
        let doc = index
            .docs
            .as_slice()
            .iter()
            .find(|d| d.path.as_str() == norm)
            .or_else(|| {
                index
                    .docs
                    .as_slice()
                    .iter()
                    .find(|d| d.path.as_str().ends_with(norm))
            })?;

        let mut headings = Scratch::with_capacity(doc.headings.len().min(crate::tree::MAX_CACHE_RESERVE));
        for h in doc.headings.as_slice() {
            let lines = h.end_line.saturating_sub(h.start_line).saturating_add(1);
            headings.push(OutlineEntry {
                level: h.level,
                heading: Text::from_str(h.title.as_str()),
                ptr: format_slice_ptr(doc.path.as_str(), h.start_line, h.end_line, alloc),
                lines,
            });
        }

        Some(OutlineReport {
            path: Text::from_str(doc.path.as_str()),
            status: doc.effective_status(alloc),
            date: doc.date.as_ref().map(|s| with alloc = alloc { Text::from_str(s.as_str()) }),
            title: Text::from_str(doc.title.as_str()),
            summary: Text::from_str(doc.summary.as_str()),
            line_count: doc.line_count,
            headings,
        })
    }
}

/// Builds a focused subsystem card (`blaze-ctx area <crate-or-topic>`) combining the crate node,
/// dependencies, reverse dependents, top exports, linked design docs, and a budgeted KB section
/// (top 5 fresh entries, <= 350 tokens, priority `DeadEnd > Gotcha > Invariant > Howto`).
pub fn area_report<'a>(
    index: &CtxIndex<'_>,
    target: &str,
    opts: AreaOpts,
    alloc: Alloc<'a>,
) -> Result<AreaReport<'a>, SearchError<'a>> {
    with alloc = alloc {
        let clean = target.trim().trim_start_matches("crates/").trim_end_matches('/');

        let crate_match = index
            .crates
            .as_slice()
            .iter()
            .find(|c| c.name.as_str() == clean || c.path.as_str() == target.trim())
            .or_else(|| {
                index
                    .crates
                    .as_slice()
                    .iter()
                    .find(|c| c.name.as_str().eq_ignore_ascii_case(clean))
            });

        let mut deps = Scratch::new();
        let mut dependents = Scratch::new();
        let mut exports = Scratch::new();
        let mut design_docs = Scratch::new();

        if let Some(c) = crate_match {
            let mut seen_docs = BTreeSet::new();
            let mut docs_by_id = BTreeMap::new();
            for doc in index.docs.as_slice() {
                docs_by_id.insert(doc.id.as_str(), doc);
            }
            let mut export_names = BTreeSet::new();
            for ex in c.exports.as_slice() {
                export_names.insert(ex.name.as_str());
            }
            for d in c.deps.as_slice() {
                deps.push(Text::from_str(d.as_str()));
            }
            for ex in c.exports.as_slice().iter().take(24) {
                exports.push(AreaExport {
                    kind: Text::from_str(ex.kind.as_str()),
                    name: Text::from_str(ex.name.as_str()),
                    signature: Text::from_str(ex.signature.as_str()),
                    ptr: format_slice_ptr(c.entry_file.as_str(), ex.line, ex.end_line, alloc),
                });
            }

            // Traverse graph edges connected to this crate.
            let mut graph_kb_ids = BTreeSet::new();
            for edge in index.edges.as_slice() {
                if edge.kind == EdgeKind::DependsOn && edge.to.as_str() == c.id.as_str() {
                    if let Some(dep_name) = edge.from.as_str().strip_prefix("crate:") {
                        dependents.push(Text::from_str(dep_name));
                    }
                } else if edge.kind == EdgeKind::DesignedBy && edge.from.as_str() == c.id.as_str() {
                    if let Some(d) = docs_by_id.get(edge.to.as_str()) {
                        if !seen_docs.insert(d.path.as_str()) {
                            continue;
                        }
                        design_docs.push(AreaDoc {
                            status: d.effective_status(alloc),
                            path: Text::from_str(d.path.as_str()),
                            title: Text::from_str(d.title.as_str()),
                            ptr: format_slice_ptr(d.path.as_str(), 1, d.line_count, alloc),
                            relation: Text::from_str("designed_by"),
                        });
                    }
                } else if edge.kind == EdgeKind::AppliesTo && edge.to.as_str() == c.id.as_str() {
                    graph_kb_ids.insert(edge.from.as_str());
                }
            }
            docs_by_id.drop_with(alloc);
            seen_docs.drop_with(alloc);
            dependents.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));

            // Collect candidate KB notes: exact path/crate matches first (tier 0), indirect mentions second (tier 1).
            let mut kb_cands = Scratch::new();
            let mut kb_stale_omitted = 0u32;
            for (idx, n) in index.notes.as_slice().iter().enumerate() {
                let exact = note_matches_crate_name(n, c.name.as_str())
                    || n.paths.as_slice().iter().any(|p| {
                        p.as_str() == c.path.as_str()
                            || p.as_str()
                                .strip_prefix(c.path.as_str())
                                .is_some_and(|rest| rest.starts_with('/'))
                    });
                let indirect = !exact
                    && (graph_kb_ids.contains(n.id.as_str())
                        || contains_ci(n.area.as_str(), c.name.as_str())
                        || contains_ci(n.summary.as_str(), c.name.as_str())
                        || n.symbols
                            .as_slice()
                            .iter()
                            .any(|sym| export_names.contains(sym.as_str())));

                let tier = if exact {
                    0u8
                } else if indirect {
                    1u8
                } else {
                    continue;
                };

                if !n.fresh && !opts.include_stale {
                    kb_stale_omitted = kb_stale_omitted.saturating_add(1);
                    continue;
                }
                kb_cands.push((tier, idx, n));
            }

            graph_kb_ids.drop_with(alloc);
            export_names.drop_with(alloc);
            let kb = pack_area_kb(kb_cands)?;

            return Ok(AreaReport {
                target: Text::from_str(target),
                found_crate: true,
                crate_name: Some(Text::from_str(c.name.as_str())),
                status: Some(Text::from_str(c.status.as_str())),
                domain: Text::from_str(c.domain.as_str()),
                ptr: Some(format_slice_ptr(c.entry_file.as_str(), 1, c.entry_lines, alloc)),
                summary: Some(Text::from_str(c.summary.as_str())),
                deps,
                dependents,
                exports,
                design_docs,
                kb,
                kb_stale_omitted,
            });
        }

        // Topic / domain fallback: gather matching docs and budgeted KB notes for the topic string.
        let domain = crate::tree::classify_domain(clean);
        for d in index.docs.as_slice() {
            if contains_ci(d.path.as_str(), clean)
                || contains_ci(d.title.as_str(), clean)
                || d.domain.as_str().eq_ignore_ascii_case(clean)
            {
                if design_docs.len() < 12 {
                    design_docs.push(AreaDoc {
                        status: d.effective_status(alloc),
                        path: Text::from_str(d.path.as_str()),
                        title: Text::from_str(d.title.as_str()),
                        ptr: format_slice_ptr(d.path.as_str(), 1, d.line_count, alloc),
                        relation: Text::from_str("topic"),
                    });
                }
            }
        }

        let mut kb_cands = Scratch::new();
        let mut kb_stale_omitted = 0u32;
        for (idx, n) in index.notes.as_slice().iter().enumerate() {
            let exact = n.tags.as_slice().iter().any(|t| t.as_str().eq_ignore_ascii_case(clean))
                || n.paths.as_slice().iter().any(|p| p.as_str().eq_ignore_ascii_case(clean))
                || n.domain.as_str().eq_ignore_ascii_case(clean);
            let indirect = !exact
                && (contains_ci(n.area.as_str(), clean) || contains_ci(n.summary.as_str(), clean));
            let tier = if exact {
                0u8
            } else if indirect {
                1u8
            } else {
                continue;
            };
            if !n.fresh && !opts.include_stale {
                kb_stale_omitted = kb_stale_omitted.saturating_add(1);
                continue;
            }
            kb_cands.push((tier, idx, n));
        }

        let kb = pack_area_kb(kb_cands)?;

        Ok(AreaReport {
            target: Text::from_str(target),
            found_crate: false,
            crate_name: None,
            status: None,
            domain: Text::from_str(domain),
            ptr: None,
            summary: None,
            deps,
            dependents,
            exports,
            design_docs,
            kb,
            kb_stale_omitted,
        })
    }
}

/// Orders KB candidates by `(match_tier, !fresh, kb_priority, note_id)` and packs up to
/// [`AREA_KB_MAX_ENTRIES`] entries within [`AREA_KB_BUDGET_TOKENS`] rendered `blaze-tab` tokens.
fn pack_area_kb<'a>(
    mut cands: Scratch<'a, (u8, usize, &AgentNoteNode<'_>)>,
) -> Result<Scratch<'a, AreaNote<'a>>, SearchError<'a>> using alloc: Alloc<'a> {
    cands.sort_unstable_by(|&(ta, ia, na), &(tb, ib, nb)| {
        ta.cmp(&tb)
            .then_with(|| nb.fresh.cmp(&na.fresh))
            .then_with(|| na.kind.kb_priority().cmp(&nb.kind.kb_priority()))
            .then_with(|| na.note_id.as_str().cmp(nb.note_id.as_str()))
            .then_with(|| ia.cmp(&ib))
    });

    let mut kb = Scratch::new();
    for (_, _, n) in cands {
        if kb.len() >= AREA_KB_MAX_ENTRIES {
            break;
        }
        kb.push(AreaNote {
            kind: Text::from_str(n.kind.as_str()),
            note_id: Text::from_str(n.note_id.as_str()),
            state: Text::from_str(if n.fresh { "fresh" } else { "stale" }),
            ptr: n.ptr(alloc),
            summary: Text::from_str(n.summary.as_str()),
        });
        let val = kb.as_slice().to_value(alloc);
        // Admit a candidate only if its complete rendered prefix fits the budget.
        let rendered = render_tab(&val, alloc).map_err(SearchError::BudgetRender)?;
        if estimate_tokens(rendered.as_str()) > AREA_KB_BUDGET_TOKENS {
            kb.pop();
            break;
        }
    }
    Ok(kb)
}

fn contains_ci(haystack: &str, needle: &str) -> bool {
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    if nb.is_empty() || nb.len() > hb.len() {
        return false;
    }
    hb.windows(nb.len()).any(|w| {
        w.iter()
            .zip(nb.iter())
            .all(|(a, b)| a.to_ascii_lowercase() == b.to_ascii_lowercase())
    })
}
