//! 3-level Hierarchical Summary Tree, incremental BLAKE3 ingestion, and deterministic CBOR cache.
//!
//! - **Level 0**: [`DomainSummary`] — architectural domain map across crates, docs, and agent notes.
//! - **Level 1**: [`CrateNode`], [`DocNode`], [`AgentNoteNode`] — unified concept nodes with status badges.
//! - **Level 2**: [`SlicePtr`] (`file#Lstart-Lend`) — exact line ranges on headings, exports, and notes.

use core::fmt;

use blaze_cbor::{Decoder, Event, Limits as CborLimits};
use blaze_data::{Map, RecordBuilder, ToValue, Value};
use blaze_own::cap::{BTreeMap, BTreeSet};
use blaze_own::{Alloc, DropWith, LinearGuard, Vec as DataVec};
use blaze_tool_rt::guarded::{Guarded, Scratch, guard};

use crate::Text;
use crate::embed::{EmbedError, EmbeddingStore};
use crate::format::DataFields;
use crate::graph::{EdgeKind, GraphEdge, build_edges};

/// On-disk cache schema version. Incompatible versions are refused and rebuilt cleanly (Rule 26).
// V3 lacks entry signatures, private functions and expression terms.
pub const SCHEMA_VERSION: u32 = 4;

// As in blaze-cbor, cap reservations until elements are validated. A list of nulls
// costs one encoded byte per item but would reserve a full node for each.
pub(crate) const MAX_CACHE_RESERVE: usize = 4096;

/// Maximum excerpt bytes kept per heading slice.
const MAX_HEADING_EXCERPT_BYTES: usize = 240;
/// Maximum cleaned prose bytes stored in `DocNode::body_terms` for BM25 indexing.
const MAX_DOC_BODY_BYTES: usize = 2400;
/// Maximum detail bytes stored in `AgentNoteNode::detail`.
const MAX_NOTE_DETAIL_BYTES: usize = 1000;

/// Lifecycle status of a workspace crate.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum CrateStatus {
    Live,
    Parked,
    Experimental,
}

impl CrateStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            CrateStatus::Live => "live",
            CrateStatus::Parked => "parked",
            CrateStatus::Experimental => "experimental",
        }
    }

    pub fn from_label(s: &str) -> Option<Self> {
        match s {
            "live" => Some(CrateStatus::Live),
            "parked" => Some(CrateStatus::Parked),
            "experimental" => Some(CrateStatus::Experimental),
            _ => None,
        }
    }
}

/// Front-matter status of a document under `docs/`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum DocStatus {
    Current,
    Plan,
    Record,
    Superseded,
    Unmarked,
}

impl DocStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            DocStatus::Current => "current",
            DocStatus::Plan => "plan",
            DocStatus::Record => "record",
            DocStatus::Superseded => "superseded",
            DocStatus::Unmarked => "unmarked",
        }
    }

    pub fn from_label(s: &str) -> Option<Self> {
        match s {
            "current" => Some(DocStatus::Current),
            "plan" => Some(DocStatus::Plan),
            "record" => Some(DocStatus::Record),
            "superseded" => Some(DocStatus::Superseded),
            "unmarked" => Some(DocStatus::Unmarked),
            _ => None,
        }
    }
}

/// Category of a knowledge-base entry under `agents/kb/`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum NoteKind {
    Invariant,
    Gotcha,
    Howto,
    DeadEnd,
    Baseline,
}

impl NoteKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            NoteKind::Invariant => "invariant",
            NoteKind::Gotcha => "gotcha",
            NoteKind::Howto => "howto",
            NoteKind::DeadEnd => "dead_end",
            NoteKind::Baseline => "baseline",
        }
    }

    pub fn from_label(s: &str) -> Option<Self> {
        match s {
            "invariant" | "fact" => Some(NoteKind::Invariant),
            "gotcha" => Some(NoteKind::Gotcha),
            "howto" => Some(NoteKind::Howto),
            "dead_end" | "dead-end" => Some(NoteKind::DeadEnd),
            "baseline" => Some(NoteKind::Baseline),
            _ => None,
        }
    }

    /// Priority rank for budgeted KB surfacing (`DeadEnd > Gotcha > Invariant > Howto > Baseline`;
    /// smaller number = higher priority).
    pub const fn kb_priority(self) -> u8 {
        match self {
            NoteKind::DeadEnd => 0,
            NoteKind::Gotcha => 1,
            NoteKind::Invariant => 2,
            NoteKind::Howto => 3,
            NoteKind::Baseline => 4,
        }
    }
}

/// Level-2 exact source/document slice pointer (`path#Lstart-Lend`).
pub struct SlicePtr<'a> {
    pub path: Text<'a>,
    pub start_line: u32,
    pub end_line: u32,
}

impl<'a> SlicePtr<'a> {
    pub fn format_ptr(&self, alloc: Alloc<'a>) -> Text<'a> {
        with alloc = alloc {
            Text::formatted(format_args!("{}#L{}-L{}", self.path.as_str(), self.start_line, self.end_line))
        }
    }
}

/// Formats `path#Lstart-Lend` directly from a path and 1-based inclusive line numbers.
pub fn format_slice_ptr<'a>(path: &str, start_line: u32, end_line: u32, alloc: Alloc<'a>) -> Text<'a> {
    with alloc = alloc {
        let s = start_line.max(1);
        let e = end_line.max(s);
        Text::formatted(format_args!("{path}#L{s}-L{e}"))
    }
}

/// An outlined declaration in a crate's entry file (`src/lib.rs` or `src/main.rs`).
pub struct ExportItem<'a> {
    pub kind: Text<'a>,
    pub name: Text<'a>,
    pub line: u32,
    pub end_line: u32,
    pub signature: Text<'a>,
}

impl<'a> ExportItem<'a> {
    fn clone_in<'b>(&self, alloc: Alloc<'b>) -> ExportItem<'b> {
        with alloc = alloc {
            ExportItem {
                kind: Text::from_str(self.kind.as_str()),
                name: Text::from_str(self.name.as_str()),
                line: self.line,
                end_line: self.end_line,
                signature: Text::from_str(self.signature.as_str()),
            }
        }
    }
}

fn clone_items<'a>(items: &[ExportItem<'_>], alloc: Alloc<'a>) -> Scratch<'a, ExportItem<'a>> {
    with alloc = alloc {
        let mut out = Scratch::with_capacity(items.len().min(MAX_CACHE_RESERVE));
        for item in items {
            out.push(item.clone_in(alloc));
        }
        out
    }
}

/// Level-1 concept node for a Rust crate in the workspace.
pub struct CrateNode<'a> {
    pub id: Text<'a>,
    pub name: Text<'a>,
    pub path: Text<'a>,
    pub entry_file: Text<'a>,
    pub entry_lines: u32,
    pub status: CrateStatus,
    pub domain: Text<'a>,
    pub summary: Text<'a>,
    pub design_docs: Scratch<'a, Text<'a>>,
    pub deps: Scratch<'a, Text<'a>>,
    pub exports: Scratch<'a, ExportItem<'a>>,
    pub private_fns: Scratch<'a, ExportItem<'a>>,
    pub source_terms: Text<'a>,
    pub hash: [u8; 32],
}

impl<'a> CrateNode<'a> {
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> CrateNode<'b> {
        with alloc = alloc {
            CrateNode {
                id: Text::from_str(self.id.as_str()),
                name: Text::from_str(self.name.as_str()),
                path: Text::from_str(self.path.as_str()),
                entry_file: Text::from_str(self.entry_file.as_str()),
                entry_lines: self.entry_lines,
                status: self.status,
                domain: Text::from_str(self.domain.as_str()),
                summary: Text::from_str(self.summary.as_str()),
                design_docs: clone_str_vec(&self.design_docs),
                deps: clone_str_vec(&self.deps),
                exports: clone_items(self.exports.as_slice(), alloc),
                private_fns: clone_items(self.private_fns.as_slice(), alloc),
                source_terms: Text::from_str(self.source_terms.as_str()),
                hash: self.hash,
            }
        }
    }
}

/// A Markdown heading with its exact 1-based inclusive line span and concise excerpt.
pub struct HeadingSlice<'a> {
    pub level: u8,
    pub title: Text<'a>,
    pub start_line: u32,
    pub end_line: u32,
    pub excerpt: Text<'a>,
}

impl<'a> HeadingSlice<'a> {
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> HeadingSlice<'b> {
        with alloc = alloc {
            HeadingSlice {
                level: self.level,
                title: Text::from_str(self.title.as_str()),
                start_line: self.start_line,
                end_line: self.end_line,
                excerpt: Text::from_str(self.excerpt.as_str()),
            }
        }
    }
}

/// Level-1 concept node for a Markdown document under `docs/`.
pub struct DocNode<'a> {
    pub id: Text<'a>,
    pub path: Text<'a>,
    pub status: DocStatus,
    pub phase: Option<Text<'a>>,
    pub unbuilt_count: u32,
    pub date: Option<Text<'a>>,
    pub superseded_by: Option<Text<'a>>,
    pub domain: Text<'a>,
    pub title: Text<'a>,
    pub summary: Text<'a>,
    pub line_count: u32,
    pub headings: Scratch<'a, HeadingSlice<'a>>,
    pub mentioned_crates: Scratch<'a, Text<'a>>,
    pub linked_docs: Scratch<'a, Text<'a>>,
    pub body_terms: Text<'a>,
    pub hash: [u8; 32],
}

impl<'a> DocNode<'a> {
    /// Renders `plan:<phase>` when `status == DocStatus::Plan` and `phase` is present,
    /// otherwise the plain status badge (`current`, `plan`, `record`, `superseded`, `unmarked`).
    pub fn effective_status<'b>(&self, alloc: Alloc<'b>) -> Text<'b> {
        with alloc = alloc {
            if self.status == DocStatus::Plan {
                if let Some(phase) = self.phase.as_ref().filter(|p| !p.is_empty()) {
                    return Text::formatted(format_args!("plan:{}", phase.as_str()));
                }
            }
            Text::from_str(self.status.as_str())
        }
    }

    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> DocNode<'b> {
        with alloc = alloc {
            DocNode {
                id: Text::from_str(self.id.as_str()),
                path: Text::from_str(self.path.as_str()),
                status: self.status,
                phase: self.phase.as_ref().map(|s| Text::from_str(s.as_str())),
                unbuilt_count: self.unbuilt_count,
                date: self.date.as_ref().map(|s| Text::from_str(s.as_str())),
                superseded_by: self
                    .superseded_by
                    .as_ref()
                    .map(|s| Text::from_str(s.as_str())),
                domain: Text::from_str(self.domain.as_str()),
                title: Text::from_str(self.title.as_str()),
                summary: Text::from_str(self.summary.as_str()),
                line_count: self.line_count,
                headings: {
                    let mut out = Scratch::with_capacity(self.headings.len().min(MAX_CACHE_RESERVE));
                    for h in self.headings.as_slice() {
                        out.push(h.clone_in(alloc));
                    }
                    out
                },
                mentioned_crates: clone_str_vec(&self.mentioned_crates),
                linked_docs: clone_str_vec(&self.linked_docs),
                body_terms: Text::from_str(self.body_terms.as_str()),
                hash: self.hash,
            }
        }
    }
}

/// Level-1 concept node for an `agents/kb/*.jsonl` knowledge-base entry.
pub struct AgentNoteNode<'a> {
    pub id: Text<'a>,
    pub path: Text<'a>,
    pub kind: NoteKind,
    pub note_id: Text<'a>,
    pub date: Option<Text<'a>>,
    pub state: Option<Text<'a>>,
    pub area: Text<'a>,
    pub domain: Text<'a>,
    pub summary: Text<'a>,
    pub detail: Text<'a>,
    pub tags: Scratch<'a, Text<'a>>,
    pub fresh: bool,
    pub paths: Scratch<'a, Text<'a>>,
    pub symbols: Scratch<'a, Text<'a>>,
    pub line: u32,
    pub hash: [u8; 32],
}

impl<'a> AgentNoteNode<'a> {
    /// Formats the Level-2 slice pointer `agents/kb/<file>.jsonl#L<line>-L<line>`.
    pub fn ptr<'b>(&self, alloc: Alloc<'b>) -> Text<'b> {
        format_slice_ptr(self.path.as_str(), self.line, self.line, alloc)
    }

    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> AgentNoteNode<'b> {
        with alloc = alloc {
            AgentNoteNode {
                id: Text::from_str(self.id.as_str()),
                path: Text::from_str(self.path.as_str()),
                kind: self.kind,
                note_id: Text::from_str(self.note_id.as_str()),
                date: self.date.as_ref().map(|s| Text::from_str(s.as_str())),
                state: self.state.as_ref().map(|s| Text::from_str(s.as_str())),
                area: Text::from_str(self.area.as_str()),
                domain: Text::from_str(self.domain.as_str()),
                summary: Text::from_str(self.summary.as_str()),
                detail: Text::from_str(self.detail.as_str()),
                tags: clone_str_vec(&self.tags),
                fresh: self.fresh,
                paths: clone_str_vec(&self.paths),
                symbols: clone_str_vec(&self.symbols),
                line: self.line,
                hash: self.hash,
            }
        }
    }
}

/// Top-level KB freshness summary surfaced in `blaze-ctx map`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct KbSummary {
    pub fresh: u32,
    pub stale: u32,
    pub dead_ends: u32,
    pub baselines: u32,
}

/// Level-0 architectural domain roll-up.
pub struct DomainSummary<'a> {
    pub domain: Text<'a>,
    pub crate_count: u32,
    pub live_crates: u32,
    pub parked_crates: u32,
    pub experimental_crates: u32,
    pub doc_count: u32,
    pub note_count: u32,
    pub kb_fresh: u32,
    pub key_crates: Scratch<'a, Text<'a>>,
    pub key_docs: Scratch<'a, Text<'a>>,
}

/// Sans-IO input for one crate directory.
pub struct CrateSnapshot<'s> {
    /// Repo-relative crate directory, e.g. `"crates/blaze-ty"`.
    pub dir: &'s str,
    /// Raw bytes of `<dir>/Cargo.toml`.
    pub cargo_toml: &'s [u8],
    /// Repo-relative path to primary Rust entry file (`src/lib.rs` or `src/main.rs`), if any.
    pub entry_path: Option<&'s str>,
    /// Raw bytes of the entry file, if any.
    pub entry_bytes: Option<&'s [u8]>,
}

/// Sans-IO input for one raw file (doc or KB JSONL).
pub struct FileSnapshot<'s> {
    /// Repo-relative POSIX path, e.g. `"docs/plan/design/ctx.md"`.
        pub path: &'s str,
    pub bytes: &'s [u8],
}

/// Full repository snapshot passed into the pure sans-IO indexer.
pub struct RepoSnapshot<'s> {
    /// Workspace `[workspace].exclude` entries from root `Cargo.toml`.
    pub excluded_paths: &'s [&'s str],
    pub crates: &'s [CrateSnapshot<'s>],
    pub docs: &'s [FileSnapshot<'s>],
    pub kb_facts: Option<FileSnapshot<'s>>,
    pub kb_dead_ends: Option<FileSnapshot<'s>>,
    pub kb_baselines: Option<FileSnapshot<'s>>,
    /// SHA-256 digests of anchored workspace files referenced by `path_hashes` in KB entries.
    pub anchor_sha256: &'s [(&'s str, [u8; 32])],
}

/// Counters reported by an incremental index build.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexStats {
    pub total_domains: u32,
    pub total_crates: u32,
    pub total_docs: u32,
    pub total_notes: u32,
    pub total_edges: u32,
    pub reused: u32,
    pub reindexed: u32,
    pub removed: u32,
}

/// Errors decoding a persisted `.blaze/ctx-index.cbor` cache.
pub enum CacheError<'a> {
    Cbor(blaze_cbor::Error),
    SchemaVersionMismatch { found: u64, expected: u32 },
    Malformed(Text<'a>),
    Embed(EmbedError),
}

impl fmt::Display for CacheError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CacheError::Cbor(e) => write!(f, "corrupt ctx-index CBOR: {e}"),
            CacheError::SchemaVersionMismatch { found, expected } => {
                write!(f, "ctx-index schema version mismatch: found v{found}, expected v{expected}")
            }
            CacheError::Malformed(msg) => write!(f, "malformed ctx-index cache: {}", msg.as_str()),
            CacheError::Embed(e) => write!(f, "invalid cached embeddings: {e}"),
        }
    }
}

impl fmt::Debug for CacheError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CacheError({self})")
    }
}

impl core::error::Error for CacheError<'_> {}

/// The complete 3-level repository context index.
pub struct CtxIndex<'a> {
    pub schema_version: u32,
    pub domains: Scratch<'a, DomainSummary<'a>>,
    pub crates: Scratch<'a, CrateNode<'a>>,
    pub docs: Scratch<'a, DocNode<'a>>,
    pub notes: Scratch<'a, AgentNoteNode<'a>>,
    pub edges: Scratch<'a, GraphEdge<'a>>,
    pub embeddings: EmbeddingStore<'a>,
    alloc: Alloc<'a>,
}

// A file hash covers a whole JSONL file, but each note has its own vector.
// Compare the fields used by search, independently of line moves and anchor refreshes.
enum EmbeddingInput<'n, 's> {
    File(&'n str, &'n [u8; 32]),
    Note(&'n AgentNoteNode<'s>),
    Ambiguous,
}

impl EmbeddingInput<'_, '_> {
    fn unchanged(&self, old: &EmbeddingInput<'_, '_>) -> bool {
        if let (Self::File(path, hash), EmbeddingInput::File(prev_path, prev_hash)) = (self, old) {
            return path == prev_path && hash == prev_hash;
        }
        let (Self::Note(n), EmbeddingInput::Note(prev)) = (self, old) else {
            return false;
        };
        let same_list = |a: &[Text<'_>], b: &[Text<'_>]| {
            a.iter().map(Text::as_str).eq(b.iter().map(Text::as_str))
        };
        n.kind == prev.kind
            && n.note_id.as_str() == prev.note_id.as_str()
            && n.area.as_str() == prev.area.as_str()
            && n.summary.as_str() == prev.summary.as_str()
            && n.detail.as_str() == prev.detail.as_str()
            && same_list(n.tags.as_slice(), prev.tags.as_slice())
            && same_list(n.paths.as_slice(), prev.paths.as_slice())
            && same_list(n.symbols.as_slice(), prev.symbols.as_slice())
    }
}

fn embedding_inputs<'n, 's, 'a>(
    crates: &'n [CrateNode<'s>],
    docs: &'n [DocNode<'s>],
    notes: &'n [AgentNoteNode<'s>],
) -> Guarded<'a, BTreeMap<&'n str, EmbeddingInput<'n, 's>>> using alloc: Alloc<'a> {
    let mut inputs = guard(BTreeMap::new(), alloc);
    let mut record = |id: &'n str, input: EmbeddingInput<'n, 's>| with alloc = alloc {
        if inputs.0.insert(id, input).is_some() {
            inputs.0.insert(id, EmbeddingInput::Ambiguous);
        }
    };
    for c in crates {
        record(c.id.as_str(), EmbeddingInput::File(c.path.as_str(), &c.hash));
    }
    for d in docs {
        record(d.id.as_str(), EmbeddingInput::File(d.path.as_str(), &d.hash));
    }
    for n in notes {
        record(n.id.as_str(), EmbeddingInput::Note(n));
    }
    inputs
}

impl<'a> CtxIndex<'a> {
    /// Creates an empty index in `alloc`.
    pub fn empty_in(alloc: Alloc<'a>) -> Self {
        with alloc = alloc {
            Self {
                schema_version: SCHEMA_VERSION,
                domains: Scratch::new(),
                crates: Scratch::new(),
                docs: Scratch::new(),
                notes: Scratch::new(),
                edges: Scratch::new(),
                embeddings: EmbeddingStore::new_in(alloc),
                alloc,
            }
        }
    }

    /// Returns the allocator backing this index.
    pub fn allocator(&self) -> Alloc<'a> {
        self.alloc
    }

    /// Computes the top-level KB freshness summary across all indexed notes.
    pub fn kb_summary(&self) -> KbSummary {
        let mut out = KbSummary::default();
        for n in self.notes.as_slice() {
            if n.fresh {
                out.fresh = out.fresh.saturating_add(1);
            } else {
                out.stale = out.stale.saturating_add(1);
            }
            match n.kind {
                NoteKind::DeadEnd => out.dead_ends = out.dead_ends.saturating_add(1),
                NoteKind::Baseline => out.baselines = out.baselines.saturating_add(1),
                NoteKind::Invariant | NoteKind::Gotcha | NoteKind::Howto => {}
            }
        }
        out
    }

    /// Incrementally builds a fresh [`CtxIndex`] from `snapshot`, reusing unchanged nodes from `existing`
    /// whenever their BLAKE3 content hash matches.
    pub fn build_incremental(
        existing: Option<&CtxIndex<'_>>,
        snapshot: &RepoSnapshot<'_>,
        alloc: Alloc<'a>,
    ) -> (Self, IndexStats) {
        with alloc = alloc {
            let mut prev_crates = LinearGuard::new(BTreeMap::<&str, usize>::new(), |v| v.drop_with(alloc));
            let mut prev_docs = LinearGuard::new(BTreeMap::<&str, usize>::new(), |v| v.drop_with(alloc));

            if let Some(old) = existing {
                for (i, c) in old.crates.as_slice().iter().enumerate() {
                    prev_crates.insert(c.path.as_str(), i);
                }
                for (i, d) in old.docs.as_slice().iter().enumerate() {
                    prev_docs.insert(d.path.as_str(), i);
                }
            }

            let mut reused = 0u32;
            let mut reindexed = 0u32;
            let mut alive_paths = LinearGuard::new(BTreeSet::<&str>::new(), |v| v.drop_with(alloc));

            // 1. Crates.
            let mut excluded = LinearGuard::new(BTreeSet::<&str>::new(), |v| v.drop_with(alloc));
            for &path in snapshot.excluded_paths {
                excluded.insert(path);
            }
            let mut crates = Scratch::with_capacity(snapshot.crates.len().min(MAX_CACHE_RESERVE));
            for snap in snapshot.crates {
                alive_paths.insert(snap.dir);
                let is_excluded = excluded.contains(snap.dir);
                let hash = hash_crate_snapshot(snap, is_excluded);
                let previous = existing.and_then(|old| prev_crates.get(snap.dir).and_then(|&i| old.crates.as_slice().get(i)));
                if let Some(node) = previous.filter(|node| node.hash == hash) {
                    crates.push(node.clone_in(alloc));
                    reused = reused.saturating_add(1);
                } else {
                    crates.push(parse_crate(snap, is_excluded, hash));
                    reindexed = reindexed.saturating_add(1);
                }
            }
            crates.sort_unstable_by(|a, b| a.name.cmp(&b.name).then_with(|| a.path.cmp(&b.path)));

            // 2. Docs.
            let mut docs = Scratch::with_capacity(snapshot.docs.len().min(MAX_CACHE_RESERVE));
            for snap in snapshot.docs {
                alive_paths.insert(snap.path);
                let hash = blaze_blake3::hash(snap.bytes);
                let previous = existing.and_then(|old| prev_docs.get(snap.path).and_then(|&i| old.docs.as_slice().get(i)));
                if let Some(node) = previous.filter(|node| node.hash == hash) {
                    docs.push(node.clone_in(alloc));
                    reused = reused.saturating_add(1);
                } else {
                    docs.push(parse_doc(snap, hash));
                    reindexed = reindexed.saturating_add(1);
                }
            }
            docs.sort_unstable_by(|a, b| a.path.cmp(&b.path));

            // 3. KB notes (`agents/kb/{facts,dead_ends,baselines}.jsonl`).
            let mut anchors = LinearGuard::new(BTreeMap::<&str, [u8; 32]>::new(), |v| v.drop_with(alloc));
            for &(path, digest) in snapshot.anchor_sha256 {
                // Direct snapshots can bypass the CLI's anchor scan.
                if let Ok(rel) = bstd::safety::SafeRelPath::parse(path) {
                    anchors.insert(rel.as_str(), digest);
                }
            }

            let mut notes = Scratch::new();

            for &(source, maybe_snap) in &[
                (KbSource::Facts, snapshot.kb_facts.as_ref()),
                (KbSource::DeadEnds, snapshot.kb_dead_ends.as_ref()),
                (KbSource::Baselines, snapshot.kb_baselines.as_ref()),
            ] {
                let Some(snap) = maybe_snap else {
                    continue;
                };
                let file_hash = hash_kb_snapshot(snap, source, &anchors);
                let mut reused_from_file = false;
                if let Some(old) = existing {
                    let mut matched = 0usize;
                    let mut all_match = true;
                    for n in old.notes.as_slice() {
                        if n.path.as_str() == snap.path {
                            if n.hash == file_hash {
                                matched += 1;
                            } else {
                                all_match = false;
                                break;
                            }
                        }
                    }
                    if all_match && matched > 0 {
                        for n in old.notes.as_slice() {
                            if n.path.as_str() == snap.path {
                                notes.push(n.clone_in(alloc));
                                reused = reused.saturating_add(1);
                            }
                        }
                        reused_from_file = true;
                    }
                }
                if !reused_from_file {
                    let parsed = parse_kb_jsonl(snap, source, &anchors, file_hash);
                    for n in parsed {
                        notes.push(n);
                        reindexed = reindexed.saturating_add(1);
                    }
                }
            }
            notes.sort_unstable_by(|a, b| {
                (&a.path, a.line, &a.id).cmp(&(&b.path, b.line, &b.id))
            });

            // Wait for the entire snapshot: a later duplicate invalidates an earlier match.
            let dim = existing.map_or(0, |old| old.embeddings.dim());
            let embeddings = if let Some(old) = existing.filter(|old| !old.embeddings.is_empty()) {
                let previous = embedding_inputs(old.crates.as_slice(), old.docs.as_slice(), old.notes.as_slice());
                let current = embedding_inputs(crates.as_slice(), docs.as_slice(), notes.as_slice());
                old.embeddings.clone_filtered_in(alloc, |id| {
                    current.0.get(id).zip(previous.0.get(id)).is_some_and(|(input, prev)| input.unchanged(prev))
                })
            } else {
                EmbeddingStore::with_dim_in(dim, alloc)
            };

            // Count removed paths/notes from previous index.
            let mut removed = 0u32;
            if let Some(old) = existing {
                for c in old.crates.as_slice() {
                    if !alive_paths.contains(c.path.as_str()) {
                        removed = removed.saturating_add(1);
                    }
                }
                for d in old.docs.as_slice() {
                    if !alive_paths.contains(d.path.as_str()) {
                        removed = removed.saturating_add(1);
                    }
                }
                let mut alive_note_ids = LinearGuard::new(BTreeSet::new(), |v| v.drop_with(alloc));
                for note in notes.as_slice() {
                    alive_note_ids.insert(note.id.as_str());
                }
                for n in old.notes.as_slice() {
                    if !alive_note_ids.contains(n.id.as_str()) {
                        removed = removed.saturating_add(1);
                    }
                }
            }

            // Fast path: when an existing index matches 100% of hashes with zero additions/changes/removals,
            // reuse its prebuilt graph edges directly without re-running edge discovery.
            let edges = match existing {
                Some(old) if reindexed == 0 && removed == 0 => {
                    let mut cloned = Scratch::with_capacity(old.edges.len().min(MAX_CACHE_RESERVE));
                    for e in old.edges.as_slice() {
                        cloned.push(e.clone_in(alloc));
                    }
                    cloned
                }
                Some(_) | None => build_edges(crates.as_slice(), docs.as_slice(), notes.as_slice()),
            };

            // 5. Build Level-0 domain summaries.
            let domains = build_domains(
                crates.as_slice(),
                docs.as_slice(),
                notes.as_slice(),
                edges.as_slice(),
            );

            let stats = IndexStats {
                total_domains: u32::try_from(domains.len()).unwrap_or(u32::MAX),
                total_crates: u32::try_from(crates.len()).unwrap_or(u32::MAX),
                total_docs: u32::try_from(docs.len()).unwrap_or(u32::MAX),
                total_notes: u32::try_from(notes.len()).unwrap_or(u32::MAX),
                total_edges: u32::try_from(edges.len()).unwrap_or(u32::MAX),
                reused,
                reindexed,
                removed,
            };

            let index = CtxIndex {
                schema_version: SCHEMA_VERSION,
                domains,
                crates,
                docs,
                notes,
                edges,
                embeddings,
                alloc,
            };
            (index, stats)
        }
    }

    fn validate_node_ids(
        crates: &[CrateNode<'a>],
        docs: &[DocNode<'a>],
        notes: &[AgentNoteNode<'a>],
        edges: &[GraphEdge<'a>],
        embeddings: &EmbeddingStore<'a>,
        alloc: Alloc<'a>,
    ) -> Result<(), CacheError<'a>> {
        with alloc = alloc {
            if crates.iter().any(|c| c.name.as_str().trim().is_empty() || c.entry_lines == 0
                || c.id.as_str().strip_prefix("crate:") != Some(c.name.as_str()))
                || docs.iter().any(|d| d.path.as_str().trim().is_empty()
                    || d.id.as_str().strip_prefix("doc:") != Some(d.path.as_str()))
                || notes.iter().any(|n| n.note_id.as_str().trim().is_empty() || n.line == 0
                    || n.id.as_str().strip_prefix("note:").and_then(|s| s.split_once(':'))
                        != Some((n.kind.as_str(), n.note_id.as_str())))
            {
                return Err(CacheError::Malformed(Text::from_str("invalid canonical node identity or note line")));
            }
            let ids = embedding_inputs(crates, docs, notes);
            let node_count = crates.len().checked_add(docs.len()).and_then(|n| n.checked_add(notes.len()))
                .ok_or_else(|| CacheError::Malformed(Text::from_str("node count overflow")))?;
            if ids.0.len() != node_count {
                return Err(CacheError::Malformed(Text::from_str("duplicate canonical node ID")));
            }
            if embeddings.node_ids().any(|id| ids.0.get(id).is_none()) {
                return Err(CacheError::Malformed(Text::from_str("embedding references unknown node")));
            }
            let mut previous = None;
            for edge in edges {
                let from = edge.from.as_str();
                let to = edge.to.as_str();
                let key = (from, to, edge.kind);
                let valid_kind = match edge.kind {
                    EdgeKind::DesignedBy => from.starts_with("crate:") && to.starts_with("doc:"),
                    EdgeKind::ImplementedIn => from.starts_with("doc:") && to.starts_with("crate:"),
                    EdgeKind::DependsOn => from.starts_with("crate:") && to.starts_with("crate:"),
                    EdgeKind::AppliesTo => matches!(ids.0.get(from), Some(EmbeddingInput::Note(n)) if n.fresh)
                        && (to.starts_with("crate:") || to.starts_with("doc:")),
                    EdgeKind::ReferencesDoc => from.starts_with("doc:") && to.starts_with("doc:"),
                };
                if !valid_kind || from == to || ids.0.get(from).is_none() || ids.0.get(to).is_none()
                    || previous.is_some_and(|prev| prev >= key)
                {
                    return Err(CacheError::Malformed(Text::from_str("invalid or unordered graph edge")));
                }
                previous = Some(key);
            }
            Ok(())
        }
    }

    /// Reject ambiguous node identities before replacing an existing cache.
    pub fn to_cache_cbor(&self) -> Result<Scratch<'a, u8>, CacheError<'a>> {
        EmbeddingStore::validate_cache_dim(self.embeddings.dim()).map_err(CacheError::Embed)?;
        Self::validate_node_ids(self.crates.as_slice(), self.docs.as_slice(), self.notes.as_slice(),
            self.edges.as_slice(), &self.embeddings, self.alloc)?;
        Ok(self.to_cbor())
    }

    /// Encodes this index into deterministic RFC 8949 CBOR bytes.
    pub fn to_cbor(&self) -> Scratch<'a, u8> {
        let encoded = blaze_cbor::to_vec_in(&self.to_value(self.alloc), self.alloc);
        with alloc = self.alloc {
            let mut bytes = Scratch::with_capacity(encoded.len().min(MAX_CACHE_RESERVE));
            bytes.extend_from_slice(encoded.as_slice());
            bytes
        }
    }

    /// Decodes a [`CtxIndex`] from deterministic CBOR bytes, validating `schema_version`.
    pub fn from_cbor(bytes: &[u8], alloc: Alloc<'a>) -> Result<Self, CacheError<'a>> {
        // Deepest v4 path: root -> crates -> crate -> exports -> item.
        // Stream first so malformed tails and large arrays of nulls never allocate a Value tree.
        let limits = CborLimits { most_depth: 5, ..CborLimits::SHIPPED };
        let mut decoder = Decoder::new_in(bytes, limits, alloc).map_err(CacheError::Cbor)?;
        let mut depth = 0usize;
        let mut embeddings = false;
        while let Some(item) = decoder.next().map_err(CacheError::Cbor)? {
            let valid = match item.event {
                Event::StartMap { len } => {
                    depth = depth.saturating_add(1);
                    match depth {
                        1 => (1..=6).contains(&len),
                        2 => embeddings && len == 2,
                        // Each vector must have a distinct node, costing at least 14 fields.
                        3 if embeddings => len <= CborLimits::MOST_VALUES / 14,
                        3 => (3..=17).contains(&len),
                        5 => len == 5,
                        _ => false,
                    }
                }
                Event::StartList { .. } => {
                    depth = depth.saturating_add(1);
                    !embeddings && matches!(depth, 2 | 4)
                }
                Event::EndMap | Event::EndList => {
                    depth = depth.saturating_sub(1);
                    true
                }
                Event::Key(key) => {
                    if depth == 1 {
                        embeddings = key == "embeddings";
                    }
                    !key.is_empty()
                }
                Event::Int(n) => n.as_u64().is_some()
                    && (matches!(depth, 1 | 5) || (depth == 2 && embeddings) || (depth == 3 && !embeddings)),
                Event::Bool(_) => depth == 3 && !embeddings,
                Event::Bytes(raw) => depth == 3 && !raw.is_empty(),
                Event::Text(_) => !embeddings && matches!(depth, 3..=5),
                Event::Null | Event::Float(_) => false,
            };
            if !valid {
                return with alloc = alloc { Err(CacheError::Malformed(Text::from_str("invalid cache structure"))) };
            }
        }
        let val = blaze_cbor::read_in(bytes, limits, alloc).map_err(CacheError::Cbor)?;
        Self::from_value(&val, alloc)
    }

    /// Serializes this index into a [`blaze_data::Value`].
    pub fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut root = Map::with_capacity_in(7, alloc);
        root.field("schema_version", self.schema_version.to_value(alloc), alloc);
        root.field("crates", self.crates.as_slice().to_value(alloc), alloc);
        root.field("docs", self.docs.as_slice().to_value(alloc), alloc);
        root.field("notes", self.notes.as_slice().to_value(alloc), alloc);
        root.field("edges", self.edges.as_slice().to_value(alloc), alloc);
        root.field("embeddings", self.embeddings.to_value(alloc), alloc);

        Value::Map(root)
    }

    /// Deserializes a [`CtxIndex`] from a [`blaze_data::Value`].
    pub fn from_value(value: &Value<Alloc<'a>>, alloc: Alloc<'a>) -> Result<Self, CacheError<'a>> {
        with alloc = alloc {
            let Value::Map(root) = value else {
                return Err(CacheError::Malformed(Text::from_str("root is not a map")));
            };
            let found_ver = req_u64(root, "schema_version")?;
            if found_ver != u64::from(SCHEMA_VERSION) {
                return Err(CacheError::SchemaVersionMismatch { found: found_ver, expected: SCHEMA_VERSION });
            }

            let crates_raw = req_list(root, "crates")?;
            let mut crates = Scratch::with_capacity(crates_raw.len().min(MAX_CACHE_RESERVE));
            for item in crates_raw {
                crates.push(crate_from_value(item)?);
            }

            let docs_raw = req_list(root, "docs")?;
            let mut docs = Scratch::with_capacity(docs_raw.len().min(MAX_CACHE_RESERVE));
            for item in docs_raw {
                docs.push(doc_from_value(item)?);
            }

            let notes_raw = req_list(root, "notes")?;
            let mut notes = Scratch::with_capacity(notes_raw.len().min(MAX_CACHE_RESERVE));
            for item in notes_raw {
                notes.push(note_from_value(item)?);
            }

            let edges_raw = req_list(root, "edges")?;
            let mut edges = Scratch::with_capacity(edges_raw.len().min(MAX_CACHE_RESERVE));
            for item in edges_raw {
                let Value::Map(em) = item else {
                    return Err(CacheError::Malformed(Text::from_str("edge is not a map")));
                };
                let from = req_text(em, "from")?;
                let to = req_text(em, "to")?;
                let kind_str = req_text(em, "kind")?;
                let kind = EdgeKind::from_label(kind_str.as_str()).ok_or_else(|| {
                    CacheError::Malformed(Text::formatted(format_args!("unknown edge kind: {}", kind_str.as_str())))
                })?;
                edges.push(GraphEdge { from, to, kind });
            }

            let embeddings = match root.get("embeddings") {
                Some(v) => EmbeddingStore::from_value(v, alloc).map_err(CacheError::Embed)?,
                None => return Err(CacheError::Malformed(Text::from_str("missing embeddings"))),
            };
            Self::validate_node_ids(crates.as_slice(), docs.as_slice(), notes.as_slice(),
                edges.as_slice(), &embeddings, alloc)?;

            let domains = build_domains(
                crates.as_slice(),
                docs.as_slice(),
                notes.as_slice(),
                edges.as_slice(),
            );

            Ok(CtxIndex {
                schema_version: SCHEMA_VERSION,
                domains,
                crates,
                docs,
                notes,
                edges,
                embeddings,
                alloc,
            })
        }
    }
}

/// Maps a crate name, doc path, or topic hint to its Level-0 architectural domain.
pub fn classify_domain(hint: &str) -> &'static str {
    let norm = hint.trim().trim_start_matches("crates/").trim_end_matches('/');
    // Exact crate matches first to avoid prefix collisions (e.g. `blaze-c` vs `blaze-core`/`blaze-cbor`).
    match norm {
        "blaze-c" | "blaze-build" | "blaze-lir" | "blaze-emit" | "blaze-tier"
        | "blaze-rungs" | "blaze-rung-tiers" | "blaze-ladder" | "blaze-code" | "blaze-native" | "blaze-export"
        | "target-features" => return "backend",
        "blaze-core" | "blaze-run" | "blaze-drive" | "blaze-cli" | "blaze-engine" | "blaze-graph" | "blaze-launch"
        | "blaze-launch-rt" | "blaze-launcher" | "blaze-inproc" | "blaze-inproc-rt" | "blaze-spawn"
        | "blaze-proc-macro" | "blaze-macro-run" | "blaze-comptime" | "blaze-comptime-sys"
        | "blaze-hvbox" => return "runtime-and-exec",
        "blaze-ctx" | "blaze-data" | "blaze-cbor" | "blaze-json" | "blaze-tab" | "blaze-toml" | "blaze-base64"
        | "blaze-parquet" | "blaze-arrow-ipc" | "blaze-squeeze" | "blaze-deflate" | "blaze-zstd" | "blaze-tar"
        | "blaze-semver" | "blaze-text" | "blaze-text-size" | "blaze-tokens" => return "data-and-formats",
        "blaze-cas" | "blaze-keyed" | "blaze-format" | "blaze-format-core" | "blaze-record" | "blaze-remote"
        | "blaze-fetch" | "blaze-cert" | "blaze-store-check" | "blaze-reclaim" | "blaze-roots" | "blaze-facts"
        | "blaze-id" | "blaze-ids" | "blaze-world" | "blaze-unit-graph"
        | "blaze-units" | "blaze-manifest" | "blaze-pins" | "blaze-toolchain" | "blaze-audit"
        | "blaze-new" | "blaze-build-script" => return "storage-and-cache",
        "blaze-std" | "blaze-own" | "blaze-mem" | "blaze-columns" | "blaze-kit" | "blaze-swiss"
        | "blaze-hash" | "blaze-hashcons" | "blaze-radix" | "blaze-sort" | "blaze-memchr" | "blaze-int"
        | "blaze-bitflags" | "blaze-bytes" | "blaze-blake3" | "blaze-sha256" | "blaze-ed25519" | "blaze-rng"
        | "blaze-unicode" | "blaze-spin" | "blaze-queue" | "blaze-sys" | "blaze-apple-sdk" | "blaze-bstd-convert"
        | "blaze-cast" | "blaze-cond" | "blaze-algebra" | "blaze-math" | "blaze-glob" | "blaze-phf"
        | "paths" | "stdx" => return "std-and-memory",
        "blaze-http" | "blaze-h1" | "blaze-h2" | "blaze-url" | "blaze-git" | "blaze-git-fetch" | "blaze-sql"
        | "blaze-sqlite" | "blaze-pg" | "blaze-protocol" => return "network-and-db",
        "blaze-ecs" | "blaze-ecs-wasm" | "blaze-ui" | "blaze-ui-wasm" | "blaze-site" | "blaze-site-wasm"
        | "blaze-vt" | "blaze-screen" | "blaze-cad" | "blaze-cad-cloth" | "blaze-cad-field" | "blaze-cad-mesh"
        | "blaze-cad-out" | "blaze-cad-picture" | "blaze-pbr" | "gpu" | "gpu-macros" | "harness" => {
            return "ui-cad-and-site";
        }
        "blaze-lint" | "blaze-lint-defs" | "blaze-fmt" | "blaze-sim" | "blaze-check" | "blaze-fuzz"
        | "blaze-trace" | "blaze-meter" | "blaze-watch" | "blaze-alloc-count" | "blaze-report"
        | "blaze-ask" | "blaze-answer" | "blaze-script" | "blaze-v2-proof"
        | "blaze-base-tools" | "test-utils" => return "lint-test-and-obs",
        _ => {}
    }

    let lower_bytes = norm.as_bytes();
    let has = |needle: &str| contains_ascii_ci(lower_bytes, needle.as_bytes());

    if has("blaze-ty")
        || has("typeck")
        || has("blaze-solve")
        || has("solve")
        || has("blaze-impls")
        || has("blaze-scope")
        || has("blaze-expand")
        || has("file-items")
        || has("blaze-surface")
        || has("blaze-lex")
        || has("blaze-zir")
        || has("blaze-flow")
        || has("borrow")
        || has("consteval")
        || has("blaze-zir")
        || has("parser")
        || has("syntax")
        || has("rustc_")
        || has("const-ast")
        || has("edition")
        || has("intern")
        || has("refined")
        || has("hir")
        || has("mir")
        || has("type-of")
        || has("error-sets")
        || has("records")
    {
        return "frontend";
    }

    if has("blaze-data")
        || has("blaze-cbor")
        || has("blaze-json")
        || has("blaze-tab")
        || has("blaze-toml")
        || has("blaze-ctx")
        || has("parquet")
        || has("arrow-ipc")
        || has("deflate")
        || has("zstd")
        || has("semver")
        || has("serial")
        || has("/ctx.md")
    {
        return "data-and-formats";
    }

    if has("blaze-lir")
        || has("blaze-emit")
        || has("blaze-tier")
        || has("blaze-rung")
        || has("blaze-ladder")
        || has("blaze-export")
        || has("backend")
        || has("codegen")
        || has("aarch64")
        || has("llvm")
        || has("cranelift")
        || has("pgo")
        || has("jit")
    {
        return "backend";
    }

    if has("blaze-core")
        || has("blaze-run")
        || has("blaze-drive")
        || has("blaze-cli")
        || has("blaze-engine")
        || has("blaze-graph")
        || has("blaze-launch")
        || has("blaze-inproc")
        || has("blaze-spawn")
        || has("proc-macro")
        || has("native-macro")
        || has("macro-run")
        || has("comptime")
        || has("hvbox")
        || has("sandbox")
        || has("fiber")
        || has("hermetic")
        || has("parallel")
    {
        return "runtime-and-exec";
    }

    if has("blaze-cas")
        || has("blaze-keyed")
        || has("blaze-format")
        || has("blaze-record")
        || has("blaze-remote")
        || has("blaze-fetch")
        || has("blaze-cert")
        || has("store")
        || has("reclaim")
        || has("manifest")
        || has("toolchain")
        || has("audit")
        || has("cache")
        || has("persist")
        || has("identity")
        || has("bottom")
        || has("build-script")
    {
        return "storage-and-cache";
    }

    if has("blaze-std")
        || has("bstd")
        || has("blaze-own")
        || has("blaze-mem")
        || has("malloc")
        || has("blaze-columns")
        || has("blake3")
        || has("sha256")
        || has("ed25519")
        || has("memory")
        || has("alloc")
    {
        return "std-and-memory";
    }

    if has("http")
        || has("blaze-url")
        || has("blaze-git")
        || has("git-status")
        || has("sql")
        || has("sqlite")
        || has("network")
        || has("protocol")
    {
        return "network-and-db";
    }

    if has("blaze-ecs")
        || has("blaze-ui")
        || has("blaze-site")
        || has("blaze-vt")
        || has("vt.md")
        || has("vt-inventory")
        || has("screen")
        || has("blaze-cad")
        || has("harness")
        || has("terminal")
    {
        return "ui-cad-and-site";
    }

    if has("lint")
        || has("blaze-fmt")
        || has("blaze-sim")
        || has("fuzz")
        || has("bench")
        || has("profile")
        || has("trace")
        || has("meter")
        || has("watch")
        || has("report")
        || has("astlog")
        || has("smoke")
        || has("test")
        || has("invariant")
        || has("proof")
    {
        return "lint-test-and-obs";
    }

    "other"
}

// ---------------------------------------------------------------------------
// Incremental Hashing & Parsers
// ---------------------------------------------------------------------------

fn hash_crate_snapshot(snap: &CrateSnapshot<'_>, is_excluded: bool) -> [u8; 32] {
    let manifest_hash = blaze_blake3::hash(snap.cargo_toml);
    let entry_hash = match snap.entry_bytes {
        Some(b) => blaze_blake3::hash(b),
        None => [0u8; 32],
    };
    // Moving identical source from lib.rs to main.rs changes every export pointer.
    let path_hash = match snap.entry_path {
        Some(path) => blaze_blake3::hash(path.as_bytes()),
        None => [0u8; 32],
    };
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"ctx:source:inner-docs:v1");
    hasher.update(&manifest_hash);
    hasher.update(&entry_hash);
    hasher.update(&[u8::from(is_excluded)]);
    hasher.update(&path_hash);
    hasher.finalize()
}

fn drain_sorted_text<'a>(set: &mut BTreeSet<Text<'a>>) -> Scratch<'a, Text<'a>> using alloc: Alloc<'a> {
    let mut out = Scratch::with_capacity(set.len().min(MAX_CACHE_RESERVE));
    while let Some(value) = set.pop_first() {
        out.push(value);
    }
    out
}

fn parse_crate<'a>(
    snap: &CrateSnapshot<'_>,
    is_excluded: bool,
    hash: [u8; 32],
) -> CrateNode<'a> using alloc: Alloc<'a> {
    let fallback_name = snap.dir.rsplit('/').next().unwrap_or(snap.dir);
    let mut description = Text::new();
    let mut deps = LinearGuard::new(BTreeSet::<Text<'a>>::new(), |v| v.drop_with(alloc));
    let mut design_docs = LinearGuard::new(BTreeSet::<Text<'a>>::new(), |v| v.drop_with(alloc));

    // Index source even while a manifest is being edited. Only a complete parse
    // can override the directory name or contribute package metadata.
    let name = if let Ok(toml_text) = core::str::from_utf8(snap.cargo_toml) {
        extract_doc_paths_from_text(toml_text, &mut design_docs);
        match blaze_toml::Document::with_parsed(toml_text, blaze_toml::Limits::CARGO, alloc, |doc| {
            let root = doc.root();
            if let Some(dep_tbl) = root.get("dependencies") {
                for child in dep_tbl.children() {
                    let k = child.key();
                    if !k.is_empty() {
                        deps.insert(Text::from_str(k));
                    }
                }
            }
            let pkg = root.get("package")?;
            if let Some(d) = pkg.get("description").and_then(|v| v.as_str()) {
                description = clean_single_line(d, 220);
            }
            let n = pkg.get("name")?.as_str()?;
            Some(Text::from_str(n))
        }) {
            Ok(Some(name)) => name,
            Ok(None) | Err(_) => Text::from_str(fallback_name),
        }
    } else {
        Text::from_str(fallback_name)
    };

    let status = if contains_ascii_ci(description.as_bytes(), b"experimental")
        || contains_ascii_ci(name.as_bytes(), b"hvbox")
    {
        CrateStatus::Experimental
    } else if is_excluded {
        CrateStatus::Parked
    } else {
        CrateStatus::Live
    };

    let entry_file = match snap.entry_path {
        Some(p) => Text::from_str(p),
        None => Text::formatted(format_args!("{}/Cargo.toml", snap.dir)),
    };

    let mut entry_lines = 1u32;
    let mut exports = Scratch::new();
    let mut private_fns = Scratch::new();
    let mut source_terms = Text::new();
    let mut entry_doc_summary = Text::new();

    if let Some(Ok(src)) = snap.entry_bytes.map(core::str::from_utf8) {
        for cleaned in crate::source::inner_docs(src) {
            extract_doc_paths_from_text(cleaned, &mut design_docs);
            if entry_doc_summary.is_empty() && !cleaned.is_empty() && !cleaned.starts_with('#') {
                entry_doc_summary = clean_single_line(cleaned, 220);
            }
        }
        crate::source::index_source(src, &mut exports, &mut private_fns, &mut source_terms, alloc);
        entry_lines = u32::try_from(src.lines().count()).unwrap_or(u32::MAX).max(1);
    }

    let summary = if !description.is_empty() {
        description
    } else if !entry_doc_summary.is_empty() {
        entry_doc_summary
    } else {
        Text::formatted(format_args!("workspace crate {}", name.as_str()))
    };

    let domain = Text::from_str(classify_domain(name.as_str()));
    let id = Text::formatted(format_args!("crate:{}", name.as_str()));

    CrateNode {
        id,
        name,
        path: Text::from_str(snap.dir),
        entry_file,
        entry_lines,
        status,
        domain,
        summary,
        design_docs: drain_sorted_text(&mut design_docs),
        deps: drain_sorted_text(&mut deps),
        exports,
        private_fns,
        source_terms,
        hash,
    }
}

fn parse_doc<'a>(snap: &FileSnapshot<'_>, hash: [u8; 32]) -> DocNode<'a> using alloc: Alloc<'a> {
    let text = core::str::from_utf8(snap.bytes).unwrap_or("");
    let mut lines: Scratch<'a, &str> = Scratch::new();
    for l in text.lines() {
        lines.push(l);
    }
    let line_count = u32::try_from(lines.len().max(1)).unwrap_or(u32::MAX);

    let mut status = DocStatus::Unmarked;
    let mut phase: Option<Text<'a>> = None;
    let mut unbuilt_count = 0u32;
    let mut date: Option<Text<'a>> = None;
    let mut superseded_by: Option<Text<'a>> = None;
    let mut fm_summary = Text::new();

    // 1. Parse YAML front matter if line 0 is `---`.
    let mut body_start = 0usize;
    if lines.first().is_some_and(|l| l.trim() == "---") {
        let mut idx = 1usize;
        while let Some(line) = lines.as_slice().get(idx) {
            let trimmed = line.trim();
            if trimmed == "---" {
                body_start = idx + 1;
                break;
            }
            if let Some((k, v)) = trimmed.split_once(':') {
                let key = k.trim();
                let raw_v = v.trim();
                let val = unquote_yaml(raw_v);
                match key {
                    "status" => {
                        if let Some(st) = DocStatus::from_label(val) {
                            status = st;
                        }
                    }
                    "phase" if !val.is_empty() => {
                        phase = Some(Text::from_str(val));
                    }
                    "unbuilt" => {
                        if raw_v.is_empty() {
                            // Multi-line YAML bullet list under `unbuilt:`.
                            let mut next = idx + 1;
                            while let Some(line) = lines.as_slice().get(next) {
                                let nt = line.trim();
                                if nt == "---" {
                                    break;
                                }
                                if let Some(rest) = nt.strip_prefix('-').filter(|r| r.is_empty() || r.starts_with(' ')) {
                                    if !rest.trim().is_empty() {
                                        unbuilt_count = unbuilt_count.saturating_add(1);
                                    }
                                    next += 1;
                                } else {
                                    break;
                                }
                            }
                            idx = next;
                            continue;
                        }
                        unbuilt_count = count_yaml_unbuilt_inline(raw_v);
                    }
                    "summary" => {
                        fm_summary = clean_single_line(val, 260);
                    }
                    "date" if !val.is_empty() => {
                        date = Some(Text::from_str(val));
                    }
                    "superseded_by" if !val.is_empty() => {
                        superseded_by = Some(Text::from_str(val));
                    }
                    _ => {}
                }
            }
            idx += 1;
        }
    }

    // 2. Walk lines tracking fenced code blocks to extract headings, excerpts, crate mentions, and links.
    let mut in_fence = false;
    let mut fence_char = b'`';
    let mut headings: Scratch<'a, HeadingSlice<'a>> = Scratch::new();
    let mut title = Text::new();
    let mut first_para = Text::new();
    let mut mentioned_crates = LinearGuard::new(BTreeSet::<Text<'a>>::new(), |v| v.drop_with(alloc));
    let mut linked_docs = LinearGuard::new(BTreeSet::<Text<'a>>::new(), |v| v.drop_with(alloc));
    let mut body_terms = Text::new();

    for (idx, &raw_line) in lines.as_slice().iter().enumerate().skip(body_start) {
        let line_no = u32::try_from(idx.saturating_add(1)).unwrap_or(u32::MAX);
        let trimmed = raw_line.trim();

        // Check code fence toggle (``` or ~~~).
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            let ch = if trimmed.starts_with('`') { b'`' } else { b'~' };
            if !in_fence {
                in_fence = true;
                fence_char = ch;
            } else if ch == fence_char {
                in_fence = false;
            }
            continue;
        }
        if in_fence {
            continue;
        }

        extract_crate_mentions(raw_line, &mut mentioned_crates);
        extract_doc_links_from_markdown(snap.path, raw_line, &mut linked_docs);

        if let Some((level, heading_text)) = parse_md_heading(trimmed) {
            if title.is_empty() && level == 1 {
                title = clean_single_line(heading_text, 160);
            }
            headings.push(HeadingSlice {
                level,
                title: clean_single_line(heading_text, 140),
                start_line: line_no,
                end_line: line_count,
                excerpt: Text::new(),
            });
            continue;
        }

        if !trimmed.is_empty() && !trimmed.starts_with('|') && !trimmed.starts_with("<!--") {
            if first_para.is_empty() && !trimmed.starts_with('>') {
                first_para = clean_single_line(trimmed, 240);
            }
            if let Some(last_h) = headings.last_mut().filter(|h| h.excerpt.len() < MAX_HEADING_EXCERPT_BYTES) {
                append_cleaned_fragment(&mut last_h.excerpt, trimmed, MAX_HEADING_EXCERPT_BYTES);
            }
            if body_terms.len() < MAX_DOC_BODY_BYTES {
                append_cleaned_fragment(&mut body_terms, trimmed, MAX_DOC_BODY_BYTES);
            }
        }
    }

    // 3. Compute exact end_line for every heading (up to the line before the next heading of <= level).
    // A heading closes sections at its own level and deeper. The parser accepts levels 1..=6.
    let mut end_by_level = [line_count; 6];
    for heading in headings.as_mut_slice().iter_mut().rev() {
        let level = usize::from(heading.level.saturating_sub(1));
        let mut affected = end_by_level.iter_mut().skip(level);
        if let Some(end) = affected.next() {
            heading.end_line = (*end).max(heading.start_line);
            *end = heading.start_line.saturating_sub(1);
            for deeper in affected {
                *deeper = *end;
            }
        }
    }

    if title.is_empty() {
        let stem = snap.path.rsplit('/').next().unwrap_or(snap.path);
        title = Text::from_str(stem.strip_suffix(".md").unwrap_or(stem));
    }

    let summary = if !fm_summary.is_empty() {
        fm_summary
    } else if !first_para.is_empty() {
        first_para
    } else {
        Text::from_str(title.as_str())
    };

    // Infer domain from path, then title, then first mentioned crate.
    let mut dom = classify_domain(snap.path);
    if dom == "other" {
        dom = classify_domain(title.as_str());
    }
    if dom == "other" {
        if let Some(first_c) = mentioned_crates.iter().next() {
            dom = classify_domain(first_c.as_str());
        }
    }

    let mut linked_vec = Scratch::with_capacity(linked_docs.len().min(MAX_CACHE_RESERVE));
    while let Some(l) = linked_docs.pop_first() {
        if l.as_str() != snap.path {
            linked_vec.push(l);
        }
    }

    DocNode {
        id: Text::formatted(format_args!("doc:{}", snap.path)),
        path: Text::from_str(snap.path),
        status,
        phase,
        unbuilt_count,
        date,
        superseded_by,
        domain: Text::from_str(dom),
        title,
        summary,
        line_count,
        headings,
        mentioned_crates: drain_sorted_text(&mut mentioned_crates),
        linked_docs: linked_vec,
        body_terms,
        hash,
    }
}

/// Counts items in an inline YAML `unbuilt:` value (`[a, b]`, `a (x, y), b`, `[]`, `none`, `0`).
fn count_yaml_unbuilt_inline(raw: &str) -> u32 {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed == "[]"
        || trimmed == "0"
        || trimmed.eq_ignore_ascii_case("none")
        || trimmed.eq_ignore_ascii_case("null")
    {
        return 0;
    }
    let inner = trimmed
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .unwrap_or(trimmed)
        .trim();
    if inner.is_empty() {
        return 0;
    }
    // Split on top-level commas (ignoring commas inside parentheses or quotes).
    let mut count = 0u32;
    let mut paren_depth = 0u32;
    let mut quote: Option<u8> = None;
    let mut has_non_ws = false;
    for &b in inner.as_bytes() {
        if let Some(q) = quote {
            if b == q {
                quote = None;
            }
            has_non_ws = true;
            continue;
        }
        match b {
            b'"' | b'\'' => {
                quote = Some(b);
                has_non_ws = true;
            }
            b'(' => {
                paren_depth = paren_depth.saturating_add(1);
                has_non_ws = true;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                has_non_ws = true;
            }
            b',' if paren_depth == 0 => {
                if has_non_ws {
                    count = count.saturating_add(1);
                    has_non_ws = false;
                }
            }
            _ => {
                if !b.is_ascii_whitespace() {
                    has_non_ws = true;
                }
            }
        }
    }
    if has_non_ws {
        count = count.saturating_add(1);
    }
    count
}

fn parse_md_heading(trimmed: &str) -> Option<(u8, &str)> {
    let bytes = trimmed.as_bytes();
    let mut level = 0u8;
    while level < 6 && bytes.get(usize::from(level)) == Some(&b'#') {
        level += 1;
    }
    let hashes = usize::from(level);
    if level == 0 || bytes.get(hashes) != Some(&b' ') {
        return None;
    }
    let text = trimmed.get(hashes..)?.trim().trim_end_matches('#').trim();
    if text.is_empty() {
        return None;
    }
    Some((level, text))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum KbSource {
    Facts,
    DeadEnds,
    Baselines,
}

/// Computes a deterministic BLAKE3 digest covering a KB JSONL file and, for anchor-verified files
/// (`facts.jsonl`, `dead_ends.jsonl`), every `(path, sha256)` anchor digest (Rule 21).
fn hash_kb_snapshot(
    snap: &FileSnapshot<'_>,
    source: KbSource,
    anchors: &BTreeMap<&str, [u8; 32]>,
) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    // The source selects the note kind, freshness rules, and searchable fields.
    hasher.update(&[match source {
        KbSource::Facts => 0,
        KbSource::DeadEnds => 1,
        KbSource::Baselines => 2,
    }]);
    hasher.update(snap.path.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(snap.bytes);
    if matches!(source, KbSource::Facts | KbSource::DeadEnds) {
        hasher.update(&[0u8]);
        for (path, digest) in anchors.iter() {
            hasher.update(path.as_bytes());
            hasher.update(&[0u8]);
            hasher.update(digest);
        }
    }
    hasher.finalize()
}

/// Scans one or more KB JSONL byte slices (`facts.jsonl`, `dead_ends.jsonl`) and returns the
/// sorted, deduplicated set of portable repo-relative paths referenced by `"path_hashes"`.
/// Invalid anchors stay unresolved, so the corresponding notes cannot be marked fresh.
pub fn collect_kb_anchor_paths<'a>(jsonl_files: &[&[u8]], alloc: Alloc<'a>) -> Scratch<'a, Text<'a>> {
    with alloc = alloc {
        let mut unique = LinearGuard::new(BTreeSet::<Text<'a>>::new(), |v| v.drop_with(alloc));
        for &bytes in jsonl_files {
            let Ok(text) = core::str::from_utf8(bytes) else {
                continue;
            };
            for raw_line in text.lines() {
                let trimmed = raw_line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let parsed = blaze_json::read_in(trimmed.as_bytes(), blaze_json::Limits::SHIPPED, alloc);
                if let Ok(Value::Map(ref map)) = parsed {
                    if let Some(Value::Map(ph)) = map.get("path_hashes") {
                        for (path, _) in ph.iter() {
                            if let Ok(rel) = bstd::safety::SafeRelPath::parse(path) {
                                unique.insert(Text::from_str(rel.as_str()));
                            }
                        }
                    }
                }
            }
        }
        drain_sorted_text(&mut unique)
    }
}

/// Parses a KB JSONL file (`facts.jsonl`, `dead_ends.jsonl`, or `baselines.jsonl`) into
/// [`AgentNoteNode`]s with Level-2 line pointers (`agents/kb/<file>.jsonl#L<line>-L<line>`) and
/// SHA-256 anchor freshness verification.
fn parse_kb_jsonl<'a>(
    snap: &FileSnapshot<'_>,
    source: KbSource,
    anchors: &BTreeMap<&str, [u8; 32]>,
    file_hash: [u8; 32],
) -> Scratch<'a, AgentNoteNode<'a>> using alloc: Alloc<'a> {
    let mut out = Scratch::new();
    let Ok(text) = core::str::from_utf8(snap.bytes) else {
        return out;
    };

    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx.saturating_add(1);
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parsed = blaze_json::read_in(trimmed.as_bytes(), blaze_json::Limits::SHIPPED, alloc);
        let Ok(Value::Map(ref map)) = parsed else {
            continue;
        };

        let kind = match source {
            KbSource::Facts => json_str(map, "kind")
                .and_then(NoteKind::from_label)
                .unwrap_or(NoteKind::Invariant),
            KbSource::DeadEnds => NoteKind::DeadEnd,
            KbSource::Baselines => NoteKind::Baseline,
        };

        let note_id = match json_str(map, "id") {
            Some(id) => Text::from_str(id),
            None => Text::formatted(format_args!("{}-L{line_no}", kind.as_str())),
        };

        let date = json_str(map, "verified_date")
            .or_else(|| json_str(map, "date"))
            .map(|s| Text::from_str(s));

        // Freshness check against `anchor_sha256`.
        let fresh = match source {
            KbSource::Facts | KbSource::DeadEnds => match map.get("path_hashes") {
                Some(Value::Map(ph)) if !ph.is_empty() => path_hashes_all_match(ph, anchors),
                Some(Value::Map(_)) | None => {
                    matches!(source, KbSource::DeadEnds) || json_str(map, "scope") == Some("host")
                }
                Some(Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                    | Value::Text(_) | Value::Bytes(_) | Value::List(_)) => false,
            },
            KbSource::Baselines => true,
        };

        let state = Some(Text::from_str(if fresh { "fresh" } else { "stale" }));

        // Crates -> tags, symbols, paths (+ path_hashes keys).
        let mut tags_set = LinearGuard::new(BTreeSet::<Text<'a>>::new(), |v| v.drop_with(alloc));
        let mut area = Text::new();
        if let Some(Value::List(crates_list)) = map.get("crates") {
            for item in crates_list.as_slice() {
                if let Some(s) = item.as_str().filter(|s| !s.is_empty()) {
                    tags_set.insert(Text::from_str(s));
                    let sep = if area.is_empty() { "" } else { ", " };
                    if area.len() + sep.len() + s.len() <= 160 {
                        area.push_str(sep);
                        area.push_str(s);
                    }
                }
            }
        }

        let mut paths_set = LinearGuard::new(BTreeSet::<Text<'a>>::new(), |v| v.drop_with(alloc));
        if let Some(Value::List(plist)) = map.get("paths") {
            for item in plist.as_slice() {
                if let Some(s) = item.as_str().filter(|s| !s.is_empty()) {
                    paths_set.insert(Text::from_str(s));
                }
            }
        }
        if let Some(Value::Map(ph)) = map.get("path_hashes") {
            for (path, _) in ph.iter() {
                if !path.is_empty() {
                    paths_set.insert(Text::from_str(path));
                }
            }
        }

        let mut symbols_set = LinearGuard::new(BTreeSet::<Text<'a>>::new(), |v| v.drop_with(alloc));
        if let Some(Value::List(slist)) = map.get("symbols") {
            for item in slist.as_slice() {
                if let Some(s) = item.as_str().filter(|s| !s.is_empty()) {
                    symbols_set.insert(Text::from_str(s));
                }
            }
        }

        // Summary and detail extraction per KB file shape.
        let mut summary = Text::new();
        let mut detail = Text::new();
        match source {
            KbSource::Facts => {
                if let Some(s) = json_str(map, "summary") {
                    summary = clean_single_line(s, 220);
                }
                for field in ["detail", "summary"] {
                    if let Some(val) = json_str(map, field).filter(|_| detail.len() < MAX_NOTE_DETAIL_BYTES) {
                        append_cleaned_fragment(&mut detail, val, MAX_NOTE_DETAIL_BYTES);
                    }
                }
            }
            KbSource::DeadEnds => {
                let primary = json_str(map, "summary")
                    .or_else(|| json_str(map, "what"))
                    .or_else(|| json_str(map, "tried"));
                if let Some(s) = primary {
                    summary = clean_single_line(s, 220);
                }
                for field in ["why", "root_cause", "measured_effect", "tried", "class", "detail"] {
                    if let Some(val) = json_str(map, field).filter(|_| detail.len() < MAX_NOTE_DETAIL_BYTES) {
                        append_cleaned_fragment(&mut detail, val, MAX_NOTE_DETAIL_BYTES);
                    }
                }
            }
            KbSource::Baselines => {
                if let Some(s) = json_str(map, "summary") {
                    summary = clean_single_line(s, 220);
                } else {
                    let workload = json_str(map, "workload").unwrap_or(note_id.as_str());
                    let wall = json_num_string(map, "wall_ms");
                    let rss = json_num_string(map, "rss_mb");
                    let note = json_str(map, "floor_note");
                    let raw_sum = match (wall.as_ref(), rss.as_ref(), note) {
                        (Some(w), Some(r), Some(n)) => Text::formatted(format_args!("{workload}: {w} ms, {r} MB — {n}")),
                        (Some(w), Some(r), None) => Text::formatted(format_args!("{workload}: {w} ms, {r} MB")),
                        (Some(w), None, Some(n)) => Text::formatted(format_args!("{workload}: {w} ms — {n}")),
                        (None, Some(_) | None, Some(n)) => Text::formatted(format_args!("{workload}: {n}")),
                        (None, Some(_) | None, None) | (Some(_), None, None) => Text::from_str(workload),
                    };
                    summary = clean_single_line(raw_sum.as_str(), 220);
                }
                for field in ["detail", "floor_note", "workload", "machine", "commit"] {
                    if let Some(val) = json_str(map, field).filter(|_| detail.len() < MAX_NOTE_DETAIL_BYTES) {
                        append_cleaned_fragment(&mut detail, val, MAX_NOTE_DETAIL_BYTES);
                    }
                }
            }
        }

        if summary.is_empty() {
            summary = Text::from_str(note_id.as_str());
        }
        if area.is_empty() {
            if let Some(first_path) = paths_set.iter().next() {
                area = clean_single_line(first_path.as_str(), 160);
            } else if let Some(hint) = json_str(map, "class").or_else(|| json_str(map, "workload")) {
                area = clean_single_line(hint, 160);
            }
        }

        // Infer architectural domain from crates, paths, area, then summary.
        let mut dom = "other";
        for t in tags_set.iter() {
            let d = classify_domain(t.as_str());
            if d != "other" {
                dom = d;
                break;
            }
        }
        if dom == "other" {
            for p in paths_set.iter() {
                let ps = p.as_str();
                let hint = ps
                    .strip_prefix("crates/")
                    .map(|r| r.split('/').next().unwrap_or(r))
                    .unwrap_or(ps);
                let d = classify_domain(hint);
                if d != "other" {
                    dom = d;
                    break;
                }
            }
        }
        if dom == "other" {
            dom = classify_domain(area.as_str());
        }
        if dom == "other" {
            dom = classify_domain(summary.as_str());
        }

        out.push(AgentNoteNode {
            id: Text::formatted(format_args!("note:{}:{}", kind.as_str(), note_id.as_str())),
            path: Text::from_str(snap.path),
            kind,
            note_id,
            date,
            state,
            area,
            domain: Text::from_str(dom),
            summary,
            detail,
            tags: drain_sorted_text(&mut tags_set),
            fresh,
            paths: drain_sorted_text(&mut paths_set),
            symbols: drain_sorted_text(&mut symbols_set),
            line: u32::try_from(line_no).unwrap_or(u32::MAX),
            hash: file_hash,
        });
    }

    out
}

fn path_hashes_all_match<A: core::alloc::Allocator>(
    ph: &Map<A>,
    anchors: &BTreeMap<&str, [u8; 32]>,
) -> bool {
    for (path, val) in ph.iter() {
        let Value::Text(hex) = val else {
            return false;
        };
        let Some(expected) = parse_sha256_hex(hex.as_str()) else {
            return false;
        };
        let Some(actual) = anchors.get(path) else {
            return false;
        };
        if *actual != expected {
            return false;
        }
    }
    true
}

fn parse_sha256_hex(hex: &str) -> Option<[u8; 32]> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    let mut digits = bytes.iter();
    for byte in &mut out {
        let hi = hex_nibble(*digits.next()?)?;
        let lo = hex_nibble(*digits.next()?)?;
        *byte = (hi << 4) | lo;
    }
    Some(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn json_str<'m, A: core::alloc::Allocator>(map: &'m Map<A>, key: &str) -> Option<&'m str> {
    map.get(key)?.as_str().filter(|s| !s.is_empty())
}

fn json_num_string<'a, A: core::alloc::Allocator>(
    map: &Map<A>,
    key: &str,
) -> Option<Text<'a>> using alloc: Alloc<'a> {
    match map.get(key)? {
        Value::Float(f) => Some(Text::formatted(format_args!("{f}"))),
        Value::Int(n) => n.as_u64().map(|u| Text::formatted(format_args!("{u}"))),
        Value::Null | Value::Bool(_) | Value::Text(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_) => None,
    }
}

// ---------------------------------------------------------------------------
// Domain Roll-up Builder (Level 0)
// ---------------------------------------------------------------------------

fn build_domains<'a>(
    crates: &[CrateNode<'_>],
    docs: &[DocNode<'_>],
    notes: &[AgentNoteNode<'_>],
    edges: &[GraphEdge<'_>],
) -> Scratch<'a, DomainSummary<'a>> using alloc: Alloc<'a> {
    // Compute in-degree for crate centrality ranking within each domain.
    let mut in_degree = LinearGuard::new(BTreeMap::<&str, u32>::new(), |v| v.drop_with(alloc));
    for e in edges {
        if e.kind == EdgeKind::DependsOn {
            if let Some(cnt) = in_degree.get_mut(e.to.as_str()) {
                *cnt = cnt.saturating_add(1);
            } else {
                in_degree.insert(e.to.as_str(), 1);
            }
        }
    }

    struct Acc<'b> {
        crates: Scratch<'b, (u32, Text<'b>)>,
        live: u32,
        parked: u32,
        experimental: u32,
        docs: Scratch<'b, (u8, Text<'b>)>,
        note_count: u32,
        kb_fresh: u32,
    }

    let mut by_domain = LinearGuard::new(BTreeMap::<Text<'a>, Acc<'a>>::new(), |v| v.drop_with(alloc));
    let ensure = |map: &mut BTreeMap<Text<'a>, Acc<'a>>, dom: &str| {
        if !map.contains_key(dom) {
            map.insert(
                Text::from_str(dom),
                Acc {
                    crates: Scratch::new(),
                    live: 0,
                    parked: 0,
                    experimental: 0,
                    docs: Scratch::new(),
                    note_count: 0,
                    kb_fresh: 0,
                },
            );
        }
    };

    for c in crates {
        ensure(&mut by_domain, c.domain.as_str());
        if let Some(acc) = by_domain.get_mut(c.domain.as_str()) {
            match c.status {
                CrateStatus::Live => acc.live = acc.live.saturating_add(1),
                CrateStatus::Parked => acc.parked = acc.parked.saturating_add(1),
                CrateStatus::Experimental => acc.experimental = acc.experimental.saturating_add(1),
            }
            let deg = in_degree.get(c.id.as_str()).copied().unwrap_or(0);
            acc.crates.push((deg, Text::from_str(c.name.as_str())));
        }
    }
    for d in docs {
        ensure(&mut by_domain, d.domain.as_str());
        if let Some(acc) = by_domain.get_mut(d.domain.as_str()) {
            let prio = match d.status {
                DocStatus::Current => 0,
                DocStatus::Plan => 1,
                DocStatus::Unmarked => 2,
                DocStatus::Record => 3,
                DocStatus::Superseded => 4,
            };
            acc.docs.push((prio, Text::from_str(d.path.as_str())));
        }
    }
    for n in notes {
        ensure(&mut by_domain, n.domain.as_str());
        if let Some(acc) = by_domain.get_mut(n.domain.as_str()) {
            acc.note_count = acc.note_count.saturating_add(1);
            if n.fresh {
                acc.kb_fresh = acc.kb_fresh.saturating_add(1);
            }
        }
    }

    let mut out = Scratch::with_capacity(by_domain.len().min(MAX_CACHE_RESERVE));
    while let Some((domain, mut acc)) = by_domain.pop_first() {
        acc.crates
            .sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.as_str().cmp(b.1.as_str())));
        let mut key_crates = Scratch::new();
        for (_, name) in acc.crates.as_slice().iter().take(6) {
            key_crates.push(Text::from_str(name.as_str()));
        }

        acc.docs
            .sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.as_str().cmp(b.1.as_str())));
        let mut key_docs = Scratch::new();
        for (_, path) in acc.docs.as_slice().iter().take(4) {
            key_docs.push(Text::from_str(path.as_str()));
        }

        out.push(DomainSummary {
            domain,
            crate_count: u32::try_from(acc.crates.len()).unwrap_or(u32::MAX),
            live_crates: acc.live,
            parked_crates: acc.parked,
            experimental_crates: acc.experimental,
            doc_count: u32::try_from(acc.docs.len()).unwrap_or(u32::MAX),
            note_count: acc.note_count,
            kb_fresh: acc.kb_fresh,
            key_crates,
            key_docs,
        });
    }

    out.sort_unstable_by(|a, b| {
        b.crate_count
            .cmp(&a.crate_count)
            .then_with(|| b.doc_count.cmp(&a.doc_count))
            .then_with(|| a.domain.as_str().cmp(b.domain.as_str()))
    });
    out
}

// ---------------------------------------------------------------------------
// Text / Link Extraction Helpers
// ---------------------------------------------------------------------------

fn unquote_yaml(s: &str) -> &str {
    s.strip_prefix('"').and_then(|rest| rest.strip_suffix('"'))
        .or_else(|| s.strip_prefix('\'').and_then(|rest| rest.strip_suffix('\'')))
        .unwrap_or(s)
}

fn clean_single_line<'a>(s: &str, max_bytes: usize) -> Text<'a> using alloc: Alloc<'a> {
    let mut out = Text::new();
    let mut prev_space = true;
    let mut truncated = false;
    for ch in s.chars() {
        let normalized = if ch.is_whitespace() { ' ' } else { ch };
        if normalized == ' ' {
            if prev_space {
                continue;
            }
            prev_space = true;
        } else {
            prev_space = false;
        }
        if out.len() + normalized.len_utf8() > max_bytes {
            truncated = true;
            break;
        }
        out.push(normalized);
    }
    if truncated && max_bytes >= 12 {
        // Back up to last word boundary to avoid clipped half-words, then add "...".
        let target_len = max_bytes.saturating_sub(3);
        let cut = bstd::safety::truncate_utf8(out.as_str(), target_len).len();
        out.truncate(cut);
        if let Some(last_sp) = out.as_str().rfind(' ').filter(|&pos| pos >= target_len / 2) {
            out.truncate(last_sp);
        }
        let end = out.as_str().trim_end_matches(|c: char| c.is_whitespace() || matches!(c, ',' | ';' | ':')).len();
        out.truncate(end);
        out.push_str("...");
    } else {
        let end = out.as_str().trim_end_matches(' ').len();
        out.truncate(end);
    }
    out
}

fn append_cleaned_fragment(dst: &mut Text<'_>, src: &str, max_bytes: usize) {
    if !dst.is_empty() && dst.len() + 1 < max_bytes {
        dst.push(' ');
    }
    let mut prev_space = true;
    for ch in src.chars() {
        let c = if ch.is_whitespace() { ' ' } else { ch };
        if c == ' ' {
            if prev_space {
                continue;
            }
            prev_space = true;
        } else {
            prev_space = false;
        }
        if dst.len() + c.len_utf8() > max_bytes {
            break;
        }
        dst.push(c);
    }
}

fn contains_ascii_ci(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if needle.len() > haystack.len() {
        return false;
    }
    for win in haystack.windows(needle.len()) {
        if win
            .iter()
            .zip(needle.iter())
            .all(|(a, b)| a.to_ascii_lowercase() == b.to_ascii_lowercase())
        {
            return true;
        }
    }
    false
}

/// Scans arbitrary text for `docs/.../*.md` repo-relative paths.
fn extract_doc_paths_from_text<'a>(text: &str, out: &mut BTreeSet<Text<'a>>) using alloc: Alloc<'a> {
    let mut rest = text;
    while let Some(candidate) = rest.find("docs/").and_then(|pos| rest.get(pos..)) {
        let mut parts = candidate.splitn(2, |ch: char| {
            !(ch.is_ascii_alphanumeric() || matches!(ch, '/' | '-' | '_' | '.'))
        });
        let slice = parts.next().unwrap_or_default().trim_end_matches('.');
        if slice.ends_with(".md") {
            out.insert(Text::from_str(slice));
        }
        rest = parts.next().unwrap_or_default();
    }
}

/// Scans markdown text for both inline `[label](target.md#anchor)` links and bare `docs/.../*.md` paths.
fn extract_doc_links_from_markdown<'a>(
    doc_path: &str,
    line: &str,
    out: &mut BTreeSet<Text<'a>>,
) using alloc: Alloc<'a> {
    extract_doc_paths_from_text(line, out);

    let mut rest = line;
    while let Some((_, after)) = rest.split_once("](") {
        if let Some((raw_target, tail)) = after.split_once(')') {
            let raw_target = raw_target.trim();
            let target = raw_target.split('#').next().unwrap_or(raw_target).trim();
            if target.ends_with(".md") && !target.starts_with("http://") && !target.starts_with("https://") {
                let resolved = resolve_relative_path(doc_path, target);
                if resolved.as_str().starts_with("docs/") {
                    out.insert(resolved);
                }
            }
            rest = tail;
        } else {
            break;
        }
    }
}

/// Resolves a relative markdown link against `base_file`'s parent directory.
fn resolve_relative_path<'a>(base_file: &str, rel: &str) -> Text<'a> using alloc: Alloc<'a> {
    if rel.starts_with("docs/") {
        return Text::from_str(rel);
    }
    let mut parts: Scratch<'a, &str> = Scratch::new();
    if let Some((dir, _)) = base_file.rsplit_once('/') {
        for seg in dir.split('/') {
            if !seg.is_empty() && seg != "." {
                parts.push(seg);
            }
        }
    }
    for seg in rel.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            parts.pop();
        } else {
            parts.push(seg);
        }
    }
    let mut out = Text::new();
    for (i, seg) in parts.as_slice().iter().enumerate() {
        if i > 0 {
            out.push('/');
        }
        out.push_str(seg);
    }
    out
}

/// Scans text for `crates/<name>` and `blaze-<name>` crate mentions.
fn extract_crate_mentions<'a>(text: &str, out: &mut BTreeSet<Text<'a>>) using alloc: Alloc<'a> {
    // 1. Explicit `crates/<dir>` references.
    let mut rest = text;
    while let Some((_, after)) = rest.split_once("crates/") {
        let end = after
            .bytes()
            .take_while(|&b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
            .count();
        let Some(name) = after.get(..end) else { break };
        if name.len() >= 2 {
            out.insert(Text::from_str(name));
        }
        // The prefix already advanced the cursor, even for an empty or non-ASCII suffix.
        let Some(tail) = after.get(end..) else { break };
        rest = tail;
    }

    // 2. Explicit `blaze-<name>` tokens (hyphenated crate names).
    for (pos, _) in text.match_indices("blaze-") {
        let prev = pos.checked_sub(1).and_then(|i| text.as_bytes().get(i));
        if prev.is_some_and(|&b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_') {
            continue;
        }
        let Some(token) = text.get(pos..) else { break };
        let end = token.bytes().take_while(|&b| b.is_ascii_alphanumeric() || b == b'-').count();
        if let Some(name) = token.get(..end) {
            let cand = name.trim_end_matches('-');
            if cand.len() > 6 {
                out.insert(Text::from_str(cand));
            }
        }
    }
}

fn clone_str_vec<'a>(src: &[Text<'_>]) -> Scratch<'a, Text<'a>> using alloc: Alloc<'a> {
    let mut out = Scratch::with_capacity(src.len().min(MAX_CACHE_RESERVE));
    for s in src {
        out.push(Text::from_str(s.as_str()));
    }
    out
}

// ---------------------------------------------------------------------------
// Value <-> Node Serialization (CBOR cache)
// ---------------------------------------------------------------------------

fn hash_to_value<'a>(hash: &[u8; 32], alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    // The CBOR schema requires a byte string, not an array of integer values.
    Value::Bytes(DataVec::from_slice_in(hash, alloc))
}

impl<'a> ToValue<Alloc<'a>> for GraphEdge<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        RecordBuilder::with_capacity(3, alloc)
            .field("from", self.from.as_str())
            .field("to", self.to.as_str())
            .field("kind", self.kind.as_str())
            .build()
    }
}

impl<'a> ToValue<Alloc<'a>> for ExportItem<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        RecordBuilder::with_capacity(5, alloc)
            .field("kind", self.kind.as_str())
            .field("name", self.name.as_str())
            .field("line", &self.line)
            .field("end_line", &self.end_line)
            .field("signature", self.signature.as_str())
            .build()
    }
}

impl<'a> ToValue<Alloc<'a>> for HeadingSlice<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        RecordBuilder::with_capacity(5, alloc)
            .field("level", &self.level)
            .field("title", self.title.as_str())
            .field("start_line", &self.start_line)
            .field("end_line", &self.end_line)
            .field("excerpt", self.excerpt.as_str())
            .build()
    }
}

impl<'a> ToValue<Alloc<'a>> for CrateNode<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut m = Map::with_capacity_in(14, alloc);
        m.field("id", self.id.as_str().to_value(alloc), alloc);
        m.field("name", self.name.as_str().to_value(alloc), alloc);
        m.field("path", self.path.as_str().to_value(alloc), alloc);
        m.field("entry_file", self.entry_file.as_str().to_value(alloc), alloc);
        m.field("entry_lines", self.entry_lines.to_value(alloc), alloc);
        m.field("status", self.status.as_str().to_value(alloc), alloc);
        m.field("domain", self.domain.as_str().to_value(alloc), alloc);
        m.field("summary", self.summary.as_str().to_value(alloc), alloc);
        m.field("design_docs", self.design_docs.as_slice().to_value(alloc), alloc);
        m.field("deps", self.deps.as_slice().to_value(alloc), alloc);
        m.field("exports", self.exports.as_slice().to_value(alloc), alloc);
        m.field("private_fns", self.private_fns.as_slice().to_value(alloc), alloc);
        m.field("source_terms", self.source_terms.as_str().to_value(alloc), alloc);
        m.field("hash", hash_to_value(&self.hash, alloc), alloc);
        Value::Map(m)
    }
}

impl<'a> ToValue<Alloc<'a>> for DocNode<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut m = Map::with_capacity_in(16, alloc);
        m.field("id", self.id.as_str().to_value(alloc), alloc);
        m.field("path", self.path.as_str().to_value(alloc), alloc);
        m.field("status", self.status.as_str().to_value(alloc), alloc);
        if let Some(phase) = &self.phase {
            m.field("phase", phase.as_str().to_value(alloc), alloc);
        }
        m.field("unbuilt_count", self.unbuilt_count.to_value(alloc), alloc);
        if let Some(date) = &self.date {
            m.field("date", date.as_str().to_value(alloc), alloc);
        }
        if let Some(sup) = &self.superseded_by {
            m.field("superseded_by", sup.as_str().to_value(alloc), alloc);
        }
        m.field("domain", self.domain.as_str().to_value(alloc), alloc);
        m.field("title", self.title.as_str().to_value(alloc), alloc);
        m.field("summary", self.summary.as_str().to_value(alloc), alloc);
        m.field("line_count", self.line_count.to_value(alloc), alloc);
        m.field("headings", self.headings.as_slice().to_value(alloc), alloc);
        m.field("mentioned_crates", self.mentioned_crates.as_slice().to_value(alloc), alloc);
        m.field("linked_docs", self.linked_docs.as_slice().to_value(alloc), alloc);
        m.field("body_terms", self.body_terms.as_str().to_value(alloc), alloc);
        m.field("hash", hash_to_value(&self.hash, alloc), alloc);
        Value::Map(m)
    }
}

impl<'a> ToValue<Alloc<'a>> for AgentNoteNode<'_> {
    fn to_value(&self, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
        let mut m = Map::with_capacity_in(16, alloc);
        m.field("id", self.id.as_str().to_value(alloc), alloc);
        m.field("path", self.path.as_str().to_value(alloc), alloc);
        m.field("kind", self.kind.as_str().to_value(alloc), alloc);
        m.field("note_id", self.note_id.as_str().to_value(alloc), alloc);
        if let Some(date) = &self.date {
            m.field("date", date.as_str().to_value(alloc), alloc);
        }
        if let Some(st) = &self.state {
            m.field("state", st.as_str().to_value(alloc), alloc);
        }
        m.field("area", self.area.as_str().to_value(alloc), alloc);
        m.field("domain", self.domain.as_str().to_value(alloc), alloc);
        m.field("summary", self.summary.as_str().to_value(alloc), alloc);
        m.field("detail", self.detail.as_str().to_value(alloc), alloc);
        m.field("tags", self.tags.as_slice().to_value(alloc), alloc);
        m.field("fresh", Value::Bool(self.fresh), alloc);
        m.field("paths", self.paths.as_slice().to_value(alloc), alloc);
        m.field("symbols", self.symbols.as_slice().to_value(alloc), alloc);
        m.field("line", self.line.to_value(alloc), alloc);
        m.field("hash", hash_to_value(&self.hash, alloc), alloc);
        Value::Map(m)
    }
}

fn req_bool<'a>(map: &Map<Alloc<'a>>, key: &str) -> Result<bool, CacheError<'a>> using alloc: Alloc<'a> {
    map.get(key).and_then(Value::as_bool)
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("missing bool field '{key}'"))))
}

fn req_text<'a>(map: &Map<Alloc<'a>>, key: &str) -> Result<Text<'a>, CacheError<'a>> using alloc: Alloc<'a> {
    opt_text(map, key)?
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("missing text field '{key}'"))))
}

fn opt_text<'a>(map: &Map<Alloc<'a>>, key: &str) -> Result<Option<Text<'a>>, CacheError<'a>> using alloc: Alloc<'a> {
    let Some(value) = map.get(key) else { return Ok(None) };
    let text = value.as_str()
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("invalid text field '{key}'"))))?;
    Ok(Some(Text::from_str(text)))
}

fn req_u64<'a>(map: &Map<Alloc<'a>>, key: &str) -> Result<u64, CacheError<'a>> using alloc: Alloc<'a> {
    let n = map.get(key).and_then(Value::as_int)
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("missing u64 field '{key}'"))))?;
    n.as_u64()
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("negative integer in '{key}'"))))
}

fn req_u32<'a>(map: &Map<Alloc<'a>>, key: &str) -> Result<u32, CacheError<'a>> using alloc: Alloc<'a> {
    let n = req_u64(map, key)?;
    u32::try_from(n).map_err(|err| {
        CacheError::Malformed(Text::formatted(format_args!("u32 overflow in '{key}' ({n}): {err}")))
    })
}

fn req_list<'m, 'a>(map: &'m Map<Alloc<'a>>, key: &str) -> Result<&'m [Value<Alloc<'a>>], CacheError<'a>> using alloc: Alloc<'a> {
    map.get(key).and_then(Value::as_list)
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("missing list field '{key}'"))))
}

fn req_str_list<'a>(map: &Map<Alloc<'a>>, key: &str) -> Result<Scratch<'a, Text<'a>>, CacheError<'a>> using alloc: Alloc<'a> {
    let slice = req_list(map, key)?;
    let mut out = Scratch::with_capacity(slice.len().min(MAX_CACHE_RESERVE));
    for v in slice {
        let Value::Text(s) = v else {
            return Err(CacheError::Malformed(Text::formatted(format_args!("non-text entry in '{key}'"))));
        };
        out.push(Text::from_str(s.as_str()));
    }
    Ok(out)
}

fn req_hash<'a>(map: &Map<Alloc<'a>>, key: &str) -> Result<[u8; 32], CacheError<'a>> using alloc: Alloc<'a> {
    let malformed = || CacheError::Malformed(Text::formatted(format_args!("missing 32-byte hash '{key}'")));
    let bytes = map.get(key).and_then(Value::as_bytes).ok_or_else(malformed)?;
    <[u8; 32]>::try_from(bytes).map_err(|err| {
        CacheError::Malformed(Text::formatted(format_args!("hash '{key}' has {} bytes, expected 32: {err}", bytes.len())))
    })
}

fn read_items<'a>(
    rows: &[Value<Alloc<'a>>],
    entry_lines: u32,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, ExportItem<'a>>, CacheError<'a>> {
    with alloc = alloc {
        let mut items = Scratch::with_capacity(rows.len().min(MAX_CACHE_RESERVE));
        for row in rows {
            let Value::Map(m) = row else {
                return Err(CacheError::Malformed(Text::from_str("source item is not a map")));
            };
            let line = req_u32(m, "line")?;
            let end_line = req_u32(m, "end_line")?;
            let signature = req_text(m, "signature")?;
            if line == 0 || end_line < line || end_line > entry_lines
                || u32::try_from(signature.as_str().lines().count()) != Ok(end_line - line + 1)
            {
                return Err(CacheError::Malformed(Text::from_str("invalid source item line span")));
            }
            items.push(ExportItem {
                kind: req_text(m, "kind")?,
                name: req_text(m, "name")?,
                line,
                end_line,
                signature,
            });
        }
        Ok(items)
    }
}

fn crate_from_value<'a>(v: &Value<Alloc<'a>>) -> Result<CrateNode<'a>, CacheError<'a>> using alloc: Alloc<'a> {
    let Value::Map(m) = v else {
        return Err(CacheError::Malformed(Text::from_str("crate entry is not a map")));
    };
    let status_s = req_text(m, "status")?;
    let status = CrateStatus::from_label(status_s.as_str())
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("bad crate status '{}'", status_s.as_str()))))?;
    let entry_lines = req_u32(m, "entry_lines")?;
    let id = req_text(m, "id")?;
    let name = req_text(m, "name")?;
    Ok(CrateNode {
        id,
        name,
        path: req_text(m, "path")?,
        entry_file: req_text(m, "entry_file")?,
        entry_lines,
        status,
        domain: req_text(m, "domain")?,
        summary: req_text(m, "summary")?,
        design_docs: req_str_list(m, "design_docs")?,
        deps: req_str_list(m, "deps")?,
        exports: read_items(req_list(m, "exports")?, entry_lines, alloc)?,
        private_fns: read_items(req_list(m, "private_fns")?, entry_lines, alloc)?,
        source_terms: req_text(m, "source_terms")?,
        hash: req_hash(m, "hash")?,
    })
}

fn doc_from_value<'a>(v: &Value<Alloc<'a>>) -> Result<DocNode<'a>, CacheError<'a>> using alloc: Alloc<'a> {
    let Value::Map(m) = v else {
        return Err(CacheError::Malformed(Text::from_str("doc entry is not a map")));
    };
    let status_s = req_text(m, "status")?;
    let status = DocStatus::from_label(status_s.as_str())
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("bad doc status '{}'", status_s.as_str()))))?;
    let id = req_text(m, "id")?;
    let path = req_text(m, "path")?;
    let line_count = req_u32(m, "line_count")?;
    if line_count == 0 {
        return Err(CacheError::Malformed(Text::from_str("zero document line count")));
    }
    let hs_raw = req_list(m, "headings")?;
    let mut headings = Scratch::with_capacity(hs_raw.len().min(MAX_CACHE_RESERVE));
    for item in hs_raw {
        let Value::Map(hm) = item else {
            return Err(CacheError::Malformed(Text::from_str("heading entry is not a map")));
        };
        let level = req_u32(hm, "level")?;
        let level = u8::try_from(level).map_err(|err| {
            CacheError::Malformed(Text::formatted(format_args!("invalid heading level {level}: {err}")))
        })?;
        let start_line = req_u32(hm, "start_line")?;
        let end_line = req_u32(hm, "end_line")?;
        if !(1..=6).contains(&level) || start_line == 0 || start_line > end_line || end_line > line_count {
            return Err(CacheError::Malformed(Text::from_str("invalid heading level or line span")));
        }
        headings.push(HeadingSlice {
            level,
            title: req_text(hm, "title")?,
            start_line,
            end_line,
            excerpt: req_text(hm, "excerpt")?,
        });
    }
    Ok(DocNode {
        id,
        path,
        status,
        phase: opt_text(m, "phase")?,
        unbuilt_count: req_u32(m, "unbuilt_count")?,
        date: opt_text(m, "date")?,
        superseded_by: opt_text(m, "superseded_by")?,
        domain: req_text(m, "domain")?,
        title: req_text(m, "title")?,
        summary: req_text(m, "summary")?,
        line_count,
        headings,
        mentioned_crates: req_str_list(m, "mentioned_crates")?,
        linked_docs: req_str_list(m, "linked_docs")?,
        body_terms: req_text(m, "body_terms")?,
        hash: req_hash(m, "hash")?,
    })
}

fn note_from_value<'a>(v: &Value<Alloc<'a>>) -> Result<AgentNoteNode<'a>, CacheError<'a>> using alloc: Alloc<'a> {
    let Value::Map(m) = v else {
        return Err(CacheError::Malformed(Text::from_str("note entry is not a map")));
    };
    let kind_s = req_text(m, "kind")?;
    let kind = NoteKind::from_label(kind_s.as_str())
        .ok_or_else(|| CacheError::Malformed(Text::formatted(format_args!("bad note kind '{}'", kind_s.as_str()))))?;
    let id = req_text(m, "id")?;
    let note_id = req_text(m, "note_id")?;
    Ok(AgentNoteNode {
        id,
        path: req_text(m, "path")?,
        kind,
        note_id,
        date: opt_text(m, "date")?,
        state: opt_text(m, "state")?,
        area: req_text(m, "area")?,
        domain: req_text(m, "domain")?,
        summary: req_text(m, "summary")?,
        detail: req_text(m, "detail")?,
        tags: req_str_list(m, "tags")?,
        fresh: req_bool(m, "fresh")?,
        paths: req_str_list(m, "paths")?,
        symbols: req_str_list(m, "symbols")?,
        line: req_u32(m, "line")?,
        hash: req_hash(m, "hash")?,
    })
}

#[cfg(test)]
mod cache_tests {
    use super::{CacheError, CrateSnapshot, CtxIndex, FileSnapshot, NoteKind, RepoSnapshot};
    use crate::tests::ok;
    use crate::{QueryOpts, SearchError, search};

    #[test]
    fn incremental_dense_search_only_reuses_unchanged_nodes() {
        let a = blaze_own::testing::heap().alloc();
        let legacy = blaze_data::Value::record(a).field("schema_version", &2u64).build();
        assert!(matches!(CtxIndex::from_value(&legacy, a), Err(CacheError::SchemaVersionMismatch { found: 2, .. })));

        let before = [
            FileSnapshot { path: "keep.md", bytes: b"# Keep" },
            FileSnapshot { path: "edit.md", bytes: b"# Original" },
            FileSnapshot { path: "gone.md", bytes: b"# Gone" },
        ];
        let after = [
            FileSnapshot { path: "keep.md", bytes: b"# Keep" },
            FileSnapshot { path: "edit.md", bytes: b"# Replacement" },
        ];
        let mut snapshot = RepoSnapshot {
            excluded_paths: &[],
            crates: &[],
            docs: &before,
            kb_facts: None,
            kb_dead_ends: None,
            kb_baselines: None,
            anchor_sha256: &[],
        };
        let (mut old, _) = CtxIndex::build_incremental(None, &snapshot, a);
        for id in ["doc:keep.md", "doc:edit.md", "doc:gone.md"] {
            ok(old.embeddings.insert(id, &[1.0, 0.0]));
        }
        snapshot.docs = &after;
        let (next, _) = CtxIndex::build_incremental(Some(&old), &snapshot, a);
        let restored = ok(CtxIndex::from_cbor(next.to_cbor().as_slice(), a));
        assert_eq!(restored.embeddings.len(), 1);
        assert_eq!(restored.embeddings.get("doc:keep.md"), Some(&[1.0f32, 0.0][..]));

        snapshot.docs = &after[1..];
        let (last, stats) = CtxIndex::build_incremental(Some(&restored), &snapshot, a);
        assert_eq!((stats.reindexed, stats.removed), (0, 1));
        let mut opts = QueryOpts::new("replacement", 2000);
        opts.dense = Some(&[1.0, 0.0]);
        assert_eq!(search(&last, &opts, a).err(), Some(SearchError::NoEmbeddingsLoaded));
    }

    #[test]
    fn duplicate_ids_block_cache_loading_and_reuse_in_both_directions() {
        let a = blaze_own::testing::heap().alloc();
        let docs = [
            FileSnapshot { path: "same.md", bytes: b"# First" },
            FileSnapshot { path: "same.md", bytes: b"# Second" },
        ];
        let mut snapshot = RepoSnapshot {
            excluded_paths: &[],
            crates: &[],
            docs: &docs[1..],
            kb_facts: None,
            kb_dead_ends: None,
            kb_baselines: None,
            anchor_sha256: &[],
        };
        let (mut unique, _) = CtxIndex::build_incremental(None, &snapshot, a);
        ok(unique.embeddings.insert("doc:same.md", &[1.0]));
        snapshot.docs = &docs;
        let (mut duplicate, _) = CtxIndex::build_incremental(Some(&unique), &snapshot, a);
        assert!(duplicate.embeddings.is_empty());
        assert!(matches!(CtxIndex::from_value(&duplicate.to_value(a), a), Err(CacheError::Malformed(_))));

        ok(duplicate.embeddings.insert("doc:same.md", &[2.0]));
        snapshot.docs = &docs[1..];
        let (unique_again, _) = CtxIndex::build_incremental(Some(&duplicate), &snapshot, a);
        assert!(unique_again.embeddings.is_empty());
    }

    #[test]
    fn reparsing_kb_preserves_only_unchanged_note_inputs_after_reordering() {
        let a = blaze_own::testing::heap().alloc();
        let mut snapshot = RepoSnapshot {
            excluded_paths: &[],
            crates: &[],
            docs: &[],
            kb_facts: Some(FileSnapshot {
                path: "facts.jsonl",
                bytes: br#"{"id":"keep","summary":"Keep"}
{"id":"edit","summary":"Same","detail":"Old"}"#,
            }),
            kb_dead_ends: None,
            kb_baselines: None,
            anchor_sha256: &[],
        };
        let (mut old, _) = CtxIndex::build_incremental(None, &snapshot, a);
        ok(old.embeddings.insert("note:invariant:keep", &[1.0]));
        ok(old.embeddings.insert("note:invariant:edit", &[2.0]));
        snapshot.kb_facts = Some(FileSnapshot {
            path: "facts.jsonl",
            bytes: br#"{"id":"edit","summary":"Same","detail":"New"}
{"id":"keep","summary":"Keep"}"#,
        });
        let (next, stats) = CtxIndex::build_incremental(Some(&old), &snapshot, a);
        assert_eq!(stats.reindexed, 2);
        assert_eq!(next.notes[1].line, 2);
        assert_eq!(next.embeddings.get("note:invariant:keep"), Some(&[1.0f32][..]));
        assert_eq!(next.embeddings.get("note:invariant:edit"), None);
    }

    #[test]
    fn identical_bytes_with_changed_entry_path_or_kb_role_are_reindexed() {
        let a = blaze_own::testing::heap().alloc();
        let entry = |path: &'static str| CrateSnapshot {
            dir: "crates/demo",
            cargo_toml: b"[package]\nname = \"demo\"\n",
            entry_path: Some(path),
            entry_bytes: Some(b"pub fn demo() {}"),
        };
        let before = [entry("crates/demo/src/lib.rs")];
        let after = [entry("crates/demo/src/main.rs")];
        let mut snapshot = RepoSnapshot {
            excluded_paths: &[],
            crates: &before,
            docs: &[],
            kb_facts: Some(FileSnapshot { path: "notes.jsonl", bytes: br#"{"id":"sample","summary":"Demo"}"# }),
            kb_dead_ends: None,
            kb_baselines: None,
            anchor_sha256: &[],
        };
        let (old, _) = CtxIndex::build_incremental(None, &snapshot, a);
        assert_eq!(old.notes[0].kind, NoteKind::Invariant);
        snapshot.kb_dead_ends = snapshot.kb_facts.take();
        snapshot.crates = &after;
        let (new, stats) = CtxIndex::build_incremental(Some(&old), &snapshot, a);
        assert_eq!(stats.reindexed, 2);
        assert_eq!(new.crates[0].entry_file.as_str(), "crates/demo/src/main.rs");
        assert_eq!(new.notes[0].kind, NoteKind::DeadEnd);
        let (fresh, _) = CtxIndex::build_incremental(None, &snapshot, a);
        assert_eq!(new.to_cbor().as_slice(), fresh.to_cbor().as_slice());
    }
}
