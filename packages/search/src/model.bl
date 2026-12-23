//! Generic entity, field, graph edge, and behavioral signal types.
//!
//! Deliberately decoupled from filesystems so code symbols, chat messages, emails, notes,
//! web pages, agent memories, and arbitrary records live in one unified index.

/// Stable document identifier inside a [`SearchEngine`](crate::SearchEngine).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DocId(pub u32);

impl DocId {
    /// Zero-based index into document tables.
    #[inline]
    pub const fn index(self) -> usize {
        #[cfg(target_pointer_width = "64")]
        let bytes = {
            let [a, b, c, d] = self.0.to_le_bytes();
            [a, b, c, d, 0, 0, 0, 0]
        };
        #[cfg(target_pointer_width = "32")]
        let bytes = self.0.to_le_bytes();
        #[cfg(target_pointer_width = "16")]
        let bytes = {
            let [a, b, ..] = self.0.to_le_bytes();
            [a, b]
        };
        usize::from_le_bytes(bytes)
    }
}

/// Kind of indexed entity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum DocKind {
    File,
    Directory,
    Symbol,
    Message,
    Email,
    Note,
    WebPage,
    Memory,
    Record,
}

impl DocKind {
    /// All variants in canonical order.
    pub const ALL: [DocKind; 9] = [
        DocKind::File,
        DocKind::Directory,
        DocKind::Symbol,
        DocKind::Message,
        DocKind::Email,
        DocKind::Note,
        DocKind::WebPage,
        DocKind::Memory,
        DocKind::Record,
    ];

    /// Canonical lowercase label for serialization and facets.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            DocKind::File => "file",
            DocKind::Directory => "directory",
            DocKind::Symbol => "symbol",
            DocKind::Message => "message",
            DocKind::Email => "email",
            DocKind::Note => "note",
            DocKind::WebPage => "web_page",
            DocKind::Memory => "memory",
            DocKind::Record => "record",
        }
    }

    /// Parses a canonical label (case-insensitive ASCII).
    pub fn parse(s: &str) -> Option<Self> {
        if s.eq_ignore_ascii_case("file") {
            Some(DocKind::File)
        } else if s.eq_ignore_ascii_case("directory") || s.eq_ignore_ascii_case("dir") {
            Some(DocKind::Directory)
        } else if s.eq_ignore_ascii_case("symbol") {
            Some(DocKind::Symbol)
        } else if s.eq_ignore_ascii_case("message") {
            Some(DocKind::Message)
        } else if s.eq_ignore_ascii_case("email") {
            Some(DocKind::Email)
        } else if s.eq_ignore_ascii_case("note") {
            Some(DocKind::Note)
        } else if s.eq_ignore_ascii_case("web_page") || s.eq_ignore_ascii_case("webpage") {
            Some(DocKind::WebPage)
        } else if s.eq_ignore_ascii_case("memory") {
            Some(DocKind::Memory)
        } else if s.eq_ignore_ascii_case("record") {
            Some(DocKind::Record)
        } else {
            None
        }
    }

    /// Dense array index in `0..9`.
    #[inline]
    pub const fn index(self) -> usize {
        match self {
            DocKind::File => 0,
            DocKind::Directory => 1,
            DocKind::Symbol => 2,
            DocKind::Message => 3,
            DocKind::Email => 4,
            DocKind::Note => 5,
            DocKind::WebPage => 6,
            DocKind::Memory => 7,
            DocKind::Record => 8,
        }
    }
}

/// Semantic role of a text field within a document, carrying its default BM25F boost weight.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FieldKind {
    Title,
    Path,
    Symbol,
    Tag,
    Body,
    Author,
    Meta,
}

impl FieldKind {
    /// Total number of field kinds.
    pub const COUNT: usize = 7;

    /// All field kinds in canonical index order.
    pub const ALL: [FieldKind; Self::COUNT] = [
        FieldKind::Title,
        FieldKind::Path,
        FieldKind::Symbol,
        FieldKind::Tag,
        FieldKind::Body,
        FieldKind::Author,
        FieldKind::Meta,
    ];

    /// Default BM25F field boost weight.
    #[inline]
    pub const fn weight(self) -> f32 {
        match self {
            FieldKind::Title => 4.0,
            FieldKind::Path => 3.0,
            FieldKind::Symbol => 3.5,
            FieldKind::Tag => 2.5,
            FieldKind::Body => 1.0,
            FieldKind::Author => 1.5,
            FieldKind::Meta => 0.8,
        }
    }

    /// Dense array index in `0..FieldKind::COUNT`.
    #[inline]
    pub const fn index(self) -> usize {
        match self {
            FieldKind::Title => 0,
            FieldKind::Path => 1,
            FieldKind::Symbol => 2,
            FieldKind::Tag => 3,
            FieldKind::Body => 4,
            FieldKind::Author => 5,
            FieldKind::Meta => 6,
        }
    }

    /// Canonical lowercase label.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            FieldKind::Title => "title",
            FieldKind::Path => "path",
            FieldKind::Symbol => "symbol",
            FieldKind::Tag => "tag",
            FieldKind::Body => "body",
            FieldKind::Author => "author",
            FieldKind::Meta => "meta",
        }
    }

    /// Parses a canonical field label (case-insensitive ASCII).
    pub fn parse(s: &str) -> Option<Self> {
        if s.eq_ignore_ascii_case("title") {
            Some(FieldKind::Title)
        } else if s.eq_ignore_ascii_case("path") {
            Some(FieldKind::Path)
        } else if s.eq_ignore_ascii_case("symbol") {
            Some(FieldKind::Symbol)
        } else if s.eq_ignore_ascii_case("tag") {
            Some(FieldKind::Tag)
        } else if s.eq_ignore_ascii_case("body") {
            Some(FieldKind::Body)
        } else if s.eq_ignore_ascii_case("author") {
            Some(FieldKind::Author)
        } else if s.eq_ignore_ascii_case("meta") {
            Some(FieldKind::Meta)
        } else {
            None
        }
    }
}

/// Borrowed field text passed during document ingestion.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldSlice<'a> {
    pub kind: FieldKind,
    pub text: &'a str,
}

impl<'a> FieldSlice<'a> {
    /// Constructs a field slice.
    #[inline]
    pub const fn new(kind: FieldKind, text: &'a str) -> Self {
        Self { kind, text }
    }
}

/// Borrowed document payload for [`SearchEngine::upsert_doc`](crate::SearchEngine::upsert_doc).
#[derive(Clone, Copy, Debug)]
pub struct DocInput<'a> {
    pub uri: &'a str,
    pub namespace: &'a str,
    pub kind: DocKind,
    pub updated_ms: u64,
    pub fields: &'a [FieldSlice<'a>],
}

/// Directed relationship between two entities in [`EntityGraph`](crate::EntityGraph).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EdgeKind {
    Import,
    Reference,
    Call,
    Link,
    Reply,
    CoChange,
    Parent,
    Mention,
}

impl EdgeKind {
    /// Canonical lowercase label.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            EdgeKind::Import => "import",
            EdgeKind::Reference => "reference",
            EdgeKind::Call => "call",
            EdgeKind::Link => "link",
            EdgeKind::Reply => "reply",
            EdgeKind::CoChange => "co_change",
            EdgeKind::Parent => "parent",
            EdgeKind::Mention => "mention",
        }
    }

    /// Parses a canonical edge label (case-insensitive ASCII).
    pub fn parse(s: &str) -> Option<Self> {
        if s.eq_ignore_ascii_case("import") {
            Some(EdgeKind::Import)
        } else if s.eq_ignore_ascii_case("reference") {
            Some(EdgeKind::Reference)
        } else if s.eq_ignore_ascii_case("call") {
            Some(EdgeKind::Call)
        } else if s.eq_ignore_ascii_case("link") {
            Some(EdgeKind::Link)
        } else if s.eq_ignore_ascii_case("reply") {
            Some(EdgeKind::Reply)
        } else if s.eq_ignore_ascii_case("co_change") || s.eq_ignore_ascii_case("cochange") {
            Some(EdgeKind::CoChange)
        } else if s.eq_ignore_ascii_case("parent") {
            Some(EdgeKind::Parent)
        } else if s.eq_ignore_ascii_case("mention") {
            Some(EdgeKind::Mention)
        } else {
            None
        }
    }
}

/// Weighted directed edge in the entity authority graph.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Edge {
    pub src: DocId,
    pub dst: DocId,
    pub kind: EdgeKind,
    pub weight: f32,
}

/// Who generated a behavioral signal event.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ActorKind {
    Human,
    Llm,
}

impl ActorKind {
    /// Canonical lowercase label.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            ActorKind::Human => "human",
            ActorKind::Llm => "llm",
        }
    }

    /// Parses a canonical actor label (case-insensitive ASCII).
    pub fn parse(s: &str) -> Option<Self> {
        if s.eq_ignore_ascii_case("human") {
            Some(ActorKind::Human)
        } else if s.eq_ignore_ascii_case("llm") {
            Some(ActorKind::Llm)
        } else {
            None
        }
    }
}

/// Behavioral interaction recorded in [`SignalLedger`](crate::SignalLedger).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EventKind {
    Open,
    Edit,
    Commit,
    Cite,
    DwellMs(u32),
    VoteUp,
    VoteDown,
    Skip,
}

/// Timestamped behavioral observation for frecency and query-specific Navboost scoring.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SignalEvent {
    pub ts_ms: u64,
    pub actor: ActorKind,
    pub kind: EventKind,
    pub doc_id: DocId,
    pub query_sig: Option<u64>,
}
