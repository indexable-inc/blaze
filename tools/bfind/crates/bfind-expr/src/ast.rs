//! Unified query AST (`QueryExpr`), field/kind enums, ranking hints (`QueryHints`), and
//! SIMD anchor helpers shared across human and LLM query modes.

use blaze_own::{AllocFailure, Box as OwnBox, SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_search::engine::DEFAULT_RRF_K;

use crate::explain::explain_ast;
use crate::range::RangeFilter;

/// Default Levenshtein edit distance for fuzzy terms (`~term` or `term~`).
pub const DEFAULT_FUZZY_DIST: u8 = 1;

/// Default maximum word slop for bare `NEAR` without `/N`.
pub const DEFAULT_NEAR_SLOP: u16 = 5;

/// Structured field scope for [`QueryExpr::Field`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FieldKind {
    // Path / filesystem metadata
    Name,
    Dir,
    Path,
    Ext,
    Lang,
    Kind,
    // Code AST / symbol metadata
    Sym,
    Fn,
    Struct,
    Enum,
    Trait,
    Impl,
    Import,
    Def,
    // Media / PDF / document metadata
    Title,
    Author,
    Codec,
    Transcript,
}

impl FieldKind {
    /// Parses a case-insensitive field prefix (without trailing `:`) into a [`FieldKind`].
    pub fn parse_prefix(prefix: &str) -> Option<Self> {
        if prefix.eq_ignore_ascii_case("name") || prefix.eq_ignore_ascii_case("file") {
            Some(Self::Name)
        } else if prefix.eq_ignore_ascii_case("dir") || prefix.eq_ignore_ascii_case("folder") {
            Some(Self::Dir)
        } else if prefix.eq_ignore_ascii_case("path") || prefix.eq_ignore_ascii_case("in") {
            Some(Self::Path)
        } else if prefix.eq_ignore_ascii_case("ext") || prefix.eq_ignore_ascii_case("extension") {
            Some(Self::Ext)
        } else if prefix.eq_ignore_ascii_case("lang") || prefix.eq_ignore_ascii_case("language") {
            Some(Self::Lang)
        } else if prefix.eq_ignore_ascii_case("kind") || prefix.eq_ignore_ascii_case("type") {
            Some(Self::Kind)
        } else if prefix.eq_ignore_ascii_case("sym") || prefix.eq_ignore_ascii_case("symbol") {
            Some(Self::Sym)
        } else if prefix.eq_ignore_ascii_case("fn")
            || prefix.eq_ignore_ascii_case("func")
            || prefix.eq_ignore_ascii_case("function")
        {
            Some(Self::Fn)
        } else if prefix.eq_ignore_ascii_case("struct") {
            Some(Self::Struct)
        } else if prefix.eq_ignore_ascii_case("enum") {
            Some(Self::Enum)
        } else if prefix.eq_ignore_ascii_case("trait") {
            Some(Self::Trait)
        } else if prefix.eq_ignore_ascii_case("impl") {
            Some(Self::Impl)
        } else if prefix.eq_ignore_ascii_case("import") || prefix.eq_ignore_ascii_case("use") {
            Some(Self::Import)
        } else if prefix.eq_ignore_ascii_case("def") || prefix.eq_ignore_ascii_case("definition") {
            Some(Self::Def)
        } else if prefix.eq_ignore_ascii_case("title") {
            Some(Self::Title)
        } else if prefix.eq_ignore_ascii_case("author") {
            Some(Self::Author)
        } else if prefix.eq_ignore_ascii_case("codec") {
            Some(Self::Codec)
        } else if prefix.eq_ignore_ascii_case("transcript") {
            Some(Self::Transcript)
        } else {
            None
        }
    }

    /// Canonical lowercase field prefix name.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Name => "name",
            Self::Dir => "dir",
            Self::Path => "path",
            Self::Ext => "ext",
            Self::Lang => "lang",
            Self::Kind => "kind",
            Self::Sym => "sym",
            Self::Fn => "fn",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Trait => "trait",
            Self::Impl => "impl",
            Self::Import => "import",
            Self::Def => "def",
            Self::Title => "title",
            Self::Author => "author",
            Self::Codec => "codec",
            Self::Transcript => "transcript",
        }
    }
}

/// Semantic file/entry category recognized by `kind:` / `type:` filters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FileKind {
    Code,
    Doc,
    Pdf,
    Video,
    Image,
    Audio,
    Config,
    Dir,
    File,
}

impl FileKind {
    /// Parses a case-insensitive file kind name or common alias.
    pub fn parse(raw: &str) -> Option<Self> {
        let s = raw.trim();
        if s.eq_ignore_ascii_case("code") || s.eq_ignore_ascii_case("src") || s.eq_ignore_ascii_case("source") {
            Some(Self::Code)
        } else if s.eq_ignore_ascii_case("doc") || s.eq_ignore_ascii_case("docs") || s.eq_ignore_ascii_case("document") {
            Some(Self::Doc)
        } else if s.eq_ignore_ascii_case("pdf") {
            Some(Self::Pdf)
        } else if s.eq_ignore_ascii_case("video") || s.eq_ignore_ascii_case("vid") || s.eq_ignore_ascii_case("movie") {
            Some(Self::Video)
        } else if s.eq_ignore_ascii_case("image") || s.eq_ignore_ascii_case("img") || s.eq_ignore_ascii_case("photo") || s.eq_ignore_ascii_case("pic") {
            Some(Self::Image)
        } else if s.eq_ignore_ascii_case("audio") || s.eq_ignore_ascii_case("sound") || s.eq_ignore_ascii_case("music") {
            Some(Self::Audio)
        } else if s.eq_ignore_ascii_case("config") || s.eq_ignore_ascii_case("cfg") || s.eq_ignore_ascii_case("conf") {
            Some(Self::Config)
        } else if s.eq_ignore_ascii_case("dir") || s.eq_ignore_ascii_case("dirs") || s.eq_ignore_ascii_case("folder") || s.eq_ignore_ascii_case("d") {
            Some(Self::Dir)
        } else if s.eq_ignore_ascii_case("file") || s.eq_ignore_ascii_case("files") || s.eq_ignore_ascii_case("f") {
            Some(Self::File)
        } else {
            None
        }
    }

    /// Canonical lowercase kind name.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Code => "code",
            Self::Doc => "doc",
            Self::Pdf => "pdf",
            Self::Video => "video",
            Self::Image => "image",
            Self::Audio => "audio",
            Self::Config => "config",
            Self::Dir => "dir",
            Self::File => "file",
        }
    }
}

/// Expressive boolean, proximity, regex, field, range, and similarity query AST.
#[derive(Debug, PartialEq)]
pub enum QueryExpr<'a> {
    /// Conjunction (`a b`, `a AND b`).
    And(OwnVec<QueryExpr<'a>, SharedAlloc<'a>>),
    /// Disjunction (`a | b`, `a OR b`).
    Or(OwnVec<QueryExpr<'a>, SharedAlloc<'a>>),
    /// Logical negation (`!a`, `-a`, `NOT a`).
    Not(OwnBox<QueryExpr<'a>, SharedAlloc<'a>>),
    /// Single term with precomputed SIMD anchor byte, optional fuzzy distance, and ranking boost.
    Term {
        raw: OwnString<SharedAlloc<'a>>,
        lower: OwnString<SharedAlloc<'a>>,
        anchor_idx: usize,
        anchor_lo: u8,
        anchor_hi: u8,
        fuzzy_max_dist: u8,
        boost: f32,
    },
    /// Exact or sloppy proximity phrase (`"instagram story"`, `"instagram story"~5`, `insta NEAR/5 story`).
    Phrase {
        words: OwnVec<OwnString<SharedAlloc<'a>>, SharedAlloc<'a>>,
        raw_lower: OwnString<SharedAlloc<'a>>,
        max_slop: u16,
        boost: f32,
    },
    /// Regular expression literal (`/post.*story/i`).
    Regex {
        pattern: OwnString<SharedAlloc<'a>>,
        case_insensitive: bool,
    },
    /// Field-scoped subexpression (`fn:walk`, `kind:video`, `ext:(rs OR ts)`).
    Field {
        field: FieldKind,
        inner: OwnBox<QueryExpr<'a>, SharedAlloc<'a>>,
    },
    /// Numeric or relative-time metadata range filter (`size:>1mb`, `mtime:<7d`, `res:>=1080p`).
    Range(RangeFilter),
    /// Perceptual / embedding similarity query (`similar:frame.png`).
    SimilarTo {
        path: OwnString<SharedAlloc<'a>>,
    },
}

#[derive(Clone, Copy)]
enum Join {
    And,
    Or,
}

impl<'a> QueryExpr<'a> {
    /// Constructs a [`QueryExpr::Term`] with precomputed ASCII lowercase text and rarest-byte SIMD anchor.
    pub fn term(raw_str: &str, fuzzy_max_dist: u8, boost: f32, alloc: SharedAlloc<'a>) -> Self {
        let raw = string_from_str(raw_str, alloc);
        let lower = to_ascii_lowercase_in(raw_str, alloc);
        Self::anchored_term(raw, lower, fuzzy_max_dist, boost)
    }

    pub(crate) fn try_term(
        raw_str: &str,
        fuzzy_max_dist: u8,
        boost: f32,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, AllocFailure> {
        let raw = OwnString::try_from_str_in(raw_str, alloc)?;
        let mut lower = raw.try_clone_in(alloc)?;
        lower.as_mut_str().make_ascii_lowercase();
        Ok(Self::anchored_term(raw, lower, fuzzy_max_dist, boost))
    }

    fn anchored_term(
        raw: OwnString<SharedAlloc<'a>>,
        lower: OwnString<SharedAlloc<'a>>,
        fuzzy_max_dist: u8,
        boost: f32,
    ) -> Self {
        let bytes = lower.as_bytes();
        let anchor_idx = pick_rarest_byte_index(bytes);
        let anchor_lo = bytes.get(anchor_idx).copied().unwrap_or(0);
        let anchor_hi = anchor_lo.to_ascii_uppercase();
        Self::Term { raw, lower, anchor_idx, anchor_lo, anchor_hi, fuzzy_max_dist, boost }
    }

    /// Constructs a [`QueryExpr::Phrase`] from phrase text, splitting on ASCII whitespace into lowercase words.
    pub fn phrase(raw_text: &str, max_slop: u16, boost: f32, alloc: SharedAlloc<'a>) -> Self {
        let raw_lower = to_ascii_lowercase_in(raw_text.trim(), alloc);
        let mut words = OwnVec::new_in(alloc);
        for word in raw_lower.as_str().split_ascii_whitespace() {
            words.push(string_from_str(word, alloc));
        }
        Self::Phrase { words, raw_lower, max_slop, boost }
    }

    pub(crate) fn try_phrase(
        raw_text: &str,
        max_slop: u16,
        boost: f32,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, AllocFailure> {
        let trimmed = raw_text.trim();
        let mut raw_lower = OwnString::try_from_str_in(trimmed, alloc)?;
        raw_lower.as_mut_str().make_ascii_lowercase();
        let mut words = OwnVec::new_in(alloc);
        for word in raw_lower.as_str().split_ascii_whitespace() {
            let lower = OwnString::try_from_str_in(word, alloc)?;
            words.try_push(lower).map_err(|err| err.why)?;
        }
        Ok(Self::Phrase { words, raw_lower, max_slop, boost })
    }

    /// Constructs a flattened conjunction, unwrapping single-element groups.
    pub fn and(items: OwnVec<QueryExpr<'a>, SharedAlloc<'a>>, alloc: SharedAlloc<'a>) -> Self {
        let mut flat = OwnVec::new_in(alloc);
        for child in Self::flattened(items, Join::And) {
            flat.push(child);
        }
        Self::group(flat, Self::And)
    }

    pub(crate) fn try_and(
        items: OwnVec<Self, SharedAlloc<'a>>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, AllocFailure> {
        if !items.iter().any(|item| matches!(item, Self::And(_))) {
            return Ok(Self::group(items, Self::And));
        }
        let mut flat = OwnVec::new_in(alloc);
        for child in Self::flattened(items, Join::And) {
            flat.try_push(child).map_err(|err| err.why)?;
        }
        Ok(Self::group(flat, Self::And))
    }

    /// Constructs a flattened disjunction, unwrapping single-element groups.
    pub fn or(items: OwnVec<QueryExpr<'a>, SharedAlloc<'a>>, alloc: SharedAlloc<'a>) -> Self {
        let mut flat = OwnVec::new_in(alloc);
        for child in Self::flattened(items, Join::Or) {
            flat.push(child);
        }
        Self::group(flat, Self::Or)
    }

    pub(crate) fn try_or(
        items: OwnVec<Self, SharedAlloc<'a>>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, AllocFailure> {
        if !items.iter().any(|item| matches!(item, Self::Or(_))) {
            return Ok(Self::group(items, Self::Or));
        }
        let mut flat = OwnVec::new_in(alloc);
        for child in Self::flattened(items, Join::Or) {
            flat.try_push(child).map_err(|err| err.why)?;
        }
        Ok(Self::group(flat, Self::Or))
    }

    fn flattened(
        items: OwnVec<Self, SharedAlloc<'a>>,
        join: Join,
    ) -> impl Iterator<Item = Self> {
        items.into_iter().flat_map(move |item| {
            let (single, children) = match (join, item) {
                (Join::And, Self::And(children)) | (Join::Or, Self::Or(children)) => {
                    (None, Some(children))
                }
                (Join::Or, item @ Self::And(_))
                | (Join::And, item @ Self::Or(_))
                | (Join::And | Join::Or, item @ (Self::Not(_) | Self::Term { .. } | Self::Phrase { .. }
                    | Self::Regex { .. } | Self::Field { .. } | Self::Range(_)
                    | Self::SimilarTo { .. })) => (Some(item), None),
            };
            single.into_iter().chain(children.into_iter().flatten())
        })
    }

    fn group(
        mut items: OwnVec<Self, SharedAlloc<'a>>,
        wrap: fn(OwnVec<Self, SharedAlloc<'a>>) -> Self,
    ) -> Self {
        if items.len() == 1 {
            if let Some(only) = items.pop() {
                return only;
            }
        }
        wrap(items)
    }

    /// Wraps `inner` in [`QueryExpr::Not`].
    pub fn not(inner: QueryExpr<'a>, alloc: SharedAlloc<'a>) -> Self {
        Self::Not(OwnBox::new_in(inner, alloc))
    }

    /// Wraps `inner` in [`QueryExpr::Field`].
    pub fn field(field: FieldKind, inner: QueryExpr<'a>, alloc: SharedAlloc<'a>) -> Self {
        Self::Field { field, inner: OwnBox::new_in(inner, alloc) }
    }

    /// Deep-clones this AST into `alloc`.
    pub fn clone_in(&self, alloc: SharedAlloc<'a>) -> Self {
        match self {
            Self::And(items) => {
                let mut out = OwnVec::with_capacity_in(items.len().min(4096), alloc);
                for item in items.iter() {
                    out.push(item.clone_in(alloc));
                }
                Self::And(out)
            }
            Self::Or(items) => {
                let mut out = OwnVec::with_capacity_in(items.len().min(4096), alloc);
                for item in items.iter() {
                    out.push(item.clone_in(alloc));
                }
                Self::Or(out)
            }
            Self::Not(inner) => Self::Not(OwnBox::new_in(inner.clone_in(alloc), alloc)),
            Self::Term { raw, lower, anchor_idx, anchor_lo, anchor_hi, fuzzy_max_dist, boost } => {
                Self::Term {
                    raw: string_from_str(raw.as_str(), alloc),
                    lower: string_from_str(lower.as_str(), alloc),
                    anchor_idx: *anchor_idx,
                    anchor_lo: *anchor_lo,
                    anchor_hi: *anchor_hi,
                    fuzzy_max_dist: *fuzzy_max_dist,
                    boost: *boost,
                }
            }
            Self::Phrase { words, raw_lower, max_slop, boost } => {
                let mut w_out = OwnVec::with_capacity_in(words.len().min(4096), alloc);
                for w in words.iter() {
                    w_out.push(string_from_str(w.as_str(), alloc));
                }
                Self::Phrase {
                    words: w_out,
                    raw_lower: string_from_str(raw_lower.as_str(), alloc),
                    max_slop: *max_slop,
                    boost: *boost,
                }
            }
            Self::Regex { pattern, case_insensitive } => Self::Regex {
                pattern: string_from_str(pattern.as_str(), alloc),
                case_insensitive: *case_insensitive,
            },
            Self::Field { field, inner } => Self::Field {
                field: *field,
                inner: OwnBox::new_in(inner.clone_in(alloc), alloc),
            },
            Self::Range(rf) => Self::Range(*rf),
            Self::SimilarTo { path } => Self::SimilarTo { path: string_from_str(path.as_str(), alloc) },
        }
    }

    /// Multiplies the ranking boost of every [`QueryExpr::Term`] and [`QueryExpr::Phrase`] inside `self`.
    pub fn scale_boost(&mut self, factor: f32) {
        match self {
            Self::Term { boost, .. } | Self::Phrase { boost, .. } => *boost *= factor,
            Self::And(items) | Self::Or(items) => {
                for item in items.iter_mut() {
                    item.scale_boost(factor);
                }
            }
            Self::Not(inner) | Self::Field { inner, .. } => inner.scale_boost(factor),
            Self::Regex { .. } | Self::Range(_) | Self::SimilarTo { .. } => {}
        }
    }

    /// If `self` is a `kind:<k>` field expression with a single term, returns its parsed [`FileKind`].
    pub fn as_file_kind(&self) -> Option<FileKind> {
        let Self::Field { field: FieldKind::Kind, inner } = self else {
            return None;
        };
        let Self::Term { lower, .. } = inner.as_ref() else {
            return None;
        };
        FileKind::parse(lower.as_str())
    }

    /// Deterministic BLAKE3 content fingerprint of this AST's canonical explanation form.
    pub fn fingerprint(&self, alloc: SharedAlloc<'a>) -> [u8; blaze_blake3::OUT_LEN] {
        let canonical = explain_ast(self, alloc);
        blaze_blake3::hash(canonical.as_bytes())
    }
}

/// Ranking field-weight hints supplied by LLM structured queries (`boost: { dir: 3.0, sym: 2.5 }`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BoostWeights {
    pub name: f32,
    pub dir: f32,
    pub path: f32,
    pub ext: f32,
    pub sym: f32,
    pub fn_sym: f32,
    pub def: f32,
    pub content: f32,
    pub title: f32,
    pub transcript: f32,
    pub phrase: f32,
    pub recency: f32,
}

impl BoostWeights {
    /// Neutral `1.0` multiplier across all ranking signals.
    pub const DEFAULT: Self = Self {
        name: 1.0,
        dir: 1.0,
        path: 1.0,
        ext: 1.0,
        sym: 1.0,
        fn_sym: 1.0,
        def: 1.0,
        content: 1.0,
        title: 1.0,
        transcript: 1.0,
        phrase: 1.0,
        recency: 1.0,
    };
}

/// Non-boolean scoring and matching hints decoded alongside [`QueryExpr`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QueryHints {
    pub boost: BoostWeights,
    pub case_sensitive: bool,
}

impl QueryHints {
    pub const DEFAULT: Self = Self { boost: BoostWeights::DEFAULT, case_sensitive: false };
}

/// Single weighted query branch for multi-branch cross-language Reciprocal Rank Fusion (RRF).
#[derive(Debug, PartialEq)]
pub struct QueryBranch<'a> {
    pub terms: OwnString<SharedAlloc<'a>>,
    pub expr: QueryExpr<'a>,
    pub lang: Option<OwnString<SharedAlloc<'a>>>,
    pub weight: f32,
}

/// Complete output of LLM structured query decoding (`parse_query_tab` / `parse_query_json`).
#[derive(Debug, PartialEq)]
pub struct ParsedQuery<'a> {
    pub expr: QueryExpr<'a>,
    pub hints: QueryHints,
    pub branches: OwnVec<QueryBranch<'a>, SharedAlloc<'a>>,
    pub rrf_k: f32,
}

impl<'a> ParsedQuery<'a> {
    /// Constructs a single-expression [`ParsedQuery`] with no RRF branches.
    pub fn single(expr: QueryExpr<'a>, hints: QueryHints, alloc: SharedAlloc<'a>) -> Self {
        Self { expr, hints, branches: OwnVec::new_in(alloc), rrf_k: DEFAULT_RRF_K }
    }
}

/// ASCII lowercase fold for a single byte.
#[inline(always)]
pub const fn fold_ascii(b: u8) -> u8 {
    if b >= b'A' && b <= b'Z' { b + 32 } else { b }
}

/// Copies `text` into an allocator-backed [`OwnString`].
pub fn string_from_str<'a>(text: &str, alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    OwnString::from_str_in(text, alloc)
}

/// Lowers `text` into an allocator-backed ASCII-folded [`OwnString`] (preserving valid non-ASCII UTF-8).
pub fn to_ascii_lowercase_in<'a>(text: &str, alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    let mut out = string_from_str(text, alloc);
    out.as_mut_str().make_ascii_lowercase();
    out
}

/// Approximate rarity rank of ASCII lowercase bytes in English + source code.
/// Higher value = rarer byte -> stronger SIMD `memchr2` prefilter anchor.
#[inline(always)]
pub const fn byte_rarity(b: u8) -> u8 {
    match fold_ascii(b) {
        b'z' | b'q' | b'x' | b'j' => 250,
        b'k' | b'v' | b'w' | b'y' => 220,
        b'b' | b'g' | b'p' | b'f' => 190,
        b'm' | b'h' | b'c' | b'u' => 155,
        b'd' | b'l' | b'r' => 120,
        b'n' | b's' | b'i' | b'o' => 85,
        b't' | b'a' | b'e' => 50,
        b'0'..=b'9' => 175,
        b' ' | b'\n' | b'\t' => 5,
        _ => 210,
    }
}

/// Picks the byte index of the rarest byte in `needle` for SIMD anchor scanning.
#[inline]
pub fn pick_rarest_byte_index(needle: &[u8]) -> usize {
    needle
        .iter()
        .enumerate()
        .fold((0usize, 0u8), |(best_i, best_r), (i, &b)| {
            let r = byte_rarity(b);
            if r > best_r { (i, r) } else { (best_i, best_r) }
        })
        .0
}
