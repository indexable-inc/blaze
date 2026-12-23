//! Unified query AST (`QueryExpr`), field/kind enums, ranking hints (`QueryHints`), and
//! SIMD anchor helpers shared across human and LLM query modes.

use crate::{GuardedVec, MAX_DNF_CLAUSES, MAX_PARSE_DEPTH, ParseError};
use crate::parser::{MAX_EXPR_NODES, MAX_QUERY_BYTES};
use blaze_own::{AllocFailure, Box as OwnBox, SharedAlloc, String as OwnString};
use blaze_search::engine::DEFAULT_RRF_K;

use crate::explain::{ExplainError, explain_ast};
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
#[derive(PartialEq)]
pub enum QueryExpr<'a> {
    /// Conjunction (`a b`, `a AND b`).
    And(GuardedVec<'a, QueryExpr<'a>>),
    /// Disjunction (`a | b`, `a OR b`).
    Or(GuardedVec<'a, QueryExpr<'a>>),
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
        words: GuardedVec<'a, OwnString<SharedAlloc<'a>>>,
        raw: OwnString<SharedAlloc<'a>>,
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

/// Count work before allocating any DNF clauses. Each subtree must fit, even
/// when a sibling would later reduce a Cartesian product to zero clauses.
#[derive(Default)]
struct ExprSize {
    nodes: usize,
    bytes: usize,
}

impl ExprSize {
    fn visit(
        &mut self,
        expr: &QueryExpr<'_>,
        depth: usize,
        negated: bool,
        factor: f32,
    ) -> Result<usize, ParseError> {
        if depth > MAX_PARSE_DEPTH {
            return Err(ParseError::TooDeep { offset: 0, max_depth: MAX_PARSE_DEPTH });
        }
        let words = if let QueryExpr::Phrase { words, .. } = expr { words.len() } else { 0 };
        self.nodes = self.nodes.saturating_add(1).saturating_add(words);
        if self.nodes > MAX_EXPR_NODES {
            return Err(ParseError::Limit { offset: 0, resource: "expression nodes", max: MAX_EXPR_NODES });
        }
        let bytes = match expr {
            QueryExpr::Not(inner) => return self.visit(inner, depth + 1, !negated, factor),
            QueryExpr::Field { inner, .. } => return self.visit(inner, depth + 1, negated, factor),
            QueryExpr::And(items) | QueryExpr::Or(items) => {
                let conjunction = matches!(expr, QueryExpr::And(_)) != negated;
                let mut clauses = usize::from(conjunction);
                for item in items.iter() {
                    let child = self.visit(item, depth + 1, negated, factor)?;
                    clauses = if conjunction {
                        clauses.saturating_mul(child)
                    } else {
                        clauses.saturating_add(child)
                    };
                    if clauses > MAX_DNF_CLAUSES {
                        return Err(ParseError::Limit {
                            offset: 0, resource: "DNF clauses", max: MAX_DNF_CLAUSES,
                        });
                    }
                }
                return Ok(clauses);
            }
            QueryExpr::Term { raw, lower, .. } => raw.len().max(lower.len()),
            QueryExpr::Phrase { raw, raw_lower, words, .. } => {
                let word_bytes = words.iter().fold(0usize, |sum, w| sum.saturating_add(w.len()));
                raw.len().max(raw_lower.len()).max(word_bytes)
            }
            QueryExpr::Regex { pattern, .. } => pattern.len(),
            QueryExpr::SimilarTo { path } => path.len(),
            QueryExpr::Range(_) => 0,
        };
        self.bytes = self.bytes.saturating_add(bytes);
        if self.bytes > MAX_QUERY_BYTES {
            return Err(ParseError::Limit { offset: 0, resource: "query bytes", max: MAX_QUERY_BYTES });
        }
        // Public constructors and enum literals can bypass both input decoders.
        // Scan only after bounding the total bytes, including derived text.
        let has_nul = match expr {
            QueryExpr::Term { raw, lower, .. } => raw.as_bytes().contains(&0) || lower.as_bytes().contains(&0),
            QueryExpr::Phrase { raw, raw_lower, words, .. } => {
                raw.as_bytes().contains(&0) || raw_lower.as_bytes().contains(&0)
                    || words.iter().any(|word| word.as_bytes().contains(&0))
            }
            QueryExpr::Regex { pattern, .. } => pattern.as_bytes().contains(&0),
            QueryExpr::SimilarTo { path } => path.as_bytes().contains(&0),
            QueryExpr::And(_) | QueryExpr::Or(_) | QueryExpr::Not(_)
            | QueryExpr::Field { .. } | QueryExpr::Range(_) => false,
        };
        if has_nul {
            return Err(ParseError::Nul { offset: 0 });
        }
        if let QueryExpr::Term { boost, .. } | QueryExpr::Phrase { boost, .. } = expr {
            let scaled = *boost * factor;
            if !scaled.is_finite() || scaled <= 0.0 {
                return Err(ParseError::InvalidBoost { offset: 0 });
            }
        }
        Ok(1)
    }
}

impl<'a> QueryExpr<'a> {
    /// Validates trees from either decoder and trees built directly by callers.
    /// A detached AST has no source spans, so errors refer to its start.
    pub fn validate(&self) -> Result<(), ParseError> {
        self.validated_size().map(|_| ())
    }

    pub(crate) fn validated_size(&self) -> Result<(usize, usize), ParseError> {
        let mut size = ExprSize::default();
        size.visit(self, 0, false, 1.0)?;
        Ok((size.nodes, size.bytes))
    }

    /// Constructs a [`QueryExpr::Term`] with precomputed ASCII lowercase text and rarest-byte SIMD anchor.
    pub fn try_term(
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
    pub fn try_phrase(
        raw_text: &str,
        max_slop: u16,
        boost: f32,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, AllocFailure> {
        let trimmed = raw_text.trim();
        let raw = OwnString::try_from_str_in(trimmed, alloc)?;
        let mut raw_lower = raw.try_clone_in(alloc)?;
        raw_lower.as_mut_str().make_ascii_lowercase();
        let mut words = GuardedVec::new_in(alloc);
        for word in raw_lower.as_str().split_ascii_whitespace() {
            let lower = OwnString::try_from_str_in(word, alloc)?;
            words.try_push(lower).map_err(|err| err.why)?;
        }
        Ok(Self::Phrase { words, raw, raw_lower, max_slop, boost })
    }

    /// Constructs a flattened conjunction, unwrapping single-element groups.
    pub fn try_and(
        items: GuardedVec<'a, Self>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, AllocFailure> {
        if !items.iter().any(|item| matches!(item, Self::And(_))) {
            return Ok(Self::group(items, Self::And));
        }
        let mut flat = GuardedVec::new_in(alloc);
        for child in Self::flattened(items, Join::And) {
            flat.try_push(child).map_err(|err| err.why)?;
        }
        Ok(Self::group(flat, Self::And))
    }

    /// Constructs a flattened disjunction, unwrapping single-element groups.
    pub fn try_or(
        items: GuardedVec<'a, Self>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, AllocFailure> {
        if !items.iter().any(|item| matches!(item, Self::Or(_))) {
            return Ok(Self::group(items, Self::Or));
        }
        let mut flat = GuardedVec::new_in(alloc);
        for child in Self::flattened(items, Join::Or) {
            flat.try_push(child).map_err(|err| err.why)?;
        }
        Ok(Self::group(flat, Self::Or))
    }

    fn flattened(
        items: GuardedVec<'a, Self>,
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
        mut items: GuardedVec<'a, Self>,
        wrap: fn(GuardedVec<'a, Self>) -> Self,
    ) -> Self {
        if items.len() == 1 {
            if let Some(only) = items.pop() {
                return only;
            }
        }
        wrap(items)
    }

    /// Deep-clones this AST into `alloc`.
    pub fn try_clone_in(&self, alloc: SharedAlloc<'a>) -> Result<Self, ParseError> {
        self.validate()?;
        self.clone_inner(alloc).map_err(|source| ParseError::AllocationFailed { offset: 0, source })
    }

    fn clone_inner(&self, alloc: SharedAlloc<'a>) -> Result<Self, AllocFailure> {
        Ok(match self {
            Self::And(items) => {
                let mut out = GuardedVec::try_with_capacity_in(items.len().min(4096), alloc)?;
                for item in items.iter() {
                    out.try_push(item.clone_inner(alloc)?).map_err(|err| err.why)?;
                }
                Self::And(out)
            }
            Self::Or(items) => {
                let mut out = GuardedVec::try_with_capacity_in(items.len().min(4096), alloc)?;
                for item in items.iter() {
                    out.try_push(item.clone_inner(alloc)?).map_err(|err| err.why)?;
                }
                Self::Or(out)
            }
            Self::Not(inner) => Self::Not(OwnBox::try_new_in(inner.clone_inner(alloc)?, alloc).map_err(|err| err.why)?),
            Self::Term { raw, lower, anchor_idx, anchor_lo, anchor_hi, fuzzy_max_dist, boost } => {
                Self::Term {
                    raw: raw.try_clone_in(alloc)?,
                    lower: lower.try_clone_in(alloc)?,
                    anchor_idx: *anchor_idx,
                    anchor_lo: *anchor_lo,
                    anchor_hi: *anchor_hi,
                    fuzzy_max_dist: *fuzzy_max_dist,
                    boost: *boost,
                }
            }
            Self::Phrase { words, raw, raw_lower, max_slop, boost } => {
                let mut w_out = GuardedVec::try_with_capacity_in(words.len().min(4096), alloc)?;
                for w in words.iter() {
                    w_out.try_push(w.try_clone_in(alloc)?).map_err(|err| err.why)?;
                }
                Self::Phrase {
                    words: w_out,
                    raw: raw.try_clone_in(alloc)?,
                    raw_lower: raw_lower.try_clone_in(alloc)?,
                    max_slop: *max_slop,
                    boost: *boost,
                }
            }
            Self::Regex { pattern, case_insensitive } => Self::Regex {
                pattern: pattern.try_clone_in(alloc)?,
                case_insensitive: *case_insensitive,
            },
            Self::Field { field, inner } => Self::Field {
                field: *field,
                inner: OwnBox::try_new_in(inner.clone_inner(alloc)?, alloc).map_err(|err| err.why)?,
            },
            Self::Range(rf) => Self::Range(*rf),
            Self::SimilarTo { path } => Self::SimilarTo { path: path.try_clone_in(alloc)? },
        })
    }

    /// Multiplies the ranking boost of every [`QueryExpr::Term`] and [`QueryExpr::Phrase`] inside `self`.
    pub fn scale_boost(&mut self, factor: f32) -> Result<(), ParseError> {
        // Validate all products before changing even one leaf.
        if !factor.is_finite() || factor <= 0.0 {
            return Err(ParseError::InvalidBoost { offset: 0 });
        }
        ExprSize::default().visit(self, 0, false, factor)?;
        self.scale_inner(factor);
        Ok(())
    }

    pub(crate) fn scale_inner(&mut self, factor: f32) {
        match self {
            Self::Term { boost, .. } | Self::Phrase { boost, .. } => *boost *= factor,
            Self::And(items) | Self::Or(items) => {
                for item in items.iter_mut() {
                    item.scale_inner(factor);
                }
            }
            Self::Not(inner) | Self::Field { inner, .. } => inner.scale_inner(factor),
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
    pub fn fingerprint(&self, alloc: SharedAlloc<'_>) -> Result<[u8; blaze_blake3::OUT_LEN], ExplainError> {
        let canonical = explain_ast(self, alloc)?;
        Ok(blaze_blake3::hash(canonical.as_bytes()))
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
    pub branches: GuardedVec<'a, QueryBranch<'a>>,
    pub rrf_k: f32,
}

impl<'a> ParsedQuery<'a> {
    /// Constructs a single-expression [`ParsedQuery`] with no RRF branches.
    pub fn single(expr: QueryExpr<'a>, hints: QueryHints, alloc: SharedAlloc<'a>) -> Self {
        Self { expr, hints, branches: GuardedVec::new_in(alloc), rrf_k: DEFAULT_RRF_K }
    }
}

/// ASCII lowercase fold for a single byte.
#[inline(always)]
pub const fn fold_ascii(b: u8) -> u8 {
    if b >= b'A' && b <= b'Z' { b + 32 } else { b }
}

/// Lowers `text` into an allocator-backed ASCII-folded [`OwnString`] (preserving valid non-ASCII UTF-8).
pub fn to_ascii_lowercase_in<'a>(text: &str, alloc: SharedAlloc<'a>) -> Result<OwnString<SharedAlloc<'a>>, AllocFailure> {
    let mut out = OwnString::try_from_str_in(text, alloc)?;
    out.as_mut_str().make_ascii_lowercase();
    Ok(out)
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
