//! Bridge between `bfind-expr` (`QueryExpr`, `ParsedQuery`, `eval_bool_expr`,
//! `extract_positive_terms`, `explain_ast`) and `bfind`'s fast BM25F + trigram + multimodal engine.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit `SharedAlloc`.

use core::fmt;

use bfind_expr::{
    DEFAULT_RRF_K, FieldKind, FileKind, LeafPred, NumRange, ParsedQuery, PositiveTerms,
    QueryBranch, QueryExpr, QueryHints, RangeFilter, TimeRange, ValidatedExpr, write_explain_ast,
    extract_positive_terms, parse_query_json, parse_query_str, parse_query_tab,
};
use bfind_extract::{CodeLang, CodeSymbol, ImageMetadata, MediaMetadata, PdfDoc, SymbolKind};
use bfind_expr::GuardedVec;
use blaze_own::{AllocFailure, SharedAlloc, String as OwnString};
use blaze_search::signals::query_signature;

use crate::format::{Output, RenderError};
use crate::ignore::FileClass;
use crate::query::{MAX_EXT_FILTERS, MAX_TERMS, Query, QueryTerm, TypeFilter};
use crate::tokenize::{
    TokenIter, contains_ignore_ascii_case, eq_ignore_ascii_case, find_literal, find_token_sequence_span,
    fold_ascii, is_compound_identifier,
};

/// Bound the aggregate work per document, including all alternations and predicates.
const MAX_REGEX_BYTES: usize = 1024;

/// The parser bounds nesting, but AND/OR and structured queries can introduce
/// additional levels. Bound the resulting tree before DNF expansion and evaluation.
fn check_expr(
    expr: &QueryExpr<'_>,
    depth: usize,
    nodes: &mut usize,
    regex_bytes: &mut usize,
) -> Result<(), &'static str> {
    if depth > 2 * bfind_expr::MAX_PARSE_DEPTH {
        return Err("query expression is too deeply nested");
    }
    *nodes = nodes.checked_sub(1).ok_or("query has too many expressions")?;
    match expr {
        QueryExpr::And(items) | QueryExpr::Or(items) => {
            for item in items.iter() {
                check_expr(item, depth + 1, nodes, regex_bytes)?;
            }
        }
        QueryExpr::Not(inner) | QueryExpr::Field { inner, .. } => {
            check_expr(inner, depth + 1, nodes, regex_bytes)?;
        }
        QueryExpr::Regex { pattern, .. } => {
            *regex_bytes = regex_bytes.checked_sub(pattern.len()).ok_or("regex byte limit exceeded")?;
        }
        QueryExpr::Term { .. } | QueryExpr::Phrase { .. } | QueryExpr::Range(_)
        | QueryExpr::SimilarTo { .. } => {}
    }
    Ok(())
}

/// Maximum words scanned during sloppy proximity phrase matching (`"a b"~5`).
const MAX_PROX_WORDS: usize = 65_536;

/// Typed compilation error for human string, `--query-tab`, or `--query-json` queries.
#[derive(Debug)]
pub struct QueryCompileError<'a> {
    pub message: OwnString<SharedAlloc<'a>>,
}

impl<'a> QueryCompileError<'a> {
    fn new(alloc: SharedAlloc<'a>, reason: fmt::Arguments<'_>) -> Self {
        let mut message = Output(OwnString::new_in(alloc));
        // Never report a cut diagnostic as complete. An empty message lets
        // Display explain the refusal without another allocation.
        if message.write_fmt(reason).is_err() {
            return Self { message: OwnString::new_in(alloc) };
        }
        Self { message: message.0 }
    }
}

impl fmt::Display for QueryCompileError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.message.is_empty() {
            return f.write_str("query compilation failed and its diagnostic could not be allocated");
        }
        f.write_str(self.message.as_str())
    }
}

/// One compiled branch of a multi-branch cross-language RRF query.
#[derive(Debug)]
pub struct CompiledBranch<'a> {
    pub terms: OwnString<SharedAlloc<'a>>,
    pub lang: Option<OwnString<SharedAlloc<'a>>>,
    pub weight: f32,
    pub compiled: CompiledQuery<'a>,
}

/// Unified compiled query combining `bfind-expr`'s AST, extracted positive literals/trigrams,
/// `bfind::query::Query` for BM25F + trigram + SIMD speed, multi-branch RRF metadata, and fast
/// pre-filter flags.
#[derive(Debug)]
pub struct CompiledQuery<'a> {
    /// Display/canonical query label for headers and spill files.
    pub display_query: OwnString<SharedAlloc<'a>>,
    /// Only the compiler may install a tree after checking its size and depth.
    expr: ValidatedExpr<'a>,
    /// Boost weights and case-sensitivity hints.
    pub hints: QueryHints,
    /// Positive literals, sorted unique trigrams, and bounded DNF clauses.
    pub positive: PositiveTerms<'a>,
    /// Bridged `bfind::query::Query` feeding BM25F, trigram lookup, and NEON/SSE2 SIMD scan.
    pub legacy: Query<'a>,
    /// Optional weighted cross-language RRF branches decoded from `--query-tab` / `--query-json`.
    pub branches: GuardedVec<'a, CompiledBranch<'a>>,
    /// Reciprocal Rank Fusion smoothing constant `k` (default `60.0`).
    pub rrf_k: f32,
    /// True if every candidate must strictly satisfy `eval_bool_expr(&self.expr, ...)`.
    /// False for simple Google-style free-text queries that keep graceful multi-clause quorum ranking.
    pub strict_boolean: bool,
    /// True if the AST contains code-symbol predicates (`fn:`, `struct:`, `sym:`, `trait:`, etc.).
    pub needs_code_symbols: bool,
    /// True if the AST explicitly asks for PDFs (`kind:pdf`, `pages:`, `title:`, `author:`).
    pub needs_pdf: bool,
    /// True if the AST asks for video metadata (`kind:video`, `duration:`, `codec:`, `res:`).
    pub needs_video_meta: bool,
    /// True if the AST asks for image metadata (`kind:image`, `res:`, `width:`, `height:`, `similar:`).
    pub needs_image_meta: bool,
    /// True if the AST asks for subtitle/transcript matching (`transcript:` or `kind:video` + text).
    pub needs_subtitles: bool,
    /// Target path for `similar:<path>` perceptual GPU cosine search, if present.
    pub similar_target: Option<OwnString<SharedAlloc<'a>>>,
    /// Top-level ANDed `FileKind` bitmask (0 = unrestricted).
    pub required_kinds_mask: u16,
    /// Top-level ANDed file-size range filter (enables zero-I/O walk/index pruning).
    pub size_filter: Option<NumRange<u64>>,
    /// Top-level ANDed relative modification-age filter (enables zero-I/O walk/index pruning).
    pub mtime_filter: Option<TimeRange>,
    /// Top-level ANDed depth range filter.
    pub depth_filter: Option<NumRange<u32>>,
    /// Top-level ANDed `lang:` filters (lowercased).
    pub lang_filters: GuardedVec<'a, OwnString<SharedAlloc<'a>>>,
    /// True if the query has any predicate that can match a file purely by metadata/range/kind
    /// even when `legacy.terms` is empty (e.g. `kind:video duration:10s..2m`, `size:>1mb`, `similar:a.png`).
    pub allows_termless_match: bool,
    /// True if at least one boolean branch of `expr` can be satisfied without matching any positive
    /// literal term (e.g. `foo OR NOT bar`, or filter-only `ext:rs` / `path:src`).
    pub has_termless_branch: bool,
}

impl<'a> CompiledQuery<'a> {
    /// Compiles a human/power-user CLI query string through `bfind_expr::parse_query_str`.
    pub fn from_cli_str(
        input: &str,
        case_sensitive: bool,
        extra_exts: &[OwnString<SharedAlloc<'a>>],
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, QueryCompileError<'a>> {
        let expr = parse_query_str(input, alloc).map_err(|err| {
            QueryCompileError::new(alloc, format_args!("query syntax error: {err}"))
        })?;
        let hints = QueryHints { case_sensitive, ..QueryHints::DEFAULT };
        Self::from_parsed(
            Some(input),
            ParsedQuery::single(expr, hints, alloc),
            case_sensitive,
            extra_exts,
            alloc,
        )
    }

    /// Compiles an LLM-first `--query-tab` structured query via `bfind_expr::parse_query_tab`.
    pub fn from_tab(
        tab_text: &str,
        case_sensitive: bool,
        extra_exts: &[OwnString<SharedAlloc<'a>>],
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, QueryCompileError<'a>> {
        let parsed = parse_query_tab(tab_text.as_bytes(), alloc).map_err(|err| {
            QueryCompileError::new(alloc, format_args!("--query-tab error: {err}"))
        })?;
        Self::from_parsed(None, parsed, case_sensitive, extra_exts, alloc)
    }

    /// Compiles an LLM-first `--query-json` structured query via `bfind_expr::parse_query_json`.
    pub fn from_json(
        json_text: &str,
        case_sensitive: bool,
        extra_exts: &[OwnString<SharedAlloc<'a>>],
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, QueryCompileError<'a>> {
        let parsed = parse_query_json(json_text.as_bytes(), alloc).map_err(|err| {
            QueryCompileError::new(alloc, format_args!("--query-json error: {err}"))
        })?;
        Self::from_parsed(None, parsed, case_sensitive, extra_exts, alloc)
    }

    fn from_parsed(
        raw_input: Option<&str>,
        parsed: ParsedQuery<'a>,
        cli_case_sensitive: bool,
        extra_exts: &[OwnString<SharedAlloc<'a>>],
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, QueryCompileError<'a>> {
        let mut nodes = 4 * MAX_TERMS;
        let mut regex_bytes = MAX_REGEX_BYTES;
        let compile_error = |reason: &'static str| QueryCompileError::new(alloc, format_args!("{reason}"));
        if extra_exts.len() > MAX_EXT_FILTERS {
            return Err(compile_error("too many extension filters"));
        }
        let mut filter_bytes = bfind_expr::MAX_QUERY_BYTES;
        for ext in extra_exts {
            filter_bytes = filter_bytes.checked_sub(ext.len())
                .ok_or_else(|| compile_error("extension filters exceed 64 KiB"))?;
            if ext.as_str().contains('\0') {
                return Err(compile_error("extension filter contains NUL"));
            }
        }
        // Every branch is searched. Charge their combined work before extracting
        // positive terms or copying inherited filters into any branch.
        for expr in core::iter::once(&parsed.expr).chain(parsed.branches.iter().map(|b| &b.expr)) {
            check_expr(expr, 1, &mut nodes, &mut regex_bytes).map_err(compile_error)?;
        }
        let allocation_error = |err: AllocFailure| {
            QueryCompileError::new(alloc, format_args!("insufficient memory compiling query: {err}"))
        };
        let case_sensitive = cli_case_sensitive || parsed.hints.case_sensitive;
        let hints = QueryHints { case_sensitive, ..parsed.hints };
        let rrf_k = if parsed.rrf_k.is_finite() && parsed.rrf_k > 0.0 {
            parsed.rrf_k
        } else {
            DEFAULT_RRF_K
        };
        let expression_error = |err: bfind_expr::ParseError| {
            QueryCompileError::new(alloc, format_args!("query expression: {err}"))
        };
        let positive = extract_positive_terms(&parsed.expr, alloc).map_err(expression_error)?;

        let (display_query, force_strict) = match raw_input {
            Some(input) => {
                let mut display = OwnString::new_in(alloc);
                display.try_push_str(input).map_err(allocation_error)?;
                (display, raw_uses_strict_boolean_syntax(input))
            }
            None => {
                let display = format_parsed_display(&parsed, alloc).map_err(|err| {
                    QueryCompileError::new(alloc, format_args!("formatting query: {err}"))
                })?;
                (display, parsed.branches.is_empty())
            }
        };
        let raw = OwnString::try_from_str_in(display_query.as_str(), alloc)
            .map_err(allocation_error)?;
        let mut acc = BridgeAcc::new(alloc, case_sensitive);
        for ext in extra_exts {
            let mut s = OwnString::new_in(alloc);
            s.try_push_str(ext.as_str()).map_err(allocation_error)?;
            acc.ext_filters.try_push(s).map_err(|err| allocation_error(err.why))?;
        }

        let expr = ValidatedExpr::new(parsed.expr).map_err(expression_error)?;
        acc.scan_ast(&expr, None, false, true).map_err(allocation_error)?;
        if acc.ext_filters.len() > MAX_EXT_FILTERS {
            return Err(compile_error("too many extension filters"));
        }

        // Compile each weighted RRF branch cleanly, inheriting top-level extension & path filters.
        let mut compiled_branches = GuardedVec::new_in(alloc);
        for QueryBranch { terms, expr, lang, weight } in parsed.branches.into_iter() {
            let mut b_compiled = Self::from_parsed(
                Some(terms.as_str()),
                ParsedQuery::single(expr, hints, alloc),
                case_sensitive,
                acc.ext_filters.as_slice(),
                alloc,
            )?;
            // Propagate top-level path/kind/size/mtime/depth filters onto every branch.
            for pf in acc.path_filters.iter() {
                let mut copy = OwnString::new_in(alloc);
                copy.try_push_str(pf.as_str()).map_err(allocation_error)?;
                b_compiled.legacy.path_filters.try_push(copy).map_err(|err| allocation_error(err.why))?;
            }
            if b_compiled.required_kinds_mask == 0 {
                b_compiled.required_kinds_mask = acc.required_kinds_mask;
            }
            if b_compiled.size_filter.is_none() {
                b_compiled.size_filter = acc.size_filter;
            }
            if b_compiled.mtime_filter.is_none() {
                b_compiled.mtime_filter = acc.mtime_filter;
            }
            if b_compiled.depth_filter.is_none() {
                b_compiled.depth_filter = acc.depth_filter;
            }
            compiled_branches.try_push(CompiledBranch {
                terms,
                lang,
                weight,
                compiled: b_compiled,
            }).map_err(|err| allocation_error(err.why))?;
        }

        // If ALL terms were stopwords, un-mark them so literal stopword searches work!
        if !acc.terms.iter().any(|t| !t.is_stopword) {
            for t in acc.terms.iter_mut() {
                t.is_stopword = false;
            }
        }

        let filter_only = acc.terms.is_empty()
            && (!acc.ext_filters.is_empty()
                || !acc.path_filters.is_empty()
                || acc.type_filter != TypeFilter::Any);
        let has_termless_branch = expr_satisfiable_without_positive_terms(&expr);
        let strict_boolean = force_strict || acc.requires_strict_eval || filter_only;
        let allows_termless_match = acc.has_metadata_or_range_filter
            || acc.similar_target.is_some()
            || filter_only
            || has_termless_branch;

        let legacy = Query {
            raw,
            terms: acc.terms,
            clause_count: acc.clause_count,
            phrases: acc.phrases,
            excludes: acc.excludes,
            ext_filters: acc.ext_filters,
            path_filters: acc.path_filters,
            type_filter: acc.type_filter,
            inline_max_depth: acc.inline_max_depth,
            case_sensitive,
            hints,
        };

        Ok(Self {
            display_query,
            expr,
            hints,
            positive,
            legacy,
            branches: compiled_branches,
            rrf_k,
            strict_boolean,
            needs_code_symbols: acc.needs_code_symbols,
            needs_pdf: acc.needs_pdf,
            needs_video_meta: acc.needs_video_meta,
            needs_image_meta: acc.needs_image_meta,
            needs_subtitles: acc.needs_subtitles,
            similar_target: acc.similar_target,
            required_kinds_mask: acc.required_kinds_mask,
            size_filter: acc.size_filter,
            mtime_filter: acc.mtime_filter,
            depth_filter: acc.depth_filter,
            lang_filters: acc.lang_filters,
            allows_termless_match,
            has_termless_branch,
        })
    }

    /// True if the query has no terms AND no filters/predicates/branches.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.legacy.is_empty()
            && self.branches.is_empty()
            && !self.allows_termless_match
            && !self.strict_boolean
    }

    /// Collects all unique order-independent Navboost query signatures (main query + any RRF branches).
    pub fn try_query_signatures(
        &self,
        alloc: SharedAlloc<'a>,
    ) -> Result<GuardedVec<'a, u64>, AllocFailure> {
        let mut sigs = GuardedVec::new_in(alloc);
        let main_sig = query_signature(self.display_query.as_str());
        if main_sig != 0 {
            sigs.try_push(main_sig).map_err(|err| err.why)?;
        }
        let raw_sig = query_signature(self.legacy.raw.as_str());
        if raw_sig != 0 && !sigs.as_slice().contains(&raw_sig) {
            sigs.try_push(raw_sig).map_err(|err| err.why)?;
        }
        for b in self.branches.iter() {
            let bsig = query_signature(b.terms.as_str());
            if bsig != 0 && !sigs.as_slice().contains(&bsig) {
                sigs.try_push(bsig).map_err(|err| err.why)?;
            }
        }
        Ok(sigs)
    }

    /// Fast zero-I/O metadata precheck (size, mtime, depth, kind, lang) before reading any file!
    #[inline]
    pub fn passes_fast_meta(
        &self,
        is_dir: bool,
        rel_path: &str,
        _basename: &str,
        ext: Option<&str>,
        depth: u32,
        file_size: u64,
        mtime_secs: u64,
        now_secs: u64,
        file_class: FileClass,
    ) -> bool {
        if let Some(df) = self.depth_filter {
            if !df.matches(depth) {
                return false;
            }
        }
        if !is_dir {
            if let Some(sf) = self.size_filter {
                if !sf.matches(file_size) {
                    return false;
                }
            }
            if let Some(mf) = self.mtime_filter {
                if mtime_secs == 0 || !mf.matches_timestamp(mtime_secs, now_secs) {
                    return false;
                }
            }
        }
        if self.required_kinds_mask != 0 {
            if !matches_any_kind_bit(self.required_kinds_mask, is_dir, ext, file_class) {
                return false;
            }
        }
        if !self.lang_filters.is_empty() {
            if is_dir || !self.lang_filters.iter().any(|l| matches_lang(l.as_str(), ext)) {
                return false;
            }
        }
        if !is_dir && !self.legacy.matches_ext_filter(ext) {
            return false;
        }
        if !self.legacy.matches_path_filters(rel_path) {
            return false;
        }
        true
    }

    /// Formats a crisp human- and LLM-readable `--explain` plan for this compiled query.
    pub fn try_format_explain(
        &self,
        alloc: SharedAlloc<'a>,
    ) -> Result<OwnString<SharedAlloc<'a>>, RenderError<'a>> {
        let mut out = Output(OwnString::new_in(alloc));
        out.write_str("AST:        ")?;
        out.write_with(|sink| write_explain_ast(&self.expr, sink))?;
        writeln!(out)?;
        if !self.branches.is_empty() {
            writeln!(
                out,
                "Mode:       multi-branch-rrf (k={:.0}, {} branches)",
                self.rrf_k,
                self.branches.len()
            )?;
            for (bi, b) in self.branches.iter().enumerate() {
                let lang = b.lang.as_ref().map(|l| l.as_str()).unwrap_or("any");
                writeln!(
                    out,
                    "Branch #{}:  [lang={} weight={:.2}] {}",
                    bi + 1,
                    lang,
                    b.weight,
                    b.terms.as_str()
                )?;
            }
        } else {
            writeln!(
                out,
                "Mode:       {}",
                if self.strict_boolean { "strict-boolean (eval_bool_expr)" } else { "google-quorum (BM25F)" }
            )?;
        }

        write!(out, "Literals:   ")?;
        if self.positive.literals.is_empty() {
            writeln!(out, "(none)")?;
        } else {
            for (i, lit) in self.positive.literals.iter().enumerate() {
                if i > 0 {
                    write!(out, ", ")?;
                }
                if let Some(f) = lit.field {
                    write!(out, "{}:", f.as_str())?;
                }
                write!(out, "{}", lit.lower.as_str())?;
                if lit.fuzzy_max_dist > 0 {
                    write!(out, "~{}", lit.fuzzy_max_dist)?;
                }
                if (lit.boost - 1.0).abs() > f32::EPSILON {
                    write!(out, "^{}", lit.boost)?;
                }
                if lit.required {
                    write!(out, " [req]")?;
                }
            }
            writeln!(out)?;
        }

        write!(out, "Trigrams:   {} (", self.positive.trigrams.len())?;
        let show = self.positive.trigrams.len().min(16);
        for (i, tri) in self.positive.trigrams.iter().take(show).enumerate() {
            if i > 0 {
                write!(out, ", ")?;
            }
            if let Ok(s) = core::str::from_utf8(tri) {
                write!(out, "{s:?}")?;
            }
        }
        if self.positive.trigrams.len() > show {
            write!(out, ", +{} more", self.positive.trigrams.len() - show)?;
        }
        writeln!(out, ")")?;

        write!(out, "Filters:    ")?;
        let mut any_f = false;
        let mut push_f = |label: &str, out: &mut Output<'_>| -> Result<(), AllocFailure> {
            if any_f {
                out.write_str(" · ")?;
            }
            out.write_str(label)?;
            any_f = true;
            Ok(())
        };
        if !self.legacy.ext_filters.is_empty() {
            push_f("ext", &mut out)?;
        }
        if !self.legacy.path_filters.is_empty() {
            push_f("path", &mut out)?;
        }
        if !self.lang_filters.is_empty() {
            push_f("lang", &mut out)?;
        }
        if self.required_kinds_mask != 0 {
            push_f("kind", &mut out)?;
        }
        if !self.legacy.excludes.is_empty() {
            push_f("exclude", &mut out)?;
        }
        if self.size_filter.is_some() {
            push_f("size", &mut out)?;
        }
        if self.mtime_filter.is_some() {
            push_f("mtime", &mut out)?;
        }
        if self.depth_filter.is_some() {
            push_f("depth", &mut out)?;
        }
        if self.needs_code_symbols {
            push_f("code-symbols(bfind-extract)", &mut out)?;
        }
        if self.needs_pdf {
            push_f("pdf(bfind-extract)", &mut out)?;
        }
        if self.needs_video_meta {
            push_f("video-meta(bfind-extract)", &mut out)?;
        }
        if self.needs_image_meta {
            push_f("image-meta(bfind-extract)", &mut out)?;
        }
        if self.needs_subtitles {
            push_f("subtitles(bfind-extract)", &mut out)?;
        }
        if let Some(ref target) = self.similar_target {
            if any_f {
                out.write_str(" · ")?;
            }
            write!(out, "similar:{} (bfind-gpu:cosine_similarity_64)", target.as_str())?;
            any_f = true;
        }
        if !any_f {
            out.write_str("(none)")?;
        }
        writeln!(out)?;
        Ok(out.0)
    }
}

/// Formats a compact human display label for a decoded structured query.
fn format_parsed_display<'a>(
    parsed: &ParsedQuery<'_>,
    alloc: SharedAlloc<'a>,
) -> Result<OwnString<SharedAlloc<'a>>, RenderError<'a>> {
    let mut out = Output(OwnString::new_in(alloc));
    if parsed.branches.is_empty() {
        out.write_with(|sink| write_explain_ast(&parsed.expr, sink))?;
        return Ok(out.0);
    }
    for (i, b) in parsed.branches.iter().enumerate() {
        if i > 0 {
            out.write_str(" | ")?;
        }
        if let Some(ref lang) = b.lang {
            out.write_str(lang.as_str())?;
            out.write_char(':')?;
        }
        out.write_str(b.terms.as_str())?;
    }
    Ok(out.0)
}

/// Detects whether raw human CLI syntax explicitly used boolean/expressive operators.
fn raw_uses_strict_boolean_syntax(input: &str) -> bool {
    if input.contains('(') || input.contains(')') || input.contains('!') || input.contains('~') {
        return true;
    }
    for tok in input.split_ascii_whitespace() {
        if matches!(tok, "AND" | "OR" | "NOT" | "NEAR")
            || tok.starts_with("NEAR/")
            || tok.starts_with("near/")
            || (tok.starts_with('/') && tok.len() >= 3 && (tok.ends_with('/') || tok.ends_with("/i")))
        {
            return true;
        }
    }
    false
}

struct BridgeAcc<'a> {
    case_sensitive: bool,
    terms: GuardedVec<'a, QueryTerm<'a>>,
    clause_count: u16,
    phrases: GuardedVec<'a, OwnString<SharedAlloc<'a>>>,
    excludes: GuardedVec<'a, QueryTerm<'a>>,
    ext_filters: GuardedVec<'a, OwnString<SharedAlloc<'a>>>,
    path_filters: GuardedVec<'a, OwnString<SharedAlloc<'a>>>,
    type_filter: TypeFilter,
    inline_max_depth: Option<u32>,
    requires_strict_eval: bool,
    needs_code_symbols: bool,
    needs_pdf: bool,
    needs_video_meta: bool,
    needs_image_meta: bool,
    needs_subtitles: bool,
    similar_target: Option<OwnString<SharedAlloc<'a>>>,
    required_kinds_mask: u16,
    size_filter: Option<NumRange<u64>>,
    mtime_filter: Option<TimeRange>,
    depth_filter: Option<NumRange<u32>>,
    lang_filters: GuardedVec<'a, OwnString<SharedAlloc<'a>>>,
    has_metadata_or_range_filter: bool,
    alloc: SharedAlloc<'a>,
}

fn push_filter<'a>(
    filters: &mut GuardedVec<'a, OwnString<SharedAlloc<'a>>>,
    text: &str,
    alloc: SharedAlloc<'a>,
) -> Result<(), AllocFailure> {
    let mut filter = OwnString::try_from_str_in(text, alloc)?;
    filter.as_mut_str().make_ascii_lowercase();
    filters.try_push(filter).map_err(|err| err.why)
}

impl<'a> BridgeAcc<'a> {
    fn new(alloc: SharedAlloc<'a>, case_sensitive: bool) -> Self {
        Self {
            case_sensitive,
            terms: GuardedVec::new_in(alloc),
            clause_count: 0,
            phrases: GuardedVec::new_in(alloc),
            excludes: GuardedVec::new_in(alloc),
            ext_filters: GuardedVec::new_in(alloc),
            path_filters: GuardedVec::new_in(alloc),
            type_filter: TypeFilter::Any,
            inline_max_depth: None,
            requires_strict_eval: false,
            needs_code_symbols: false,
            needs_pdf: false,
            needs_video_meta: false,
            needs_image_meta: false,
            needs_subtitles: false,
            similar_target: None,
            required_kinds_mask: 0,
            size_filter: None,
            mtime_filter: None,
            depth_filter: None,
            lang_filters: GuardedVec::new_in(alloc),
            has_metadata_or_range_filter: false,
            alloc,
        }
    }

    fn push_term(
        &mut self,
        raw: &str,
        clause_id: u16,
        boost: f32,
        fuzzy_max_dist: u8,
    ) -> Result<bool, AllocFailure> {
        if self.terms.len() >= MAX_TERMS {
            return Ok(false);
        }
        if let Some(qt) =
            QueryTerm::new_with_boost_and_fuzzy(raw, clause_id, boost, fuzzy_max_dist, self.alloc)?
        {
            self.terms.try_push(qt).map_err(|err| err.why)?;
            return Ok(true);
        }
        Ok(false)
    }

    fn scan_ast(
        &mut self,
        expr: &QueryExpr<'_>,
        field: Option<FieldKind>,
        negated: bool,
        on_top_and: bool,
    ) -> Result<(), AllocFailure> {
        match expr {
            QueryExpr::And(items) => {
                if negated {
                    self.requires_strict_eval = true;
                }
                for item in items.iter() {
                    self.scan_ast(item, field, negated, on_top_and && !negated)?;
                }
            }
            QueryExpr::Or(items) => {
                if negated {
                    self.requires_strict_eval = true;
                }
                // Check if this is a field-scoped OR like `kind:(pdf OR video)` or `ext:(rs OR ts)`.
                if !negated && on_top_and && field == Some(FieldKind::Kind) {
                    let mut mask = 0u16;
                    for item in items.iter() {
                        if let QueryExpr::Term { lower, .. } = item {
                            if let Some(fk) = FileKind::parse(lower.as_str()) {
                                mask |= file_kind_bit(fk);
                                self.mark_kind_needs(fk);
                            }
                        }
                    }
                    if mask != 0 {
                        self.merge_required_kinds(mask);
                        self.has_metadata_or_range_filter = true;
                        self.requires_strict_eval = true;
                        return Ok(());
                    }
                }
                if !negated && on_top_and && field == Some(FieldKind::Ext) {
                    for item in items.iter() {
                        if let QueryExpr::Term { lower, .. } = item {
                            let ext = lower.as_str().trim_start_matches('.');
                            if !ext.is_empty() {
                                push_filter(&mut self.ext_filters, ext, self.alloc)?;
                            }
                        }
                    }
                    return Ok(());
                }
                if !negated && on_top_and && field == Some(FieldKind::Lang) {
                    for item in items.iter() {
                        if let QueryExpr::Term { lower, .. } = item {
                            push_filter(&mut self.lang_filters, lower.as_str(), self.alloc)?;
                        }
                    }
                    self.has_metadata_or_range_filter = true;
                    self.requires_strict_eval = true;
                    return Ok(());
                }

                // Regular OR branches share one `clause_id` so BM25F + trigram index take their union!
                let cid = self.clause_count;
                let mut added_any = false;
                for item in items.iter() {
                    match item {
                        QueryExpr::Term { raw, boost, fuzzy_max_dist, .. } if !negated => {
                            if *fuzzy_max_dist > 0 {
                                self.requires_strict_eval = true;
                            }
                            if self.push_term(raw.as_str(), cid, *boost, *fuzzy_max_dist)? {
                                added_any = true;
                            }
                        }
                        QueryExpr::Term { .. } => self.scan_ast(item, field, negated, false)?,
                        QueryExpr::And(_)
                        | QueryExpr::Or(_)
                        | QueryExpr::Not(_)
                        | QueryExpr::Field { .. }
                        | QueryExpr::Phrase { .. }
                        | QueryExpr::Regex { .. }
                        | QueryExpr::Range(_)
                        | QueryExpr::SimilarTo { .. } => {
                            self.requires_strict_eval = true;
                            self.scan_ast(item, field, negated, false)?;
                        }
                    }
                }
                if added_any {
                    self.clause_count = self.clause_count.saturating_add(1);
                }
            }
            QueryExpr::Not(inner) => {
                if !negated && on_top_and && field.is_none() {
                    if let QueryExpr::Term { raw, fuzzy_max_dist: 0, .. } = inner.as_ref() {
                        if let Some(qt) = QueryTerm::new(raw.as_str(), 0, self.alloc)? {
                            self.excludes.try_push(qt).map_err(|err| err.why)?;
                        }
                        return Ok(());
                    }
                }
                self.requires_strict_eval = true;
                self.scan_ast(inner, field, !negated, false)?;
            }
            QueryExpr::Field { field: f, inner } => {
                match f {
                    FieldKind::Fn
                    | FieldKind::Struct
                    | FieldKind::Enum
                    | FieldKind::Trait
                    | FieldKind::Impl
                    | FieldKind::Sym
                    | FieldKind::Def
                    | FieldKind::Import => {
                        self.needs_code_symbols = true;
                        self.requires_strict_eval = true;
                        self.has_metadata_or_range_filter = true;
                    }
                    FieldKind::Title | FieldKind::Author => {
                        self.needs_pdf = true;
                        self.needs_video_meta = true;
                        self.needs_image_meta = true;
                        self.requires_strict_eval = true;
                        self.has_metadata_or_range_filter = true;
                    }
                    FieldKind::Codec => {
                        self.needs_video_meta = true;
                        self.requires_strict_eval = true;
                        self.has_metadata_or_range_filter = true;
                    }
                    FieldKind::Transcript => {
                        self.needs_subtitles = true;
                        self.needs_video_meta = true;
                        self.requires_strict_eval = true;
                        self.has_metadata_or_range_filter = true;
                    }
                    FieldKind::Lang | FieldKind::Name | FieldKind::Dir => {
                        self.requires_strict_eval = true;
                        self.has_metadata_or_range_filter = true;
                    }
                    FieldKind::Kind => {
                        self.has_metadata_or_range_filter = true;
                    }
                    FieldKind::Ext | FieldKind::Path => {
                        self.has_metadata_or_range_filter = true;
                        if !on_top_and || negated {
                            self.requires_strict_eval = true;
                        }
                    }
                }
                self.scan_ast(inner, Some(*f), negated, on_top_and)?;
            }
            QueryExpr::Term { raw, lower, fuzzy_max_dist, boost, .. } => {
                if negated {
                    return Ok(());
                }
                if *fuzzy_max_dist > 0 {
                    self.requires_strict_eval = true;
                }
                match field {
                    Some(FieldKind::Ext) if on_top_and => {
                        for part in lower.as_str().split(',') {
                            let e = part.trim().trim_start_matches('.');
                            if !e.is_empty() {
                                push_filter(&mut self.ext_filters, e, self.alloc)?;
                            }
                        }
                    }
                    Some(FieldKind::Path | FieldKind::Dir) if on_top_and => {
                        let p = lower.as_str().trim();
                        if !p.is_empty() {
                            push_filter(&mut self.path_filters, p, self.alloc)?;
                        }
                    }
                    Some(FieldKind::Lang) if on_top_and => {
                        let l = lower.as_str().trim();
                        if !l.is_empty() {
                            push_filter(&mut self.lang_filters, l, self.alloc)?;
                        }
                    }
                    Some(FieldKind::Kind) if on_top_and => {
                        if let Some(fk) = FileKind::parse(lower.as_str()) {
                            self.mark_kind_needs(fk);
                            match fk {
                                FileKind::Dir => self.type_filter = TypeFilter::DirsOnly,
                                FileKind::File => self.type_filter = TypeFilter::FilesOnly,
                                FileKind::Code
                                | FileKind::Doc
                                | FileKind::Pdf
                                | FileKind::Video
                                | FileKind::Image
                                | FileKind::Audio
                                | FileKind::Config => {
                                    self.type_filter = TypeFilter::FilesOnly;
                                    self.merge_required_kinds(file_kind_bit(fk));
                                    self.requires_strict_eval = true;
                                }
                            }
                        } else {
                            self.requires_strict_eval = true;
                        }
                    }
                    Some(FieldKind::Codec) => {
                        // Codec names (e.g. `h264`, `hevc`, `vp9`) are metadata, not file text terms.
                        self.requires_strict_eval = true;
                    }
                    None
                    | Some(
                        FieldKind::Name
                        | FieldKind::Dir
                        | FieldKind::Path
                        | FieldKind::Ext
                        | FieldKind::Lang
                        | FieldKind::Kind
                        | FieldKind::Sym
                        | FieldKind::Fn
                        | FieldKind::Struct
                        | FieldKind::Enum
                        | FieldKind::Trait
                        | FieldKind::Impl
                        | FieldKind::Import
                        | FieldKind::Def
                        | FieldKind::Title
                        | FieldKind::Author
                        | FieldKind::Transcript,
                    ) => {
                        // Positive term (free text, code symbol name, name, title, transcript, etc.)
                        // goes into `legacy.terms` so trigram lookup & BM25F score & prune at hardware speed!
                        let cid = self.clause_count;
                        if self.push_term(raw.as_str(), cid, *boost, *fuzzy_max_dist)? {
                            self.clause_count = self.clause_count.saturating_add(1);
                        }
                    }
                }
            }
            QueryExpr::Phrase { raw, raw_lower, max_slop, boost, .. } => {
                if negated {
                    return Ok(());
                }
                let text = if self.case_sensitive { raw } else { raw_lower };
                if *max_slop > 0 {
                    self.requires_strict_eval = true;
                } else if !text.is_empty() {
                    let p = text.try_clone_in(self.alloc)?;
                    self.phrases.try_push(p).map_err(|err| err.why)?;
                }
                for w in text.as_str().split_ascii_whitespace() {
                    for span in TokenIter::new(w.as_bytes()) {
                        if let Ok(tok_str) = core::str::from_utf8(span.slice(w.as_bytes())) {
                            let cid = self.clause_count;
                            if self.push_term(tok_str, cid, *boost, 0)? {
                                self.clause_count = self.clause_count.saturating_add(1);
                            }
                        }
                    }
                }
            }
            QueryExpr::Regex { .. } => {
                self.requires_strict_eval = true;
                self.has_metadata_or_range_filter = true;
            }
            QueryExpr::Range(rf) => {
                self.has_metadata_or_range_filter = true;
                match *rf {
                    RangeFilter::Depth(r) => {
                        if on_top_and && !negated {
                            self.depth_filter = Some(r);
                            if let Some(max_d) = r.max {
                                self.inline_max_depth =
                                    Some(if r.max_inclusive { max_d } else { max_d.saturating_sub(1) });
                            }
                            if r.min.is_some() {
                                self.requires_strict_eval = true;
                            }
                        } else {
                            self.requires_strict_eval = true;
                        }
                    }
                    RangeFilter::Size(r) => {
                        self.requires_strict_eval = true;
                        if on_top_and && !negated {
                            self.size_filter = Some(r);
                        }
                    }
                    RangeFilter::Mtime(t) => {
                        self.requires_strict_eval = true;
                        if on_top_and && !negated {
                            self.mtime_filter = Some(t);
                        }
                    }
                    RangeFilter::Duration(_) => {
                        self.needs_video_meta = true;
                        self.requires_strict_eval = true;
                    }
                    RangeFilter::Resolution(_) | RangeFilter::Width(_) | RangeFilter::Height(_) => {
                        self.needs_video_meta = true;
                        self.needs_image_meta = true;
                        self.requires_strict_eval = true;
                    }
                    RangeFilter::Pages(_) => {
                        self.needs_pdf = true;
                        self.requires_strict_eval = true;
                    }
                }
            }
            QueryExpr::SimilarTo { path } => {
                self.needs_image_meta = true;
                self.has_metadata_or_range_filter = true;
                let mut s = OwnString::new_in(self.alloc);
                s.try_push_str(path.as_str())?;
                self.similar_target = Some(s);
            }
        }
        Ok(())
    }

    fn mark_kind_needs(&mut self, fk: FileKind) {
        match fk {
            FileKind::Pdf => self.needs_pdf = true,
            FileKind::Video => {
                self.needs_video_meta = true;
                self.needs_subtitles = true;
            }
            FileKind::Image => self.needs_image_meta = true,
            FileKind::Code
            | FileKind::Doc
            | FileKind::Audio
            | FileKind::Config
            | FileKind::Dir
            | FileKind::File => {}
        }
    }

    fn merge_required_kinds(&mut self, mask: u16) {
        if self.required_kinds_mask == 0 {
            self.required_kinds_mask = mask;
        } else {
            self.required_kinds_mask &= mask;
        }
    }
}

// ============================================================================
// FileKind & Language Classification Helpers
// ============================================================================

#[inline]
pub const fn file_kind_bit(k: FileKind) -> u16 {
    match k {
        FileKind::Code => 1 << 0,
        FileKind::Doc => 1 << 1,
        FileKind::Pdf => 1 << 2,
        FileKind::Video => 1 << 3,
        FileKind::Image => 1 << 4,
        FileKind::Audio => 1 << 5,
        FileKind::Config => 1 << 6,
        FileKind::Dir => 1 << 7,
        FileKind::File => 1 << 8,
    }
}

#[inline]
pub fn is_pdf_ext(ext: Option<&str>) -> bool {
    ext.is_some_and(|e| eq_ignore_ascii_case(e.as_bytes(), b"pdf"))
}

#[inline]
pub fn is_video_ext(ext: Option<&str>) -> bool {
    let Some(e) = ext else { return false };
    let b = e.as_bytes();
    eq_ignore_ascii_case(b, b"mp4")
        || eq_ignore_ascii_case(b, b"mov")
        || eq_ignore_ascii_case(b, b"m4v")
        || eq_ignore_ascii_case(b, b"webm")
        || eq_ignore_ascii_case(b, b"mkv")
        || eq_ignore_ascii_case(b, b"avi")
}

#[inline]
pub fn is_image_ext(ext: Option<&str>) -> bool {
    let Some(e) = ext else { return false };
    let b = e.as_bytes();
    eq_ignore_ascii_case(b, b"png")
        || eq_ignore_ascii_case(b, b"jpg")
        || eq_ignore_ascii_case(b, b"jpeg")
        || eq_ignore_ascii_case(b, b"webp")
        || eq_ignore_ascii_case(b, b"gif")
        || eq_ignore_ascii_case(b, b"bmp")
        || eq_ignore_ascii_case(b, b"tif")
        || eq_ignore_ascii_case(b, b"tiff")
        || eq_ignore_ascii_case(b, b"heic")
        || eq_ignore_ascii_case(b, b"avif")
}

#[inline]
pub fn is_audio_ext(ext: Option<&str>) -> bool {
    let Some(e) = ext else { return false };
    let b = e.as_bytes();
    eq_ignore_ascii_case(b, b"mp3")
        || eq_ignore_ascii_case(b, b"wav")
        || eq_ignore_ascii_case(b, b"flac")
        || eq_ignore_ascii_case(b, b"m4a")
        || eq_ignore_ascii_case(b, b"ogg")
        || eq_ignore_ascii_case(b, b"opus")
        || eq_ignore_ascii_case(b, b"aac")
}

#[inline]
pub fn is_subtitle_ext(ext: Option<&str>) -> bool {
    let Some(e) = ext else { return false };
    let b = e.as_bytes();
    eq_ignore_ascii_case(b, b"srt") || eq_ignore_ascii_case(b, b"vtt")
}

/// Checks if a filesystem entry matches a single [`FileKind`].
#[inline]
pub fn matches_file_kind(kind: FileKind, is_dir: bool, ext: Option<&str>, file_class: FileClass) -> bool {
    match kind {
        FileKind::Dir => is_dir,
        FileKind::File => !is_dir,
        FileKind::Pdf => !is_dir && is_pdf_ext(ext),
        FileKind::Video => !is_dir && is_video_ext(ext),
        FileKind::Image => !is_dir && is_image_ext(ext),
        FileKind::Audio => !is_dir && is_audio_ext(ext),
        FileKind::Code => !is_dir && file_class == FileClass::Code,
        FileKind::Doc => !is_dir && (file_class == FileClass::Doc || is_pdf_ext(ext)),
        FileKind::Config => !is_dir && file_class == FileClass::Config,
    }
}

fn matches_any_kind_bit(mask: u16, is_dir: bool, ext: Option<&str>, file_class: FileClass) -> bool {
    const ALL: [FileKind; 9] = [
        FileKind::Code,
        FileKind::Doc,
        FileKind::Pdf,
        FileKind::Video,
        FileKind::Image,
        FileKind::Audio,
        FileKind::Config,
        FileKind::Dir,
        FileKind::File,
    ];
    for k in ALL {
        if (mask & file_kind_bit(k)) != 0 && matches_file_kind(k, is_dir, ext, file_class) {
            return true;
        }
    }
    false
}

/// Matches a `lang:` filter name (e.g. `rust`, `ts`, `python`, `go`, `cpp`, `shell`, `md`) against `ext`.
pub fn matches_lang(lang: &str, ext: Option<&str>) -> bool {
    let Some(e) = ext else { return false };
    if eq_ignore_ascii_case(lang.as_bytes(), e.as_bytes()) {
        return true;
    }
    let b = lang.as_bytes();
    if eq_ignore_ascii_case(b, b"rust") || eq_ignore_ascii_case(b, b"rs") {
        return CodeLang::from_extension(e) == Some(CodeLang::Rust);
    }
    if eq_ignore_ascii_case(b, b"js")
        || eq_ignore_ascii_case(b, b"javascript")
        || eq_ignore_ascii_case(b, b"ts")
        || eq_ignore_ascii_case(b, b"typescript")
    {
        return CodeLang::from_extension(e) == Some(CodeLang::JsTs);
    }
    if eq_ignore_ascii_case(b, b"py") || eq_ignore_ascii_case(b, b"python") {
        return CodeLang::from_extension(e) == Some(CodeLang::Python);
    }
    if eq_ignore_ascii_case(b, b"go") || eq_ignore_ascii_case(b, b"golang") {
        return CodeLang::from_extension(e) == Some(CodeLang::Go);
    }
    if eq_ignore_ascii_case(b, b"c")
        || eq_ignore_ascii_case(b, b"cpp")
        || eq_ignore_ascii_case(b, b"c++")
        || eq_ignore_ascii_case(b, b"cxx")
    {
        return CodeLang::from_extension(e) == Some(CodeLang::Cpp);
    }
    if eq_ignore_ascii_case(b, b"sh")
        || eq_ignore_ascii_case(b, b"shell")
        || eq_ignore_ascii_case(b, b"bash")
        || eq_ignore_ascii_case(b, b"zsh")
    {
        return CodeLang::from_extension(e) == Some(CodeLang::Shell);
    }
    if eq_ignore_ascii_case(b, b"markdown") || eq_ignore_ascii_case(b, b"md") {
        return eq_ignore_ascii_case(e.as_bytes(), b"md") || eq_ignore_ascii_case(e.as_bytes(), b"mdx");
    }
    false
}

/// Returns true if `expr` contains at least one boolean branch that can be satisfied without
/// matching any positive text literal term (e.g. `foo OR NOT bar`, `NOT bar`, `ext:rs`, `size:>1mb`).
fn expr_satisfiable_without_positive_terms(expr: &QueryExpr<'_>) -> bool {
    match expr {
        QueryExpr::And(items) => {
            !items.is_empty() && items.iter().all(expr_satisfiable_without_positive_terms)
        }
        QueryExpr::Or(items) => items.iter().any(expr_satisfiable_without_positive_terms),
        QueryExpr::Not(_) | QueryExpr::Range(_) | QueryExpr::SimilarTo { .. } => true,
        QueryExpr::Field { field, inner } => match field {
            FieldKind::Ext
            | FieldKind::Path
            | FieldKind::Dir
            | FieldKind::Lang
            | FieldKind::Kind
            | FieldKind::Codec => true,
            FieldKind::Name
            | FieldKind::Sym
            | FieldKind::Fn
            | FieldKind::Struct
            | FieldKind::Enum
            | FieldKind::Trait
            | FieldKind::Impl
            | FieldKind::Import
            | FieldKind::Def
            | FieldKind::Title
            | FieldKind::Author
            | FieldKind::Transcript => expr_satisfiable_without_positive_terms(inner),
        },
        QueryExpr::Term { .. } | QueryExpr::Phrase { .. } | QueryExpr::Regex { .. } => false,
    }
}

// ============================================================================
// Exact Sans-IO Boolean + Field + Range + Symbol + Media Evaluator
// ============================================================================

/// Read-only view of everything known about one candidate entry during exact AST evaluation.
pub struct DocEvalContext<'d, 'a> {
    pub is_dir: bool,
    pub rel_path: &'d str,
    pub basename: &'d str,
    pub parent: &'d str,
    pub ext: Option<&'d str>,
    pub depth: u32,
    pub file_size: u64,
    pub mtime_secs: u64,
    pub now_secs: u64,
    pub file_class: FileClass,
    pub content_bytes: Option<&'d [u8]>,
    pub code_symbols: Option<&'d [CodeSymbol<'a>]>,
    pub pdf: Option<&'d PdfDoc<'a>>,
    pub video: Option<&'d MediaMetadata<'a>>,
    pub image: Option<&'d ImageMetadata<'a>>,
    pub subtitle_text: Option<&'d str>,
    pub case_sensitive: bool,
}

/// Evaluates `compiled.expr` strictly against `ctx` using `bfind_expr::eval_bool_expr`.
pub fn eval_query_on_doc(compiled: &CompiledQuery<'_>, ctx: &DocEvalContext<'_, '_>) -> bool {
    compiled.expr.eval_bool_expr(|leaf| eval_leaf(leaf, ctx))
}

fn eval_leaf(leaf: &LeafPred<'_, '_>, ctx: &DocEvalContext<'_, '_>) -> bool {
    match leaf {
        LeafPred::Term { field, raw, lower, fuzzy_max_dist, .. } => {
            eval_term_leaf(*field, raw, lower, *fuzzy_max_dist, ctx)
        }
        LeafPred::Phrase { field, raw, raw_lower, max_slop, .. } => {
            let text = if ctx.case_sensitive { *raw } else { *raw_lower };
            eval_phrase_leaf(*field, text, *max_slop, ctx)
        }
        LeafPred::Regex { field, pattern, case_insensitive } => {
            eval_regex_leaf(*field, pattern, *case_insensitive, ctx)
        }
        LeafPred::Range(rf) => eval_range_leaf(*rf, ctx),
        LeafPred::SimilarTo { .. } => !ctx.is_dir,
    }
}

fn eval_term_leaf(
    field: Option<FieldKind>,
    raw: &str,
    lower: &str,
    fuzzy_max_dist: u8,
    ctx: &DocEvalContext<'_, '_>,
) -> bool {
    match field {
        None => {
            if match_text_bytes(ctx.rel_path.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive) {
                return true;
            }
            if let Some(bytes) = ctx.content_bytes {
                if match_text_bytes(bytes, raw, lower, fuzzy_max_dist, ctx.case_sensitive) {
                    return true;
                }
            }
            if let Some(sub) = ctx.subtitle_text {
                if match_text_bytes(sub.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive) {
                    return true;
                }
            }
            if let Some(pdf) = ctx.pdf {
                if pdf.title.as_ref().is_some_and(|t| match_text_bytes(t.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive))
                    || pdf.author.as_ref().is_some_and(|a| match_text_bytes(a.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive))
                    || match_text_bytes(pdf.text.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)
                {
                    return true;
                }
            }
            if let Some(v) = ctx.video {
                if v.title.as_ref().is_some_and(|t| match_text_bytes(t.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive))
                    || v.description.as_ref().is_some_and(|d| match_text_bytes(d.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive))
                    || v.comment.as_ref().is_some_and(|c| match_text_bytes(c.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive))
                {
                    return true;
                }
            }
            if let Some(img) = ctx.image {
                for ent in img.text_entries.iter() {
                    if match_text_bytes(ent.text.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive) {
                        return true;
                    }
                }
            }
            false
        }
        Some(FieldKind::Name) => match_text_bytes(ctx.basename.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive),
        Some(FieldKind::Dir) => {
            let hay = if ctx.is_dir { ctx.rel_path } else { ctx.parent };
            match_text_bytes(hay.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)
        }
        Some(FieldKind::Path) => match_text_bytes(ctx.rel_path.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive),
        Some(FieldKind::Ext) => {
            let wanted = lower.trim_start_matches('.');
            ctx.ext.is_some_and(|e| eq_ignore_ascii_case(e.as_bytes(), wanted.as_bytes()))
        }
        Some(FieldKind::Lang) => matches_lang(lower, ctx.ext),
        Some(FieldKind::Kind) => {
            FileKind::parse(lower).is_some_and(|fk| matches_file_kind(fk, ctx.is_dir, ctx.ext, ctx.file_class))
        }
        Some(
            f @ (FieldKind::Sym
            | FieldKind::Fn
            | FieldKind::Struct
            | FieldKind::Enum
            | FieldKind::Trait
            | FieldKind::Impl
            | FieldKind::Import
            | FieldKind::Def),
        ) => {
            let Some(syms) = ctx.code_symbols else {
                return false;
            };
            syms.iter().any(|sym| {
                symbol_matches_field(sym.kind, f)
                    && match_text_bytes(sym.name.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)
            })
        }
        Some(FieldKind::Title) => {
            if let Some(pdf) = ctx.pdf {
                if pdf.title.as_ref().is_some_and(|t| match_text_bytes(t.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)) {
                    return true;
                }
            }
            if let Some(v) = ctx.video {
                if v.title.as_ref().is_some_and(|t| match_text_bytes(t.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)) {
                    return true;
                }
            }
            if let Some(img) = ctx.image {
                if img.text_entries.iter().any(|e| {
                    contains_ignore_ascii_case(e.keyword.as_bytes(), b"title")
                        && match_text_bytes(e.text.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)
                }) {
                    return true;
                }
            }
            false
        }
        Some(FieldKind::Author) => {
            if let Some(pdf) = ctx.pdf {
                if pdf.author.as_ref().is_some_and(|a| match_text_bytes(a.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)) {
                    return true;
                }
            }
            if let Some(v) = ctx.video {
                if v.artist.as_ref().is_some_and(|a| match_text_bytes(a.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)) {
                    return true;
                }
            }
            false
        }
        Some(FieldKind::Codec) => {
            let Some(v) = ctx.video else { return false };
            v.video_codec.is_some_and(|c| contains_ignore_ascii_case(c.as_bytes(), lower.as_bytes()))
                || v.audio_codec.is_some_and(|c| contains_ignore_ascii_case(c.as_bytes(), lower.as_bytes()))
        }
        Some(FieldKind::Transcript) => {
            ctx.subtitle_text.is_some_and(|sub| {
                match_text_bytes(sub.as_bytes(), raw, lower, fuzzy_max_dist, ctx.case_sensitive)
            })
        }
    }
}

fn eval_phrase_leaf(
    field: Option<FieldKind>,
    text: &str,
    max_slop: u16,
    ctx: &DocEvalContext<'_, '_>,
) -> bool {
    let check_hay = |hay: &[u8]| -> bool {
        if max_slop == 0 {
            find_literal(hay, text.as_bytes(), ctx.case_sensitive).is_some()
                || (!ctx.case_sensitive
                    && (find_token_sequence_span(hay, text.as_bytes()).is_some()
                        || phrase_words_within_slop(hay, text, 0, false)))
        } else {
            phrase_words_within_slop(hay, text, usize::from(max_slop), ctx.case_sensitive)
        }
    };
    match field {
        Some(FieldKind::Name) => check_hay(ctx.basename.as_bytes()),
        Some(FieldKind::Path) => check_hay(ctx.rel_path.as_bytes()),
        Some(FieldKind::Transcript) => ctx.subtitle_text.is_some_and(|s| check_hay(s.as_bytes())),
        Some(FieldKind::Title) => {
            ctx.pdf.and_then(|p| p.title.as_ref()).is_some_and(|t| check_hay(t.as_bytes()))
                || ctx.video.and_then(|v| v.title.as_ref()).is_some_and(|t| check_hay(t.as_bytes()))
                || ctx.image.is_some_and(|img| {
                    img.text_entries.iter().any(|e| {
                        contains_ignore_ascii_case(e.keyword.as_bytes(), b"title")
                            && check_hay(e.text.as_bytes())
                    })
                })
        }
        Some(FieldKind::Author) => {
            ctx.pdf.and_then(|p| p.author.as_ref()).is_some_and(|a| check_hay(a.as_bytes()))
                || ctx.video.and_then(|v| v.artist.as_ref()).is_some_and(|a| check_hay(a.as_bytes()))
        }
        None
        | Some(
            FieldKind::Dir
            | FieldKind::Ext
            | FieldKind::Lang
            | FieldKind::Kind
            | FieldKind::Sym
            | FieldKind::Fn
            | FieldKind::Struct
            | FieldKind::Enum
            | FieldKind::Trait
            | FieldKind::Impl
            | FieldKind::Import
            | FieldKind::Def
            | FieldKind::Codec,
        ) => {
            if check_hay(ctx.rel_path.as_bytes()) {
                return true;
            }
            if ctx.content_bytes.is_some_and(check_hay) {
                return true;
            }
            if ctx.subtitle_text.is_some_and(|s| check_hay(s.as_bytes())) {
                return true;
            }
            if ctx.pdf.is_some_and(|p| check_hay(p.text.as_bytes())) {
                return true;
            }
            false
        }
    }
}

fn eval_regex_leaf(
    field: Option<FieldKind>,
    pattern: &str,
    case_insensitive: bool,
    ctx: &DocEvalContext<'_, '_>,
) -> bool {
    let check = |hay: &[u8]| -> bool { regex_matches_any_line(pattern, hay, case_insensitive) };
    match field {
        Some(FieldKind::Name) => check(ctx.basename.as_bytes()),
        Some(FieldKind::Path) => check(ctx.rel_path.as_bytes()),
        Some(FieldKind::Transcript) => ctx.subtitle_text.is_some_and(|s| check(s.as_bytes())),
        Some(FieldKind::Title) => {
            ctx.pdf.and_then(|p| p.title.as_ref()).is_some_and(|t| check(t.as_bytes()))
                || ctx.video.and_then(|v| v.title.as_ref()).is_some_and(|t| check(t.as_bytes()))
        }
        Some(FieldKind::Author) => {
            ctx.pdf.and_then(|p| p.author.as_ref()).is_some_and(|a| check(a.as_bytes()))
                || ctx.video.and_then(|v| v.artist.as_ref()).is_some_and(|a| check(a.as_bytes()))
        }
        None
        | Some(
            FieldKind::Dir
            | FieldKind::Ext
            | FieldKind::Lang
            | FieldKind::Kind
            | FieldKind::Sym
            | FieldKind::Fn
            | FieldKind::Struct
            | FieldKind::Enum
            | FieldKind::Trait
            | FieldKind::Impl
            | FieldKind::Import
            | FieldKind::Def
            | FieldKind::Codec,
        ) => {
            check(ctx.rel_path.as_bytes())
                || ctx.content_bytes.is_some_and(check)
                || ctx.subtitle_text.is_some_and(|s| check(s.as_bytes()))
                || ctx.pdf.is_some_and(|p| check(p.text.as_bytes()))
        }
    }
}

fn eval_range_leaf(rf: RangeFilter, ctx: &DocEvalContext<'_, '_>) -> bool {
    match rf {
        RangeFilter::Size(r) => !ctx.is_dir && r.matches(ctx.file_size),
        RangeFilter::Mtime(t) => ctx.mtime_secs > 0 && t.matches_timestamp(ctx.mtime_secs, ctx.now_secs),
        RangeFilter::Depth(r) => r.matches(ctx.depth),
        RangeFilter::Duration(r) => {
            ctx.video
                .and_then(|v| v.duration_secs)
                .is_some_and(|secs| (0.0..18_446_744_073_709_551_616.0).contains(&secs)
                    && r.matches(crate::whole_units(secs)))
        }
        RangeFilter::Resolution(r) => {
            let h = ctx.video.and_then(|v| v.height).or_else(|| ctx.image.map(|i| i.height));
            h.is_some_and(|v| r.matches(v))
        }
        RangeFilter::Width(r) => {
            let w = ctx.video.and_then(|v| v.width).or_else(|| ctx.image.map(|i| i.width));
            w.is_some_and(|v| r.matches(v))
        }
        RangeFilter::Height(r) => {
            let h = ctx.video.and_then(|v| v.height).or_else(|| ctx.image.map(|i| i.height));
            h.is_some_and(|v| r.matches(v))
        }
        RangeFilter::Pages(r) => ctx.pdf.is_some_and(|p| r.matches(p.page_count)),
    }
}

/// Checks whether `sym_kind` satisfies a code-symbol [`FieldKind`].
#[inline]
pub const fn symbol_matches_field(sym_kind: SymbolKind, field: FieldKind) -> bool {
    match field {
        FieldKind::Fn => matches!(sym_kind, SymbolKind::Fn),
        FieldKind::Struct => matches!(sym_kind, SymbolKind::Struct | SymbolKind::Class),
        FieldKind::Enum => matches!(sym_kind, SymbolKind::Enum),
        FieldKind::Trait => matches!(sym_kind, SymbolKind::Trait | SymbolKind::Interface),
        FieldKind::Impl => matches!(sym_kind, SymbolKind::Impl),
        FieldKind::Import => matches!(sym_kind, SymbolKind::Import),
        FieldKind::Def => !matches!(sym_kind, SymbolKind::Import),
        FieldKind::Sym => true,
        FieldKind::Name
        | FieldKind::Dir
        | FieldKind::Path
        | FieldKind::Ext
        | FieldKind::Lang
        | FieldKind::Kind
        | FieldKind::Title
        | FieldKind::Author
        | FieldKind::Codec
        | FieldKind::Transcript => false,
    }
}

/// Finds up to `max_out` matching [`CodeSymbol`] definitions in `symbols` for `compiled.expr`
/// so callers can emit exact definition line numbers in snippets!
pub fn find_matching_symbols<'s, 'a>(
    compiled: &CompiledQuery<'_>,
    symbols: &'s [CodeSymbol<'a>],
    max_out: usize,
    alloc: SharedAlloc<'a>,
) -> Result<GuardedVec<'a, &'s CodeSymbol<'a>>, AllocFailure> {
    let mut out = GuardedVec::new_in(alloc);
    if max_out == 0 || symbols.is_empty() {
        return Ok(out);
    }
    collect_matching_symbols_from_expr(
        &compiled.expr,
        None,
        false,
        compiled.legacy.case_sensitive,
        symbols,
        max_out,
        &mut out,
    )?;
    Ok(out)
}

fn collect_matching_symbols_from_expr<'s, 'a>(
    expr: &QueryExpr<'_>,
    field: Option<FieldKind>,
    negated: bool,
    case_sensitive: bool,
    symbols: &'s [CodeSymbol<'a>],
    max_out: usize,
    out: &mut GuardedVec<'a, &'s CodeSymbol<'a>>,
) -> Result<(), AllocFailure> {
    if out.len() >= max_out {
        return Ok(());
    }
    match expr {
        QueryExpr::And(items) | QueryExpr::Or(items) => {
            for item in items.iter() {
                collect_matching_symbols_from_expr(item, field, negated, case_sensitive, symbols, max_out, out)?;
            }
        }
        QueryExpr::Not(inner) => {
            collect_matching_symbols_from_expr(inner, field, !negated, case_sensitive, symbols, max_out, out)?;
        }
        QueryExpr::Field { field: f, inner } => {
            collect_matching_symbols_from_expr(inner, Some(*f), negated, case_sensitive, symbols, max_out, out)?;
        }
        QueryExpr::Term { raw, lower, fuzzy_max_dist, .. } if !negated => {
            let Some(f) = field else { return Ok(()) };
            if !matches!(
                f,
                FieldKind::Sym
                    | FieldKind::Fn
                    | FieldKind::Struct
                    | FieldKind::Enum
                    | FieldKind::Trait
                    | FieldKind::Impl
                    | FieldKind::Import
                    | FieldKind::Def
            ) {
                return Ok(());
            }
            for sym in symbols.iter() {
                if out.len() >= max_out {
                    return Ok(());
                }
                if symbol_matches_field(sym.kind, f)
                    && match_text_bytes(
                        sym.name.as_bytes(),
                        raw.as_str(),
                        lower.as_str(),
                        *fuzzy_max_dist,
                        case_sensitive,
                    )
                {
                    if !out.iter().any(|existing| existing.line_no == sym.line_no) {
                        out.try_push(sym).map_err(|err| err.why)?;
                    }
                }
            }
        }
        QueryExpr::Term { .. }
        | QueryExpr::Phrase { .. }
        | QueryExpr::Regex { .. }
        | QueryExpr::Range(_)
        | QueryExpr::SimilarTo { .. } => {}
    }
    Ok(())
}

/// Extracts the exact 1-based line `line_no` from UTF-8/byte source `bytes`, trimmed to `<= 160` bytes.
pub fn extract_source_line<'a>(
    bytes: &[u8],
    line_no: u32,
    alloc: SharedAlloc<'a>,
) -> Result<OwnString<SharedAlloc<'a>>, AllocFailure> {
    let mut out = OwnString::new_in(alloc);
    if line_no == 0 || bytes.is_empty() {
        return Ok(out);
    }
    let Ok(index) = usize::try_from(line_no - 1) else { return Ok(out) };
    let Some(line) = bytes.split(|&b| b == b'\n').nth(index) else { return Ok(out) };
    let Ok(text) = core::str::from_utf8(line) else { return Ok(out) };
    let trimmed = text.trim();
    let limit = if trimmed.len() > 160 { 157 } else { 160 };
    let mut taken = 0usize;
    for ch in trimmed.chars() {
        if taken + ch.len_utf8() > limit {
            out.try_push_str("...")?;
            break;
        }
        out.try_push(ch)?;
        taken += ch.len_utf8();
    }
    Ok(out)
}

// ============================================================================
// Text, Fuzzy (Levenshtein <= 2), Proximity Phrase, and Bounded Regex Matchers
// ============================================================================

fn match_text_bytes(
    haystack: &[u8],
    raw: &str,
    lower: &str,
    fuzzy_max_dist: u8,
    case_sensitive: bool,
) -> bool {
    if lower.is_empty() {
        return true;
    }
    if fuzzy_max_dist == 0 {
        if case_sensitive {
            return find_literal(haystack, raw.as_bytes(), true).is_some();
        }
        if contains_ignore_ascii_case(haystack, lower.as_bytes()) {
            return true;
        }
        if is_compound_identifier(raw.as_bytes())
            && find_token_sequence_span(haystack, raw.as_bytes()).is_some()
        {
            return true;
        }
        return false;
    }
    // Fuzzy match: first check exact substring fast path, then bounded token Levenshtein!
    if contains_ignore_ascii_case(haystack, lower.as_bytes()) {
        return true;
    }
    let needle = lower.as_bytes();
    let max_d = usize::from(fuzzy_max_dist.min(2));
    for span in TokenIter::new(haystack).take(MAX_PROX_WORDS) {
        let tok = span.slice(haystack);
        if tok.len().abs_diff(needle.len()) <= max_d && levenshtein_ascii_ci(tok, needle, max_d) <= max_d {
            return true;
        }
    }
    false
}

/// Bounded Myers/Wagner-Fischer Levenshtein distance (case-insensitive ASCII, early-exits > `max_dist`).
fn levenshtein_ascii_ci(a: &[u8], b: &[u8], max_dist: usize) -> usize {
    let miss = max_dist.saturating_add(1);
    if a.len() > 64 || b.len() > 64 || a.len().abs_diff(b.len()) > max_dist {
        return miss;
    }
    // Keep the preceding row in place, saving the old diagonal before each write.
    let mut row = [0u8; 64];
    for (cell, index) in row.iter_mut().zip(1u8..) {
        *cell = index;
    }
    let mut last = b.len();
    for (&byte, index) in a.iter().zip(1u8..) {
        let mut diagonal = index - 1;
        let mut left = index;
        let mut row_min = index;
        for (cell, &other) in row.iter_mut().zip(b) {
            let cost = u8::from(fold_ascii(byte) != fold_ascii(other));
            left = left.min(*cell).saturating_add(1).min(diagonal.saturating_add(cost));
            diagonal = *cell;
            *cell = left;
            row_min = row_min.min(left);
        }
        if usize::from(row_min) > max_dist {
            return miss;
        }
        last = usize::from(left);
    }
    last
}

/// Checks if all words in `text` appear in `haystack` within `max_slop` intervening words (in order).
fn phrase_words_within_slop(
    haystack: &[u8],
    text: &str,
    max_slop: usize,
    case_sensitive: bool,
) -> bool {
    let mut flat: [&[u8]; 16] = [&[]; 16];
    let mut count = 0;
    for word in text.split_ascii_whitespace() {
        let bytes = word.as_bytes();
        let mut tokens = TokenIter::new(bytes).peekable();
        if tokens.peek().is_none() && !bytes.is_empty() {
            let Some(slot) = flat.get_mut(count) else { return false };
            *slot = bytes;
            count += 1;
        }
        for span in tokens {
            let Some(slot) = flat.get_mut(count) else { return false };
            *slot = span.slice(bytes);
            count += 1;
        }
    }
    let Some(phrase) = flat.get(..count) else { return false };
    match phrase {
        [] => return true,
        [word] => return find_literal(haystack, word, case_sensitive).is_some(),
        [_, _, ..] => {}
    }
    // Carry the old prefix position forward so a token cannot satisfy two words.
    let mut positions = [None; 16];
    for (index, span) in TokenIter::new(haystack).take(MAX_PROX_WORDS).enumerate() {
        let token = span.slice(haystack);
        let mut preceding = None;
        for (i, (&wanted, slot)) in phrase.iter().zip(&mut positions).enumerate() {
            let adjacent = i == 0 || preceding.is_some_and(|prev: usize| {
                index.checked_sub(prev).is_some_and(|distance| distance > 0 && distance - 1 <= max_slop)
            });
            preceding = *slot;
            let equal = if case_sensitive { token == wanted } else { eq_ignore_ascii_case(token, wanted) };
            if adjacent && (equal
                || (wanted.len() >= 3 && find_literal(token, wanted, case_sensitive).is_some()))
            {
                if i + 1 == count {
                    return true;
                }
                *slot = Some(index);
            }
        }
    }
    false
}

/// Byte-oriented regex matcher. Each atom has one active bit for its entire
/// prefix, independent of how many paths reached it. The total pattern size
/// bounds the work per byte, including character classes and alternation.
pub fn regex_matches_any_line(pattern: &str, haystack: &[u8], case_insensitive: bool) -> bool {
    if pattern.len() > MAX_REGEX_BYTES {
        return false;
    }
    let mut states = [RegexState {
        atom: AtomKind::Any,
        optional: false,
        repeat: false,
        active: false,
    }; MAX_REGEX_BYTES];
    let mut pat = pattern.as_bytes();
    let mut classes_exhausted = false;
    loop {
        let anchored = pat.starts_with(b"^");
        pat = pat.strip_prefix(b"^").unwrap_or(pat);
        let mut count = 0;
        // Consume complete atoms so escaped pipes and pipes in []|] stay literal.
        while !pat.is_empty() && !pat.starts_with(b"|") && pat != b"$" && !pat.starts_with(b"$|") {
            let Some((atom, tail)) = parse_regex_atom(pat, &mut classes_exhausted) else { return false };
            let (rest, optional, repeat) = match tail {
                [b'*', rest @ ..] => (rest, true, true),
                [b'+', rest @ ..] => (rest, false, true),
                [b'?', rest @ ..] => (rest, true, false),
                rest => (rest, false, false),
            };
            let Some(slot) = states.get_mut(count) else { return false };
            *slot = RegexState { atom, optional, repeat, active: false };
            count += 1;
            pat = rest;
        }
        let end_anchor = pat.starts_with(b"$");
        pat = pat.strip_prefix(b"$").unwrap_or(pat);
        let Some(branch) = states.get_mut(..count) else { return false };
        for line in haystack.split(|&b| b == b'\n') {
            let mut matched = true;
            for state in branch.iter_mut() {
                matched &= state.optional;
                state.active = matched;
            }
            if matched && (!end_anchor || line.is_empty()) {
                return true;
            }
            let mut start = true;
            for &byte in line {
                // Carry the old diagonal for consumption and the new left
                // neighbor for a zero-length transition over '?' or '*'.
                let mut prev = start;
                start = !anchored;
                matched = start;
                for state in branch.iter_mut() {
                    let consume = prev || (state.repeat && state.active);
                    prev = state.active;
                    matched = (matched && state.optional)
                        || (consume && atom_matches(state.atom, byte, case_insensitive));
                    state.active = matched;
                }
                if matched && !end_anchor {
                    return true;
                }
            }
            if matched {
                return true;
            }
        }
        let Some(next) = pat.strip_prefix(b"|") else { return false };
        pat = next;
    }
}

#[derive(Clone, Copy)]
struct RegexState<'a> {
    atom: AtomKind<'a>,
    optional: bool,
    repeat: bool,
    active: bool,
}

#[test]
fn regex_alternation_respects_class_and_escape_boundaries() {
    assert!(regex_matches_any_line(r"^[]|]+x$|^a\|b$", b"]|x", false));
    assert!(regex_matches_any_line(r"^[]|]+x$|^a\|b$", b"a|b", false));
    assert!(!regex_matches_any_line(r"^[]|]+x$|^a\|b$", b"a", false));
}

#[test]
fn regex_keeps_all_reachable_prefixes_without_backtracking() {
    let pattern = "^a*a*a*a*a*a*a*a*a*a*a*a*a*a*a*a*ab?$";
    assert!(!regex_matches_any_line(pattern, b"aaaaaaaaaaaaaaaaaaaaac", false));
    assert!(regex_matches_any_line(pattern, b"aaaaaaaaaaaaaaaaaaaaac\nAAB", true));
    assert!(!regex_matches_any_line("^a+b?$", b"b", false));
    assert!(regex_matches_any_line(r"\d+\$$", b"a12$", false));
    assert!(regex_matches_any_line("^a?$", b"ab\n\ncd", false));
    let mut late = [b'x'; 60_000];
    if let Some(last) = late.last_mut() {
        *last = b'y';
    }
    assert!(regex_matches_any_line("y$", &late, false));
}

#[test]
fn query_limits_are_checked_before_evaluation() {
    let alloc = blaze_own::Heap::process().shared();
    let deeply_nested = std::format!("{}x{}", "(".repeat(1000), ")".repeat(1000));
    assert!(CompiledQuery::from_cli_str(&deeply_nested, false, &[], alloc).is_err());
    let containers = std::format!("{}0{}", "[".repeat(1000), "]".repeat(1000));
    assert!(CompiledQuery::from_json(&containers, false, &[], alloc).is_err());
    assert!(CompiledQuery::from_tab(&containers, false, &[], alloc).is_err());
    let pattern = std::format!("/{}/", "a".repeat(MAX_REGEX_BYTES + 1));
    assert!(CompiledQuery::from_cli_str(&pattern, false, &[], alloc).is_err());
    let half = "a".repeat(MAX_REGEX_BYTES / 2 + 1);
    let branches = std::format!(r#"{{branches: [{{terms: "/{half}/"}}, {{terms: "/{half}/"}}]}}"#);
    assert!(CompiledQuery::from_tab(&branches, false, &[], alloc).is_err());
    let wide = "x ".repeat(4 * MAX_TERMS + 1);
    assert!(CompiledQuery::from_cli_str(&wide, false, &[], alloc).is_err());
}

#[derive(Clone, Copy)]
enum AtomKind<'a> {
    Any,
    Lit(u8),
    Digit,
    Word,
    Space,
    Class(&'a [u8]),
}

fn parse_regex_atom<'a>(
    pat: &'a [u8],
    classes_exhausted: &mut bool,
) -> Option<(AtomKind<'a>, &'a [u8])> {
    let (&byte, tail) = pat.split_first()?;
    match (byte, tail) {
        (b'.', _) => Some((AtomKind::Any, tail)),
        (b'\\', [escaped, rest @ ..]) => {
            let atom = match *escaped {
                b'd' => AtomKind::Digit,
                b'w' => AtomKind::Word,
                b's' => AtomKind::Space,
                other => AtomKind::Lit(other),
            };
            Some((atom, rest))
        }
        (b'[', _) if !*classes_exhausted => {
            let body = tail.strip_prefix(b"^").unwrap_or(tail);
            let scan = body.strip_prefix(b"]").unwrap_or(body);
            if let Some(end) = scan.iter().position(|&b| b == b']') {
                let rest = scan.get(end..)?.strip_prefix(b"]")?;
                let class = tail.get(..tail.len().checked_sub(rest.len())?.checked_sub(1)?)?;
                return Some((AtomKind::Class(class), rest));
            }
            // The entire remaining suffix has no closing bracket.
            *classes_exhausted = true;
            Some((AtomKind::Lit(byte), tail))
        }
        (other, _) => Some((AtomKind::Lit(other), tail)),
    }
}

fn atom_matches(kind: AtomKind<'_>, ch: u8, ci: bool) -> bool {
    let fold = |b| if ci { fold_ascii(b) } else { b };
    match kind {
        AtomKind::Any => ch != b'\n' && ch != b'\r',
        AtomKind::Lit(b) => fold(ch) == fold(b),
        AtomKind::Digit => ch.is_ascii_digit(),
        AtomKind::Word => ch.is_ascii_alphanumeric() || ch == b'_',
        AtomKind::Space => ch.is_ascii_whitespace(),
        AtomKind::Class(class) => {
            let negated = class.strip_prefix(b"^");
            let mut body = negated.unwrap_or(class);
            let target = fold(ch);
            while let Some((&lo, rest)) = body.split_first() {
                if let [b'-', hi, tail @ ..] = rest {
                    if (fold(lo)..=fold(*hi)).contains(&target) {
                        return negated.is_none();
                    }
                    body = tail;
                } else {
                    if target == fold(lo) {
                        return negated.is_none();
                    }
                    body = rest;
                }
            }
            negated.is_some()
        }
    }
}
