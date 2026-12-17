//! LLM-first strict structured query decoders (`parse_query_tab`, `parse_query_json`, `parse_query_value`).
//!
//! Decodes `blaze-tab` and `blaze-json` payloads over [`blaze_data::Value`] with strict field
//! checking (`Cursor::fields` refuses unknown keys with exact dotted path + typo hints) into
//! the exact same [`QueryExpr`] AST and [`QueryHints`] used by the human parser.

use core::alloc::Allocator;

use blaze_data::{Cursor, Kind, Shape, ShapeError, Value};
use crate::GuardedVec;
use blaze_own::{AllocFailure, Box as OwnBox, Refused, SharedAlloc, String as OwnString};
use blaze_search::engine::DEFAULT_RRF_K;

use crate::ast::{
    BoostWeights, FieldKind, FileKind, ParsedQuery, QueryBranch, QueryExpr, QueryHints,
};
use crate::error::{ParseError, SchemaError, TabSyntaxError};
use crate::explain::{ExplainError, render_in};
use crate::parser::{
    MAX_EXPR_NODES, MAX_PARSE_DEPTH, MAX_QUERY_BYTES, MAX_QUERY_TOKENS, check_phrase, parse_query_str,
};
use crate::range::{
    RangeFilter, parse_depth_range, parse_dimension_range, parse_duration_range, parse_mtime_range,
    parse_pages_range, parse_resolution_range, parse_size_range,
};

/// Internal error wrapper satisfying `From<ShapeError<A>>` for any cursor allocator `A`.
enum LocalErr<'a, A: Allocator> {
    Shape(ShapeError<A>),
    Schema(SchemaError<'a>),
}

impl<A: Allocator> From<AllocFailure> for LocalErr<'_, A> {
    fn from(source: AllocFailure) -> Self {
        Self::Schema(SchemaError::Allocation(source))
    }
}

impl<A: Allocator, T> From<Refused<T>> for LocalErr<'_, A> {
    fn from(refused: Refused<T>) -> Self {
        Self::from(refused.why)
    }
}

impl<A: Allocator> From<ShapeError<A>> for LocalErr<'_, A> {
    fn from(err: ShapeError<A>) -> Self {
        Self::Shape(err)
    }
}

impl<'a, A: Allocator> LocalErr<'a, A> {
    fn into_schema(self, alloc: SharedAlloc<'a>) -> SchemaError<'a> {
        match self {
            Self::Shape(err) => {
                let path = match OwnString::try_from_str_in(err.path.as_str(), alloc) {
                    Ok(path) => path,
                    Err(source) => return SchemaError::Allocation(source),
                };
                let note = match OwnString::try_from_str_in(err.note.as_str(), alloc) {
                    Ok(note) => note,
                    Err(source) => return SchemaError::Allocation(source),
                };
                SchemaError::Shape(ShapeError { path, shape: err.shape, note })
            }
            Self::Schema(err) => err,
        }
    }
}

/// Parses a `blaze-tab` structured LLM query into [`ParsedQuery`] (`QueryExpr` + `QueryHints`).
pub fn parse_query_tab<'a>(
    bytes: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<ParsedQuery<'a>, SchemaError<'a>> {
    let local = alloc.local();
    let limits = blaze_tab::Limits {
        most_bytes: MAX_QUERY_BYTES,
        most_depth: MAX_PARSE_DEPTH,
        ..blaze_tab::Limits::SHIPPED
    };
    let value = blaze_tab::read(bytes, limits, local).map_err(|err| {
        let path = match OwnString::try_from_str_in(err.path.as_str(), alloc) {
            Ok(path) => path,
            Err(source) => return SchemaError::Allocation(source),
        };
        SchemaError::Tab(TabSyntaxError {
            at: err.at,
            line: err.line,
            col: err.col,
            path,
            what: err.what,
        })
    })?;
    parse_query_value_in(&value, local, alloc)
}

/// Parses a strict RFC 8259 JSON structured LLM query into [`ParsedQuery`] (`QueryExpr` + `QueryHints`).
pub fn parse_query_json<'a>(
    bytes: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<ParsedQuery<'a>, SchemaError<'a>> {
    let limits = blaze_json::Limits {
        most_bytes: MAX_QUERY_BYTES,
        most_depth: MAX_PARSE_DEPTH,
        ..blaze_json::Limits::SHIPPED
    };
    let value = blaze_json::read_in(bytes, limits, alloc)
        .map_err(SchemaError::Json)?;
    parse_query_value_in(&value, alloc, alloc)
}

/// Strictly decodes a `SharedAlloc`-backed [`blaze_data::Value`] map into [`ParsedQuery`].
pub fn parse_query_value<'a>(
    value: &Value<SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
) -> Result<ParsedQuery<'a>, SchemaError<'a>> {
    parse_query_value_in(value, alloc, alloc)
}

/// Strictly decodes a [`blaze_data::Value`] with explicit traversal allocator `val_alloc` into
/// [`ParsedQuery`] allocated in `out_alloc`.
pub fn parse_query_value_in<'a, A: Allocator + Clone>(
    value: &Value<A>,
    val_alloc: A,
    out_alloc: SharedAlloc<'a>,
) -> Result<ParsedQuery<'a>, SchemaError<'a>> {
    let mut bytes = MAX_QUERY_BYTES;
    let mut tokens = MAX_QUERY_TOKENS;
    check_value(value, 0, &mut bytes, &mut tokens)?;
    let root = Cursor::root(value, val_alloc);
    decode_query_cursor(&root, out_alloc).map_err(|err| err.into_schema(out_alloc))
}

// Direct Value callers bypass the wire limits. Check keys too, before producing
// diagnostics or copying field text into branch expressions.
fn check_value<'a, A: Allocator>(
    value: &Value<A>,
    depth: usize,
    bytes: &mut usize,
    tokens: &mut usize,
) -> Result<(), SchemaError<'a>> {
    if depth >= MAX_PARSE_DEPTH && matches!(value, Value::List(_) | Value::Map(_)) {
        return Err(SchemaError::Limit { resource: "schema depth", max: MAX_PARSE_DEPTH });
    }
    *tokens = tokens.checked_sub(1).ok_or(SchemaError::Limit {
        resource: "schema values", max: MAX_QUERY_TOKENS,
    })?;
    let charge = |left: &mut usize, data: &[u8]| {
        *left = left.checked_sub(data.len()).ok_or(SchemaError::Limit {
            resource: "query bytes", max: MAX_QUERY_BYTES,
        })?;
        if data.contains(&0) {
            return Err(SchemaError::Nul);
        }
        Ok(())
    };
    match value {
        Value::Text(s) => charge(bytes, s.as_bytes())?,
        Value::Bytes(b) => charge(bytes, b.as_slice())?,
        Value::List(items) => {
            for item in items.iter() {
                check_value(item, depth + 1, bytes, tokens)?;
            }
        }
        Value::Map(map) => {
            for (key, item) in map.iter() {
                charge(bytes, key.as_bytes())?;
                check_value(item, depth + 1, bytes, tokens)?;
            }
        }
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) => {}
    }
    Ok(())
}

fn expr_err<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    error: ParseError,
    alloc: SharedAlloc<'a>,
) -> LocalErr<'a, A> {
    let path = match render_in(alloc, |sink| cursor.at().write_into(sink)) {
        Ok(path) => path,
        Err(ExplainError::Allocation(source)) => return LocalErr::from(source),
        // Preserve the original parse error even when the path itself cannot be formatted.
        Err(ExplainError::Format(_) | ExplainError::Limit(_)) => OwnString::new_in(alloc),
    };
    LocalErr::Schema(SchemaError::Expr { path, error })
}

fn decode_query_cursor<'a, A: Allocator + Clone>(
    root: &Cursor<'_, '_, A>,
    alloc: SharedAlloc<'a>,
) -> Result<ParsedQuery<'a>, LocalErr<'a, A>> {
    let mut clauses = GuardedVec::new_in(alloc);
    let mut branches = GuardedVec::new_in(alloc);
    let mut branch_or_exprs = GuardedVec::new_in(alloc);
    let mut rrf_k = DEFAULT_RRF_K;
    let mut hints = QueryHints::DEFAULT;

    root.fields::<(), LocalErr<'a, A>>(|f| {
        // Optional free-form human query string combined into the AST.
        if let Some(c) = f.cursor_opt("query")? {
            if !c.is_null() {
                let text = c.text()?;
                let expr = parse_query_str(text, alloc).map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(expr)?;
            }
        }

        // Multi-branch cross-language RRF queries:
        // `branches: [{ terms: "instagram story", lang: "en", weight: 1.0 }, { terms: "インスタ ストーリー", lang: "ja", weight: 0.9 }]`
        if let Some(c) = f.cursor_opt("branches")? {
            if !c.is_null() {
                decode_branches(&c, alloc, &mut branches, &mut branch_or_exprs)?;
            }
        }

        // Optional RRF smoothing constant `k` (default: 60.0).
        if let Some(c) = f.cursor_opt("rrf_k")? {
            if !c.is_null() {
                rrf_k = decode_positive_f32(&c)?;
            }
        }

        // Boolean clause arrays: `must`, `should`, `must_not`.
        if let Some(c) = f.cursor_opt("must")? {
            if !c.is_null() {
                decode_expr_list(&c, alloc, |expr| Ok(clauses.try_push(expr)?))?;
            }
        }

        if let Some(c) = f.cursor_opt("should")? {
            if !c.is_null() {
                let mut should_items = GuardedVec::new_in(alloc);
                decode_expr_list(&c, alloc, |expr| Ok(should_items.try_push(expr)?))?;
                if !should_items.is_empty() {
                    clauses.try_push(QueryExpr::try_or(should_items, alloc)?)?;
                }
            }
        }

        if let Some(c) = f.cursor_opt("must_not")? {
            if !c.is_null() {
                decode_expr_list(&c, alloc, |expr| {
                    let inner = OwnBox::try_new_in(expr, alloc)?;
                    clauses.try_push(QueryExpr::Not(inner))?;
                    Ok(())
                })?;
            }
        }

        // Phrases: list of strings (`"instagram story"` or `"instagram story"~5`) or `{ text, slop?, boost? }` maps.
        if let Some(c) = f.cursor_opt("phrases")? {
            if !c.is_null() {
                decode_phrases(&c, alloc, &mut clauses)?;
            }
        }

        // Regexes: string or list of strings (`"/pat/i"` or `"pat"`) or `{ pattern, case_insensitive? }`.
        if let Some(c) = f.cursor_opt("regex")? {
            if !c.is_null() {
                decode_regexes(&c, alloc, &mut clauses)?;
            }
        }

        // Structured field filters (each accepts string or list of strings -> OR within the field).
        const FIELD_KEYS: &[(&str, FieldKind)] = &[
            ("kind", FieldKind::Kind),
            ("ext", FieldKind::Ext),
            ("lang", FieldKind::Lang),
            ("name", FieldKind::Name),
            ("dir", FieldKind::Dir),
            ("path", FieldKind::Path),
            ("sym", FieldKind::Sym),
            ("fn", FieldKind::Fn),
            ("struct", FieldKind::Struct),
            ("enum", FieldKind::Enum),
            ("trait", FieldKind::Trait),
            ("impl", FieldKind::Impl),
            ("import", FieldKind::Import),
            ("def", FieldKind::Def),
            ("title", FieldKind::Title),
            ("author", FieldKind::Author),
            ("codec", FieldKind::Codec),
            ("transcript", FieldKind::Transcript),
        ];

        for &(key, field_kind) in FIELD_KEYS {
            if let Some(c) = f.cursor_opt(key)? {
                if !c.is_null() {
                    if let Some(expr) = decode_field_filter(&c, field_kind, alloc)? {
                        clauses.try_push(expr)?;
                    }
                }
            }
        }

        // Typed range filters.
        if let Some(c) = f.cursor_opt("size")? {
            if !c.is_null() {
                let r = parse_size_range(c.text()?, 0).map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(QueryExpr::Range(RangeFilter::Size(r)))?;
            }
        }

        if let Some(c) = f.cursor_opt("mtime")? {
            if !c.is_null() {
                let r = parse_mtime_range(c.text()?, 0).map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(QueryExpr::Range(RangeFilter::Mtime(r)))?;
            }
        }

        if let Some(c) = f.cursor_opt("depth")? {
            if !c.is_null() {
                let r = parse_depth_range(c.text()?, 0).map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(QueryExpr::Range(RangeFilter::Depth(r)))?;
            }
        }

        if let Some(c) = f.cursor_opt("duration")? {
            if !c.is_null() {
                let r = parse_duration_range(c.text()?, 0).map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(QueryExpr::Range(RangeFilter::Duration(r)))?;
            }
        }

        if let Some(c) = f.cursor_opt("res")? {
            if !c.is_null() {
                let r = parse_resolution_range(c.text()?, 0).map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(QueryExpr::Range(RangeFilter::Resolution(r)))?;
            }
        }

        if let Some(c) = f.cursor_opt("width")? {
            if !c.is_null() {
                let r =
                    parse_dimension_range(c.text()?, 0, "width").map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(QueryExpr::Range(RangeFilter::Width(r)))?;
            }
        }

        if let Some(c) = f.cursor_opt("height")? {
            if !c.is_null() {
                let r = parse_dimension_range(c.text()?, 0, "height")
                    .map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(QueryExpr::Range(RangeFilter::Height(r)))?;
            }
        }

        if let Some(c) = f.cursor_opt("pages")? {
            if !c.is_null() {
                let r = parse_pages_range(c.text()?, 0).map_err(|e| expr_err(&c, e, alloc))?;
                clauses.try_push(QueryExpr::Range(RangeFilter::Pages(r)))?;
            }
        }

        // Similarity query.
        if let Some(c) = f.cursor_opt("similar")? {
            if !c.is_null() {
                let trimmed = c.text()?.trim();
                if trimmed.is_empty() {
                    return Err(expr_err(
                        &c,
                        ParseError::ExpectedFieldValue { offset: 0, field: "similar" },
                        alloc,
                    ));
                }
                clauses.try_push(QueryExpr::SimilarTo { path: OwnString::try_from_str_in(trimmed, alloc)? })?;
            }
        }

        // Ranking boost hints.
        if let Some(c) = f.cursor_opt("boost")? {
            if !c.is_null() {
                hints.boost = decode_boost_weights(&c)?;
            }
        }

        // Case sensitivity hint.
        if let Some(c) = f.cursor_opt("case_sensitive")? {
            if !c.is_null() {
                hints.case_sensitive = c.bool()?;
            }
        }

        Ok(())
    })?;

    // Conjoin every top-level predicate (`must`, `should`, `must_not`, `ext`, `path`, `size`, ...)
    // onto each RRF branch so mandatory exclusions and filters apply identically across all branches.
    if !branches.is_empty() {
        // Charge the entire fan-out before making the first deep copy.
        let mut nodes = if clauses.is_empty() { 0 } else { branches.len() };
        let mut bytes = 0usize;
        for (expr, copies) in branch_or_exprs.iter().map(|expr| (expr, 1usize))
            .chain(clauses.iter().map(|expr| (expr, branches.len())))
        {
            let (n, b) = expr.validated_size().map_err(|e| expr_err(root, e, alloc))?;
            nodes = nodes.saturating_add(n.saturating_mul(copies));
            bytes = bytes.saturating_add(b.saturating_mul(copies));
            if nodes > MAX_EXPR_NODES {
                return Err(LocalErr::Schema(SchemaError::Limit {
                    resource: "branch expression nodes", max: MAX_EXPR_NODES,
                }));
            }
            if bytes > MAX_QUERY_BYTES {
                return Err(LocalErr::Schema(SchemaError::Limit {
                    resource: "branch bytes", max: MAX_QUERY_BYTES,
                }));
            }
        }
    }
    if !branches.is_empty() && !clauses.is_empty() {
        for branch in branches.as_mut_slice().iter_mut() {
            let mut combined = GuardedVec::try_with_capacity_in(1 + clauses.len(), alloc)?;
            let orig = core::mem::replace(&mut branch.expr, QueryExpr::And(GuardedVec::new_in(alloc)));
            combined.try_push(orig)?;
            for clause in clauses.iter() {
                combined.try_push(clause.try_clone_in(alloc).map_err(|e| expr_err(root, e, alloc))?)?;
            }
            branch.expr = QueryExpr::try_and(combined, alloc)?;
            branch.expr.validate().map_err(|e| expr_err(root, e, alloc))?;
        }
    }

    if !branch_or_exprs.is_empty() {
        clauses.try_push(QueryExpr::try_or(branch_or_exprs, alloc)?)?;
    }

    if clauses.is_empty() && branches.is_empty() {
        return Err(LocalErr::Schema(SchemaError::EmptyQuery));
    }

    let expr = QueryExpr::try_and(clauses, alloc)?;
    expr.validate().map_err(|e| expr_err(root, e, alloc))?;
    Ok(ParsedQuery { expr, hints, branches, rrf_k })
}

fn decode_branches<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    alloc: SharedAlloc<'a>,
    out: &mut GuardedVec<'a, QueryBranch<'a>>,
    out_or_exprs: &mut GuardedVec<'a, QueryExpr<'a>>,
) -> Result<(), LocalErr<'a, A>> {
    match cursor.value() {
        Value::Map(_) => {
            let (branch, dup_expr) = decode_single_branch(cursor, alloc)?;
            out.try_push(branch)?;
            out_or_exprs.try_push(dup_expr)?;
            Ok(())
        }
        Value::List(_) => cursor.each(|item| {
            let (branch, dup_expr) = decode_single_branch(&item, alloc)?;
            out.try_push(branch)?;
            out_or_exprs.try_push(dup_expr)?;
            Ok(())
        }),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) | Value::Text(_) => {
            Err(LocalErr::Shape(cursor.expected(Kind::List)))
        }
    }
}

fn decode_single_branch<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    alloc: SharedAlloc<'a>,
) -> Result<(QueryBranch<'a>, QueryExpr<'a>), LocalErr<'a, A>> {
    cursor.fields(|f| {
        let terms_c = f.cursor("terms")?;
        let terms_raw = terms_c.text()?.trim();
        if terms_raw.is_empty() {
            return Err(expr_err(&terms_c, ParseError::EmptyQuery, alloc));
        }
        let expr = parse_query_str(terms_raw, alloc).map_err(|e| expr_err(&terms_c, e, alloc))?;
        let dup_expr = expr.try_clone_in(alloc).map_err(|e| expr_err(&terms_c, e, alloc))?;
        let lang = match f.cursor_opt("lang")? {
            Some(lc) if !lc.is_null() => {
                let l = lc.text()?.trim();
                if l.is_empty() { None } else { Some(OwnString::try_from_str_in(l, alloc)?) }
            }
            None | Some(_) => None,
        };
        let weight = match f.cursor_opt("weight")? {
            Some(wc) if !wc.is_null() => decode_positive_f32(&wc)?,
            None | Some(_) => 1.0,
        };
        Ok((
            QueryBranch { terms: OwnString::try_from_str_in(terms_raw, alloc)?, expr, lang, weight },
            dup_expr,
        ))
    })
}

fn decode_expr_list<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    alloc: SharedAlloc<'a>,
    mut emit: impl FnMut(QueryExpr<'a>) -> Result<(), LocalErr<'a, A>>,
) -> Result<(), LocalErr<'a, A>> {
    match cursor.value() {
        Value::Text(s) => {
            let expr = parse_query_str(s.as_str(), alloc).map_err(|e| expr_err(cursor, e, alloc))?;
            emit(expr)
        }
        Value::List(_) => cursor.each(|item| {
            let text = item.text()?;
            let expr = parse_query_str(text, alloc).map_err(|e| expr_err(&item, e, alloc))?;
            emit(expr)
        }),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) | Value::Map(_) => {
            Err(LocalErr::Shape(cursor.expected(Kind::List)))
        }
    }
}

fn decode_phrases<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    alloc: SharedAlloc<'a>,
    out: &mut GuardedVec<'a, QueryExpr<'a>>,
) -> Result<(), LocalErr<'a, A>> {
    match cursor.value() {
        Value::Text(_) | Value::Map(_) => {
            let expr = decode_single_phrase(cursor, alloc)?;
            out.try_push(expr)?;
            Ok(())
        }
        Value::List(_) => cursor.each(|item| {
            let expr = decode_single_phrase(&item, alloc)?;
            out.try_push(expr)?;
            Ok(())
        }),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) => {
            Err(LocalErr::Shape(cursor.expected(Kind::List)))
        }
    }
}

fn decode_single_phrase<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    alloc: SharedAlloc<'a>,
) -> Result<QueryExpr<'a>, LocalErr<'a, A>> {
    match cursor.value() {
        Value::Text(s) => {
            let trimmed = s.as_str().trim();
            if trimmed.is_empty() {
                return Err(expr_err(cursor, ParseError::EmptyPhrase { offset: 0 }, alloc));
            }
            if trimmed.starts_with('"') {
                return parse_query_str(trimmed, alloc).map_err(|e| expr_err(cursor, e, alloc));
            }
            check_phrase(trimmed, 0).map_err(|e| expr_err(cursor, e, alloc))?;
            Ok(QueryExpr::try_phrase(trimmed, 0, 1.0, alloc)?)
        }
        Value::Map(_) => cursor.fields(|f| {
            let text_c = f.cursor("text")?;
            let text = text_c.text()?;
            if text.trim().is_empty() {
                return Err(expr_err(&text_c, ParseError::EmptyPhrase { offset: 0 }, alloc));
            }
            let slop: u16 = match f.cursor_opt("slop")? {
                Some(sc) if !sc.is_null() => sc.get::<u16>()?,
                None | Some(_) => 0,
            };
            let boost: f32 = match f.cursor_opt("boost")? {
                Some(bc) if !bc.is_null() => decode_positive_f32(&bc)?,
                None | Some(_) => 1.0,
            };
            check_phrase(text, 0).map_err(|e| expr_err(&text_c, e, alloc))?;
            Ok(QueryExpr::try_phrase(text, slop, boost, alloc)?)
        }),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) | Value::List(_) => {
            Err(LocalErr::Shape(cursor.expected(Kind::Text)))
        }
    }
}

fn decode_regexes<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    alloc: SharedAlloc<'a>,
    out: &mut GuardedVec<'a, QueryExpr<'a>>,
) -> Result<(), LocalErr<'a, A>> {
    match cursor.value() {
        Value::Text(_) | Value::Map(_) => {
            let expr = decode_single_regex(cursor, alloc)?;
            out.try_push(expr)?;
            Ok(())
        }
        Value::List(_) => cursor.each(|item| {
            let expr = decode_single_regex(&item, alloc)?;
            out.try_push(expr)?;
            Ok(())
        }),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) => {
            Err(LocalErr::Shape(cursor.expected(Kind::List)))
        }
    }
}

fn decode_single_regex<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    alloc: SharedAlloc<'a>,
) -> Result<QueryExpr<'a>, LocalErr<'a, A>> {
    match cursor.value() {
        Value::Text(s) => {
            let raw = s.as_str();
            if raw.is_empty() {
                return Err(expr_err(cursor, ParseError::EmptyRegex { offset: 0 }, alloc));
            }
            if raw.starts_with('/') {
                return parse_query_str(raw, alloc).map_err(|e| expr_err(cursor, e, alloc));
            }
            Ok(QueryExpr::Regex { pattern: OwnString::try_from_str_in(raw, alloc)?, case_insensitive: false })
        }
        Value::Map(_) => cursor.fields(|f| {
            let pat_c = f.cursor("pattern")?;
            let pat = pat_c.text()?;
            if pat.is_empty() {
                return Err(expr_err(&pat_c, ParseError::EmptyRegex { offset: 0 }, alloc));
            }
            let case_insensitive = match f.cursor_opt("case_insensitive")? {
                Some(ci) if !ci.is_null() => ci.bool()?,
                None | Some(_) => false,
            };
            Ok(QueryExpr::Regex { pattern: OwnString::try_from_str_in(pat, alloc)?, case_insensitive })
        }),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) | Value::List(_) => {
            Err(LocalErr::Shape(cursor.expected(Kind::Text)))
        }
    }
}

fn decode_field_filter<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    field: FieldKind,
    alloc: SharedAlloc<'a>,
) -> Result<Option<QueryExpr<'a>>, LocalErr<'a, A>> {
    let mut alts = GuardedVec::new_in(alloc);

    match cursor.value() {
        Value::Text(_) => {
            let item = decode_field_atom(cursor, field, alloc)?;
            alts.try_push(item)?;
        }
        Value::List(_) => {
            cursor.each::<LocalErr<'a, A>>(|c| {
                let item = decode_field_atom(&c, field, alloc)?;
                alts.try_push(item)?;
                Ok(())
            })?;
        }
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) | Value::Map(_) => {
            return Err(LocalErr::Shape(cursor.expected(Kind::List)))
        }
    }

    if alts.is_empty() {
        return Ok(None);
    }

    let inner = OwnBox::try_new_in(QueryExpr::try_or(alts, alloc)?, alloc)?;
    Ok(Some(QueryExpr::Field { field, inner }))
}

fn decode_field_atom<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
    field: FieldKind,
    alloc: SharedAlloc<'a>,
) -> Result<QueryExpr<'a>, LocalErr<'a, A>> {
    let trimmed = cursor.text()?.trim();
    if trimmed.is_empty() {
        return Err(expr_err(
            cursor,
            ParseError::ExpectedFieldValue { offset: 0, field: field.as_str() },
            alloc,
        ));
    }

    match field {
        FieldKind::Kind => {
            let kind = FileKind::parse(trimmed)
                .ok_or_else(|| expr_err(cursor, ParseError::InvalidFileKind { offset: 0 }, alloc))?;
            Ok(QueryExpr::try_term(kind.as_str(), 0, 1.0, alloc)?)
        }
        FieldKind::Ext => {
            let norm = trimmed.trim_start_matches('.');
            if norm.is_empty() {
                return Err(expr_err(
                    cursor,
                    ParseError::ExpectedFieldValue { offset: 0, field: "ext" },
                    alloc,
                ));
            }
            let mut term = QueryExpr::try_term(norm, 0, 1.0, alloc)?;
            if let QueryExpr::Term { raw, .. } = &mut term {
                raw.as_mut_str().make_ascii_lowercase();
            }
            Ok(term)
        }
        FieldKind::Name | FieldKind::Dir | FieldKind::Path | FieldKind::Lang | FieldKind::Sym
        | FieldKind::Fn | FieldKind::Struct | FieldKind::Enum | FieldKind::Trait | FieldKind::Impl
        | FieldKind::Import | FieldKind::Def | FieldKind::Title | FieldKind::Author
        | FieldKind::Codec | FieldKind::Transcript => {
            if trimmed.starts_with('/') || trimmed.starts_with('"') || trimmed.starts_with('~') {
                parse_query_str(trimmed, alloc).map_err(|e| expr_err(cursor, e, alloc))
            } else {
                Ok(QueryExpr::try_term(trimmed, 0, 1.0, alloc)?)
            }
        }
    }
}

fn decode_boost_weights<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
) -> Result<BoostWeights, LocalErr<'a, A>> {
    let mut weights = BoostWeights::DEFAULT;
    cursor.fields::<(), LocalErr<'a, A>>(|f| {
        if let Some(c) = f.cursor_opt("name")? {
            weights.name = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("dir")? {
            weights.dir = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("path")? {
            weights.path = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("ext")? {
            weights.ext = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("sym")? {
            weights.sym = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("fn")? {
            weights.fn_sym = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("def")? {
            weights.def = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("content")? {
            weights.content = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("title")? {
            weights.title = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("transcript")? {
            weights.transcript = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("phrase")? {
            weights.phrase = decode_positive_f32(&c)?;
        }
        if let Some(c) = f.cursor_opt("recency")? {
            weights.recency = decode_positive_f32(&c)?;
        }
        Ok(())
    })?;
    Ok(weights)
}

fn decode_positive_f32<'a, A: Allocator + Clone>(
    cursor: &Cursor<'_, '_, A>,
) -> Result<f32, LocalErr<'a, A>> {
    positive_f32(cursor.f64_or_int()?).ok_or_else(|| {
        LocalErr::Shape(cursor.error(Shape::OutOfRange { ty: "positive finite f32" }))
    })
}

/// Round to nearest, ties to even, including subnormals at the bottom of the range.
fn positive_f32(value: f64) -> Option<f32> {
    let bits = value.to_bits();
    let exponent = u32::try_from(bits >> 52).ok()?;
    // Biased exponents for 2^-150 (half the least subnormal) through 2^127.
    // The sign bit also excludes negative inputs here.
    if !(873..=1150).contains(&exponent) {
        return None;
    }
    let significand = (bits & ((1 << 52) - 1)) | (1 << 52);
    let shift = 29 + 897_u32.saturating_sub(exponent);
    let half = 1_u64 << (shift - 1);
    let odd = (significand >> shift) & 1;
    let rounded = (significand + (half - 1) + odd) >> shift;
    let base = exponent.saturating_sub(897) << 23;
    let f = f32::from_bits(base + u32::try_from(rounded).ok()?);
    (f.is_finite() && f > 0.0).then_some(f)
}
