//! `format_args!` (and `format_args_nl!`, `const_format_args!`) as one node with its template
//! parsed, as rustc's `rustc_builtin_macros::format` makes `ast::FormatArgs`: the template's
//! pieces, the written arguments (each parsed as an expression by the same parser and lowered
//! by the same machine, in place), and the arguments the template captures (`{x}`, `{:w$}`),
//! each a path expression resolved here when it names a local.
//!
//! What stays for the checker: unused arguments, an index past the arguments, and the
//! format specs' meaning (kept as ranges).

use blaze_hash::cap::Map;
use blaze_lex::SkipOptions;
use blaze_own::{Alloc, cap};
use blaze_surface::Range;
use parser::{LexedStr, OutlineStep, PrefixEntryPoint, Step, SyntaxKind};

use crate::body::form::{
    BodyRange, DiagKind, Expr, ExprId, FmtArg, FmtPiece, FormatArgs, List, Name, Node, PathRef,
    SegKind, Segment, Why,
};
use crate::body::lit;
use crate::body::machine::{Machine, V, idx};
use crate::body::mark_site::offset_in;
use crate::scratch::{Guarded, guard, string, vector};

/// A template literal's VALUE, the string a format string is (the Reference, "String
/// literals": a non-raw literal's escapes applied, a raw literal's value its text), with the
/// source span of each value byte. rustc parses the value
/// (rustc_builtin_macros format.rs, `rustc_parse_format::Parser`) and maps it back to the
/// snippet only for spans. So `\u{e9}` is one char, and `\x7b` is a brace.
pub(crate) struct TemplateValue<'a> {
    value: Guarded<'a, cap::String>,
    /// Each decoded byte maps to its character's source span, followed by an empty EOF span.
    src: Guarded<'a, cap::Vec<(u32, u32)>>,
    /// The first escape the literal's rules refuse, by its range in the contents (its value
    /// is left out of `value`).
    pub(crate) bad: Option<core::ops::Range<usize>>,
}

impl TemplateValue<'_> {
    pub(super) fn text(&self) -> &str {
        self.value.as_str()
    }

    pub(super) fn source_offset(&self, k: usize) -> u32 {
        let src = &self.src;
        src.get(k).or_else(|| src.last()).map_or(0, |span| span.0)
    }

    /// A continuation can separate the last included character from the next one.
    pub(super) fn source_end(&self, k: usize) -> u32 {
        let Some(last) = k.checked_sub(1) else { return 0 };
        let src = &self.src;
        src.get(last).or_else(|| src.last()).map_or(0, |span| span.1)
    }
}

/// [`TemplateValue`] of a string literal's `contents` (between its quotes); `raw` for
/// `r".."` and `r#".."#`.
pub(crate) fn template_value<'a>(contents: &str, raw: bool, alloc: blaze_own::Alloc<'a>) -> TemplateValue<'a> {
    let mut value = string(alloc);
    let mut src = vector::<(u32, u32)>(alloc);
    if u32::try_from(contents.len()).is_err() {
        with alloc = alloc { src.push((0, 0)) };
        return TemplateValue { value, src, bad: Some(0..contents.len()) };
    }
    let mut bad = None;
    let mut each = |r: core::ops::Range<usize>, c: Result<char, parser::unescape::EscapeError>| match c {
        Ok(c) => {
            with alloc = alloc {
                let span = (idx(r.start), idx(r.end));
                for _ in 0..c.len_utf8() {
                    src.push(span);
                }
                value.push(c);
            }
        }
        Err(e) if e.is_fatal() && bad.is_none() => bad = Some(r),
        // A warning (a skipped line's whitespace) has no value; a second refusal adds nothing.
        Err(_) => {}
    };
    if raw {
        parser::unescape::check_raw_str(contents, &mut each);
    } else {
        parser::unescape::unescape_str(contents, &mut each);
    }
    let end = idx(contents.len());
    with alloc = alloc { src.push((end, end)) };
    TemplateValue { value, src, bad }
}

/// The first token at or after `from` that is not trivia, in `lexed`.
fn non_trivia(lexed: &LexedStr<'_>, from: usize) -> Option<usize> {
    (from..lexed.len()).find(|&i| !lexed.kind(i).is_trivia() && lexed.kind(i) != SyntaxKind::EOF)
}

/// Scan only to this interpolation's end. Comments and literals are single lexer
/// tokens. After a format colon, fill characters obey string rules again.
fn interpolation(text: &str, start: usize, options: SkipOptions) -> Option<(Option<usize>, usize)> {
    use blaze_lex::TokenKind as K;

    let mut pos = start;
    let mut braces = 0usize;
    let mut groups = 0usize;
    let mut label = false;
    let mut joint = false;
    while pos < text.len() {
        let at = pos;
        let rest = text.get(at..)?;
        if let Some(literal) = crate::opaque::scan_nested(rest, options) {
            if literal.error.is_some() {
                return None;
            }
            if literal.len == 0 { return None; }
            pos = pos.checked_add(literal.len)?;
            label = false;
            joint = false;
            continue;
        }
        let token = crate::opaque::token(rest, options)?;
        if token.len == 0 { return None; }
        pos = pos.checked_add(usize::try_from(token.len).ok()?)?;
        let kind = token.kind;
        if kind == K::OpenBrace {
            braces += 1;
        } else if kind == K::CloseBrace {
            if braces == 0 {
                return Some((None, at));
            }
            braces -= 1;
        } else if matches!(kind, K::OpenBracket | K::OpenParen) {
            groups += 1;
        } else if matches!(kind, K::CloseBracket | K::CloseParen) {
            groups = groups.saturating_sub(1);
        } else if kind == K::Colon && braces == 0 && groups == 0 && !label && !joint
            && !text.get(pos..)?.starts_with(':')
        {
            while pos < text.len() {
                if text.get(pos..)?.starts_with('}') {
                    return Some((Some(at), pos));
                }
                let (_, rest) = spec_char(text.get(pos..)?, true)?;
                pos = text.len() - rest.len();
            }
            return None;
        }
        // Only adjacent punctuation forms :: or ?:, but a label can precede trivia.
        joint = matches!(kind, K::Colon | K::Question);
        if !matches!(kind, K::Whitespace | K::LineComment { .. } | K::BlockComment { .. }) {
            label = matches!(kind, K::Lifetime { .. } | K::RawLifetime);
        }
    }
    None
}

/// How many lexer tokens a parse's steps took.
fn consumed(output: &parser::Output) -> usize {
    let mut n = 0usize;
    for step in output.steps() {
        match step {
            OutlineStep::Step(Step::Token { n_input_tokens, .. }) => n = n.saturating_add(usize::from(n_input_tokens)),
            OutlineStep::Step(Step::FloatSplit { .. }) => n = n.saturating_add(1),
            OutlineStep::Lazy { n_input_tokens, .. } => n = n.saturating_add(usize::try_from(n_input_tokens).unwrap_or(usize::MAX)),
            OutlineStep::Step(Step::Enter { .. } | Step::Exit | Step::Error { .. }) => {}
        }
    }
    n
}

// Both entry points feed parsed expressions back into this machine on the native stack.
const MAX_FORMAT_DEPTH: u32 = 32;

impl Machine<'_, '_, '_, '_> {
    /// Lowers `builtin # format_args(template, args..)`, the form the expander's
    /// `format_args!` gives back once its template is expanded: the same node as
    /// `format_args!(..)`. Its template and arguments are already lowered (`template` the
    /// first expression, `args` the [`FmtArg`] rows of its `name = expr` arguments), so an
    /// argument keeps its words' hygiene and `$crate`; only the template's text is read.
    pub(crate) fn builtin_format_args(
        &mut self,
        template: Option<(ExprId, Range)>,
        args: &[(Node, Range)],
        r: Range,
    ) -> Result<ExprId, Why> {
        let Some((t, tr)) = template else { return Err(Why::NonStringTemplate) };
        let index = crate::wide(t.0);
        let node = *self.out.buffers.0.exprs.get(index).ok_or(Why::NonStringTemplate)?;
        if !matches!(Expr::decode(node), Ok(Expr::Lit(_))) {
            return Err(Why::NonStringTemplate);
        }
        let Some((cs, ce, raw)) = lit::str_contents(tr.get(self.text()).ok_or(Why::NonStringTemplate)?) else { return Err(Why::NonStringTemplate) };
        let template = Range::new(tr.start + idx(cs), tr.start + idx(ce));
        with alloc = self.scratch_allocator() { self.format_args_of(template, raw, args, r) }
    }

    /// Lowers `format_args!(input)` (`input` the token tree's range, delimiters included).
    /// `Err` names why it is no builtin form: its template is not a string literal.
    pub(crate) fn format_args(&mut self, newline: bool, input: Range, r: Range) -> Result<ExprId, Why> {
        if self.format_depth() >= MAX_FORMAT_DEPTH {
            return Err(Why::TooDeep);
        }
        with alloc = self.scratch_allocator() { self.format_args_in(newline, input, r) }
    }

    /// The container owns only values produced by this expression. Closing it
    /// discards that suffix, so no value is searched again by later arguments.
    fn feed_format_expr(
        &mut self,
        lexed: &LexedStr<'_>,
        output: &parser::Output,
        start: u32,
    ) -> Option<(ExprId, Range)> {
        let base = self.open_container();
        crate::body::feed::feed(self, lexed, output, start);
        let expr = self.vals.0.get(base..).and_then(|vals| vals.iter().rev().find(|v| v.v == V::Expr)).map(|v| (ExprId(v.id), v.range));
        self.close_container(base);
        expr
    }

    fn format_args_in(&mut self, newline: bool, input: Range, r: Range) -> Result<ExprId, Why> using alloc: Alloc<'_> {
        let pe = crate::body::parser_edition(self.edition);
        let start = input.start.checked_add(1).ok_or(Why::NonStringTemplate)?;
        let end = input.end.checked_sub(1).ok_or(Why::NonStringTemplate)?;
        let inner = Range::new(start, end);
        // Parse the same builtin as the expander emits. One lexer pass gives both the
        // grammar's token stream and the source spans used by the feed. Only the grammar
        // decides which commas separate arguments (closures and turbofish can contain commas).
        use parser::SyntaxKind::{BUILTIN_KW, EOF, FORMAT_ARGS_KW, IDENT, L_PAREN, POUND, R_PAREN};
        let lexed = LexedStr::new(pe, inner.get(self.text()).ok_or(Why::NonStringTemplate)?);
        let Some(first) = non_trivia(&lexed, 0) else { return Err(Why::NonStringTemplate) };
        if lexed.kind(first) != SyntaxKind::STRING || lit::str_contents(lexed.text(first)).is_none() {
            return Err(Why::NonStringTemplate);
        }
        if let Some(comma) = non_trivia(&lexed, first + 1) {
            if lexed.kind(comma) != SyntaxKind::COMMA {
                let at = inner.start + idx(lexed.text_start(comma));
                self.diag(DiagKind::Syntax, Range::new(at, inner.end));
                return Err(Why::NonStringTemplate);
            }
        }

        let slots = lexed.len().checked_add(5).ok_or(Why::TooMany)?;
        let padded = slots.checked_add(parser::Tokens::PAD).ok_or(Why::TooMany)?;
        // Trivia contributes to the lexer length but never reaches the parser.
        // Bound the initial reservation and grow only for actual input tokens.
        let mut words = guard(cap::Vec::with_capacity(padded.min(1024)), alloc);
        let mut ranges = guard(cap::Vec::with_capacity(slots.min(1024)), alloc);
        for (kind, contextual) in [(IDENT, BUILTIN_KW), (POUND, EOF), (IDENT, FORMAT_ARGS_KW), (L_PAREN, EOF)] {
            words.push(parser::word(kind, contextual, pe));
            ranges.push(Range::new(r.start, r.start));
        }
        lexed.each_input_token(pe, &mut parser::Joiner::new(), |word, bytes, joins| {
            if joins {
                if let Some(previous) = words.last_mut() {
                    *previous |= parser::JOINT;
                }
            }
            with alloc = alloc {
                words.push(word);
                ranges.push(Range::new(inner.start + idx(bytes.start), inner.start + idx(bytes.end)));
            }
        });
        words.push(parser::word(R_PAREN, EOF, pe));
        ranges.push(Range::new(r.end, r.end));
        words.extend_from_slice(&[parser::Tokens::EOF_WORD; parser::Tokens::PAD]);
        let tokens = parser::Tokens::new(&words, false).with_verification(self.verification());
        let output = PrefixEntryPoint::Expr.parse(tokens);

        let base = self.open_container();
        let item = crate::body::ItemWords { words: &words, ranges: &ranges };
        crate::body::feed::feed_words(self, &output, item, None);
        let expr = self.vals.0.get(base..).and_then(|vals| vals.iter().rev().find(|v| v.v == V::Expr)).map(|v| ExprId(v.id));
        self.close_container(base);
        let expr = expr.ok_or(Why::NonStringTemplate)?;
        if newline {
            let index = crate::wide(expr.0);
            let node = *self.out.buffers.0.exprs.get(index).ok_or(Why::NonStringTemplate)?;
            if let Ok(Expr::FormatArgs { row }) = Expr::decode(node) {
                let index = crate::wide(row.0);
                let slot = self.out.buffers.0.rows.get_mut(index).ok_or(Why::NonStringTemplate)?;
                let Ok(mut format) = FormatArgs::decode(*slot, crate::body::view::Lens::BUILDING) else {
                    return Err(Why::NonStringTemplate);
                };
                format.newline = true;
                *slot = format.encode();
            }
        }
        Ok(expr)
    }

    /// Lowers an expression-interpolated string literal `f"hello {user.name} ({items.len():x})"`
    /// directly into `Expr::FormatArgs` (zero-allocation `core::fmt::Arguments<'_>`).
    ///
    /// Supports `{{`/`}}` literal brace escapes, standard string escapes (`\n`, `\"`, `\\`,
    /// `\u{...}`), arbitrary Rust expressions inside `{...}` (including nested blocks, strings,
    /// `::` paths, `?:`, and `|>`), and optional `:fmt` format specifiers.
    pub(crate) fn f_string_expr(&mut self, tok_range: Range, r: Range) -> ExprId {
        with alloc = self.scratch_allocator() { self.f_string_expr_in(tok_range, r) }
    }

    fn f_string_expr_in(&mut self, tok_range: Range, r: Range) -> ExprId using alloc: Alloc<'_> {
        if self.format_depth() >= MAX_FORMAT_DEPTH {
            self.unhandled(SyntaxKind::F_STRING, tok_range, Why::TooDeep);
            return self.put_expr(Expr::Missing, r);
        }
        let Some(tok_text) = tok_range.get(self.text()) else {
            self.diag(DiagKind::Syntax, tok_range);
            return self.put_expr(Expr::Missing, r);
        };
        if tok_text.len() < 3 || !tok_text.starts_with("f\"") || !tok_text.ends_with('"') {
            self.diag(DiagKind::Syntax, tok_range);
            return self.put_expr(Expr::Missing, r);
        }
        let template = Range::new(tok_range.start + 2, tok_range.end - 1);
        // Copy out of `self.text()` because lowering interpolated expressions may expand macros
        // and append to `self.text()`.
        let mut owned = string(alloc);
        let Some(contents) = template.get(self.text()) else {
            self.diag(DiagKind::Syntax, tok_range);
            return self.put_expr(Expr::Missing, r);
        };
        owned.push_str(contents);
        let pe = crate::body::parser_edition(self.edition);
        let options = crate::skip_options(self.edition);
        let bytes = owned.as_bytes();
        let base = template.start;

        let mut pieces = vector::<(Node, Range)>(alloc);
        let mut args = vector::<(Node, Range)>(alloc);
        let mut captured = vector::<(Node, Range)>(alloc);
        let mut names = guard(Map::<u64, u32>::new(), alloc);
        let mut i = 0usize;
        let mut run = 0usize;
        while let Some(&byte) = bytes.get(i) {
            match byte {
                b'\\' => {
                    if bytes.get(i + 1..i + 3) == Some(b"u{") {
                        // Keep `\u{...}` unicode escapes intact inside literal text.
                        i = match crate::opaque::unicode_end(bytes, i + 3) {
                            Ok(end) => end,
                            Err(end) => {
                                self.diag(DiagKind::Syntax, Range::new(base + idx(i), base + idx(end)));
                                end
                            }
                        };
                    } else {
                        i += if i + 1 < bytes.len() { 2 } else { 1 };
                    }
                }
                b'{' if bytes.get(i + 1) == Some(&b'{') => {
                    i += 2;
                }
                b'}' if bytes.get(i + 1) == Some(&b'}') => {
                    i += 2;
                }
                b'{' => {
                    if run < i {
                        let piece = BodyRange::building(Range::new(base + idx(run), base + idx(i)));
                        pieces.push((FmtPiece::Text(piece).encode(), template));
                    }
                    let Some((colon_pos, close)) = interpolation(owned.as_str(), i + 1, options) else {
                        self.diag(DiagKind::Syntax, Range::new(base + idx(i), template.end));
                        run = bytes.len();
                        break;
                    };
                    let expr_end = colon_pos.unwrap_or(close);
                    let Some(raw_expr) = owned.as_str().get(i + 1..expr_end) else {
                        self.diag(DiagKind::Syntax, template);
                        return self.put_expr(Expr::Missing, r);
                    };
                    let trimmed = raw_expr.trim();
                    let lead = raw_expr.len() - raw_expr.trim_start().len();
                    let es = i + 1 + lead;
                    let ee = es + trimmed.len();
                    let expr_range = Range::new(base + idx(es), base + idx(ee));
                    let expr = if trimmed.is_empty() {
                        self.diag(DiagKind::Syntax, Range::new(base + idx(i), base + idx(close + 1)));
                        self.put_expr(Expr::Missing, expr_range)
                    } else {
                        let sub = LexedStr::new(pe, trimmed);
                        let sub_input = sub.to_input(pe);
                        let output = PrefixEntryPoint::Expr.parse(sub_input.tokens().with_verification(self.verification()));
                        let parsed = self.feed_format_expr(&sub, &output, expr_range.start).map(|(expr, _)| expr);
                        let taken = consumed(&output);
                        let total_non_trivia = (0..sub.len())
                            .filter(|&k| !sub.kind(k).is_trivia() && sub.kind(k) != SyntaxKind::EOF)
                            .count();
                        if taken < total_non_trivia {
                            self.diag(DiagKind::Syntax, expr_range);
                        }
                        parsed.unwrap_or_else(|| {
                            self.diag(DiagKind::Syntax, expr_range);
                            self.put_expr(Expr::Missing, expr_range)
                        })
                    };
                    let spec_range = match colon_pos {
                        Some(c) => {
                            let Some(spec_text) = owned.as_str().get(c + 1..close) else {
                                self.diag(DiagKind::Syntax, template);
                                return self.put_expr(Expr::Missing, r);
                            };
                            if let Some(parsed) = fmt_spec(spec_text) {
                                for count in [parsed.width, parsed.precision].into_iter().flatten() {
                                    if let Count::Name(word) = count {
                                        let Some(ws) = offset_in(owned.as_str(), word) else {
                                            self.diag(DiagKind::Syntax, template);
                                            return self.put_expr(Expr::Missing, r);
                                        };
                                        let we = ws + idx(word.len());
                                        self.fmt_named(&mut names, &mut captured, word, Range::new(base + ws, base + we));
                                    }
                                }
                            }
                            Range::new(base + idx(c + 1), base + idx(close))
                        }
                        None => Range::new(base + idx(close), base + idx(close)),
                    };
                    let arg_index = idx(args.len());
                    args.push((FmtArg { name: None, expr, captured: false }.encode(), expr_range));
                    let piece = FmtPiece::Arg { arg: arg_index, spec: BodyRange::building(spec_range) };
                    pieces.push((piece.encode(), Range::new(base + idx(i), base + idx(close + 1))));
                    i = close + 1;
                    run = i;
                }
                b'}' => {
                    self.diag(DiagKind::Syntax, Range::new(base + idx(i), base + idx(i + 1)));
                    i += 1;
                }
                _ => {
                    i += 1;
                }
            }
        }
        if run < bytes.len() {
            let piece = BodyRange::building(Range::new(base + idx(run), template.end));
            pieces.push((FmtPiece::Text(piece).encode(), template));
        }
        let pieces = self.put_rows_of(&pieces);
        args.extend_from_slice(&captured);
        let args = self.put_rows_of(&args);
        let row = self.put_row(FormatArgs { template: BodyRange::building(template), pieces, args, newline: false }.encode(), r);
        self.put_expr(Expr::FormatArgs { row }, r)
    }

    /// The node of `format_args!` with `template` (its string's contents) and the `written`
    /// arguments: the template's pieces, and the arguments it captures.
    ///
    /// The template is parsed from its VALUE ([`template_value`]), as rustc parses it: the
    /// `{` of an escape `\u{e9}` is no brace, and `\x7b` is one. The pieces keep the record's
    /// ranges in the template's SOURCE (front2 fmt_template.rs unescapes them), through the
    /// value's map back to the source.
    fn format_args_of(&mut self, template: Range, raw: bool, written: &[(Node, Range)], r: Range) -> Result<ExprId, Why> using alloc: Alloc<'_> {
        let tv = template_value(template.get(self.text()).ok_or(Why::NonStringTemplate)?, raw, alloc);
        let base = template.start;
        if let Some(bad) = &tv.bad {
            // The literal's rules refuse the escape (the Reference, "String literals"); its
            // value is not a template to cut.
            self.diag(DiagKind::Syntax, Range::new(base + idx(bad.start), base + idx(bad.end)));
        }
        // The source position of value byte `k`.
        let at = |k: usize| base + tv.source_offset(k);
        // Line continuations between decoded characters belong to neither span.
        let end = |k: usize| base + tv.source_end(k);
        let text = tv.text();
        let bytes = text.as_bytes();
        // The template's pieces, and the arguments it captures.
        let mut pieces = vector::<(Node, Range)>(alloc);
        // Position the written arguments first. The first spelling wins, and new captures
        // append in template order, so the map never determines the order of the rows.
        let mut args = vector::<(Node, Range)>(alloc);
        let mut names = guard(Map::<u64, u32>::new(), alloc);
        for &(node, range) in written {
            let Ok(arg) = FmtArg::decode(node) else { return Err(Why::NonStringTemplate) };
            if let Some(name) = arg.name {
                let index = crate::wide(name.0);
                let hash = *self.out.buffers.0.names.get(index).ok_or(Why::NonStringTemplate)?;
                names.entry(hash).or_insert(idx(args.len()));
            }
            args.push((node, range));
        }
        let mut next = 0u32;
        let mut i = 0usize;
        let mut run = 0usize;
        while let Some(&byte) = bytes.get(i) {
            match byte {
                b'{' if bytes.get(i + 1) == Some(&b'{') => i += 2,
                b'}' if bytes.get(i + 1) == Some(&b'}') => i += 2,
                b'{' => {
                    if run < i {
                        let piece = BodyRange::building(Range::new(at(run), end(i)));
                        pieces.push((FmtPiece::Text(piece).encode(), template));
                    }
                    let Some(close) = bytes.get(i + 1..).ok_or(Why::NonStringTemplate)?.iter().position(|b| *b == b'}').map(|p| i + 1 + p) else {
                        self.diag(DiagKind::Syntax, Range::new(at(i), template.end));
                        run = bytes.len();
                        break;
                    };
                    let inside = text.get(i + 1..close).ok_or(Why::NonStringTemplate)?;
                    let colon = inside.find(':');
                    // The spec by value offsets, and by its source range for the record.
                    let (arg, spec_v) = match colon {
                        Some(c) => (inside.get(..c).ok_or(Why::NonStringTemplate)?, i + 2 + c..close),
                        None => (inside, close..close),
                    };
                    let spec_start = at(spec_v.start);
                    let spec = Range::new(spec_start, end(spec_v.end).max(spec_start));
                    let spec_text = text.get(spec_v.clone()).ok_or(Why::NonStringTemplate)?;
                    // `name$` and `n$` in the spec name arguments; `.*` takes a positional
                    // before the value's own. Parse with `fmt_spec` (one concept, one
                    // home) so zero-pad flags (`:0full$x`), alignment fills (`:0<full$`), and
                    // precision names (`:.prec$`) extract the exact identifier span.
                    if let Some(parsed) = parse_spec(spec_text, false) {
                        for count in [parsed.width, parsed.precision].into_iter().flatten() {
                            match count {
                                Count::Name(word) => {
                                    let start = offset_in(text, word).ok_or(Why::NonStringTemplate)?;
                                    // offset_in measured the byte offset in this very string.
                                    let ws = crate::wide(start);
                                    let we = ws + word.len();
                                    self.fmt_named(&mut names, &mut args, word, Range::new(at(ws), end(we)));
                                }
                                Count::Star => next = next.checked_add(1).ok_or(Why::TooMany)?,
                                Count::Index(_) => {}
                            }
                        }
                    } else {
                        // The checker sees only the spec's source range. A raw
                        // template must never acquire cooked flags there.
                        if raw && fmt_spec(spec_text).is_some() {
                            self.diag(DiagKind::Syntax, spec);
                        }
                        for (d, _) in spec_text.match_indices('$') {
                            let Some(before) = spec_text.get(..d) else { continue };
                            let start = before
                                .char_indices()
                                .rev()
                                .take_while(|(_, c)| c.is_alphanumeric() || *c == '_')
                                .last()
                                .map_or(d, |(s, _)| s);
                            let Some(word) = before.get(start..) else { continue };
                            if word.chars().next().is_some_and(|c| !c.is_ascii_digit()) {
                                let (ws, we) = (spec_v.start + start, spec_v.start + d);
                                self.fmt_named(&mut names, &mut args, word, Range::new(at(ws), end(we)));
                            }
                        }
                        if spec_text.contains(".*") {
                            next = next.checked_add(1).ok_or(Why::TooMany)?;
                        }
                    }
                    let arg_text = arg.trim();
                    let positional = |index: u32| usize::try_from(index).is_ok_and(|n| n < written.len());
                    let index = if arg_text.is_empty() {
                        let current = next;
                        next = next.checked_add(1).ok_or(Why::TooMany)?;
                        if !positional(current) {
                            self.diag(DiagKind::FormatArgMissing, Range::new(at(i), end(close + 1)));
                        }
                        current
                    } else if arg_text.bytes().all(|b| b.is_ascii_digit()) {
                        let Ok(n) = arg_text.parse::<u32>() else { return Err(Why::TooMany) };
                        if !positional(n) {
                            self.diag(DiagKind::FormatArgMissing, Range::new(at(i), end(close + 1)));
                        }
                        n
                    } else {
                        let ws = i + 1 + (arg.len() - arg.trim_start().len());
                        let we = ws + arg_text.len();
                        self.fmt_named(&mut names, &mut args, arg_text, Range::new(at(ws), end(we)))
                    };
                    let piece = FmtPiece::Arg { arg: index, spec: BodyRange::building(spec) };
                    pieces.push((piece.encode(), Range::new(at(i), end(close + 1))));
                    i = close + 1;
                    run = i;
                }
                b'}' => {
                    // rustc: "invalid format string: unmatched `}` found".
                    self.diag(DiagKind::Syntax, Range::new(at(i), end(i + 1)));
                    i += 1;
                }
                _ => i += 1,
            }
        }
        if run < bytes.len() {
            let piece = BodyRange::building(Range::new(at(run), end(bytes.len())));
            pieces.push((FmtPiece::Text(piece).encode(), template));
        }
        let pieces = self.put_rows_of(&pieces);
        let args = self.put_rows_of(&args);
        let row = self.put_row(FormatArgs { template: BodyRange::building(template), pieces, args, newline: false }.encode(), r);
        Ok(self.put_expr(Expr::FormatArgs { row }, r))
    }

    /// The argument `{name}` names at `wr`: a written one by its name, else one captured (made
    /// once per name). Its position among all the arguments.
    ///
    /// `text` is the name in the template's VALUE, and `wr` its source range: they differ only
    /// where an escape spells the name (`{\x61}` is `{a}`).
    fn fmt_named(
        &mut self,
        names: &mut Map<u64, u32>,
        args: &mut cap::Vec<(Node, Range)>,
        text: &str,
        wr: Range,
    ) -> u32 using alloc: Alloc<'_> {
        let spelled = text.strip_prefix("r#").unwrap_or(text);
        let hash = crate::body::form::Name::of(spelled).0;
        if let Some(&at) = names.get(&hash) {
            return at;
        }
        let name = if wr.get(self.text()) == Some(text) { self.name(wr) } else { self.synth_name(spelled, wr) };
        let seg = Segment {
            kind: SegKind::Ident,
            name: Some(name),
            args: List { start: 0, len: 0 },
            has_args: false,
            parenthesized: false,
            return_notation: false,
            ty: None,
            trait_: None,
        };
        let seg = self.put_row(seg.encode(), wr);
        let path = PathRef { segments: List { start: seg.0, len: 1 }, absolute: false, scope: Some(self.scope()), lang: None };
        let path = self.put_path(path, wr);
        let e = self.path_expr(path);
        let e = self.put_expr(e, wr);
        let at = idx(args.len());
        args.push((FmtArg { name: Some(name), expr: e, captured: true }.encode(), wr));
        names.insert(hash, at);
        at
    }
}

/// An argument a format spec's width or precision names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Count<'s> {
    /// `1$`.
    Index(u32),
    /// `w$`.
    Name(&'s str),
    /// `.*`.
    Star,
}

/// The presentation requested by the format type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Presentation {
    Display,
    Debug,
    LowerHex,
    UpperHex,
    Octal,
    Binary,
    LowerExp,
    UpperExp,
    Pointer,
}

/// The presentation and the arguments named by the width and precision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spec<'s> {
    pub presentation: Presentation,
    pub width: Option<Count<'s>>,
    pub precision: Option<Count<'s>>,
}

/// A count at the start of `s`: `n$` or `name$` (an argument), a plain `n` (a number, no
/// argument), or nothing. Returns the count and the rest.
fn count_at(s: &str, escapes: bool) -> (Option<Count<'_>>, &str) {
    let mut rest = s;
    let mut index = Some(0u32);
    while let Some((c @ '0'..='9', after)) = spec_char(rest, escapes) {
        let digit = u32::from(c) - u32::from('0');
        index = index.and_then(|n| n.checked_mul(10)?.checked_add(digit));
        rest = after;
    }
    if rest.len() != s.len() {
        if let (Some(i), Some(('$', after))) = (index, spec_char(rest, escapes)) {
            return (Some(Count::Index(i)), after);
        }
        // Leave an overflowing index's dollar unconsumed so the spec is rejected.
        return (None, rest);
    }
    let end = s.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(s.len());
    let (Some(word), Some(rest)) = (s.get(..end), s.get(end..)) else { return (None, s) };
    if let Some(('$', after)) = spec_char(rest, escapes) {
        if !word.is_empty() {
            return (Some(Count::Name(word)), after);
        }
    }
    // A word with no dollar is the presentation type.
    (None, s)
}

/// The format spec after `:` (the Reference's `std::fmt` grammar: `[[fill]align][sign]['#']
/// ['0'][width]['.' precision][type]`); `None` when it is none.
pub fn fmt_spec(spec: &str) -> Option<Spec<'_>> {
    // A literal backslash can itself be a raw fill. Prefer the value grammar
    // before interpreting source escapes. Count names always borrow the input.
    parse_spec(spec, false).or_else(|| parse_spec(spec, true))
}

fn spec_char(s: &str, escapes: bool) -> Option<(char, &str)> {
    let first = s.chars().next()?;
    if !escapes || first != '\\' {
        return Some((first, s.get(first.len_utf8()..)?));
    }
    let end = if s.starts_with("\\x") {
        4
    } else if s.starts_with("\\u{") {
        s.find('}')? + 1
    } else {
        2
    };
    match parser::unescape::unescape_char(s.get(..end)?) {
        Ok(c) => Some((c, s.get(end..)?)),
        Err(_) => None,
    }
}

fn parse_spec(mut s: &str, escapes: bool) -> Option<Spec<'_>> {
    let align = |c: char| matches!(c, '<' | '^' | '>');
    if let Some((first, rest)) = spec_char(s, escapes) {
        if let Some((_, after)) = spec_char(rest, escapes).filter(|&(c, _)| align(c)) {
            s = after;
        } else if align(first) {
            s = rest;
        }
    }
    if let Some(('+' | '-', rest)) = spec_char(s, escapes) {
        s = rest;
    }
    if let Some(('#', rest)) = spec_char(s, escapes) {
        s = rest;
    }
    if let Some(('0', rest)) = spec_char(s, escapes) {
        if !matches!(spec_char(rest, escapes), Some(('$', _))) {
            s = rest;
        }
    }
    let (width, rest) = count_at(s, escapes);
    s = rest;
    let mut precision = None;
    if let Some(('.', rest)) = spec_char(s, escapes) {
        if let Some(('*', after)) = spec_char(rest, escapes) {
            precision = Some(Count::Star);
            s = after;
        } else {
            let (p, after) = count_at(rest, escapes);
            if rest.len() == after.len() {
                return None;
            }
            precision = p;
            s = after;
        }
    }
    let presentation = if s.is_empty() {
        Presentation::Display
    } else {
        match spec_char(s, escapes)? {
            ('?', "") => Presentation::Debug,
            ('x', "") => Presentation::LowerHex,
            ('X', "") => Presentation::UpperHex,
            ('x' | 'X', rest) if spec_char(rest, escapes) == Some(('?', "")) => Presentation::Debug,
            ('o', "") => Presentation::Octal,
            ('b', "") => Presentation::Binary,
            ('e', "") => Presentation::LowerExp,
            ('E', "") => Presentation::UpperExp,
            ('p', "") => Presentation::Pointer,
            _ => return None,
        }
    };
    Some(Spec { presentation, width, precision })
}

#[cfg(test)]
mod tests {
    use super::{
        Count, Expr, ExprId, FmtArg, FmtPiece, FormatArgs, MAX_FORMAT_DEPTH, Presentation,
        SkipOptions, Why, fmt_spec, interpolation,
    };
    use crate::body::{Cfg, CfgAnswer, Edition, NoModule, lower_body};

    struct Enabled;
    impl Cfg for Enabled {
        fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
            CfgAnswer::Yes
        }
    }

    fn first_format(v: &crate::body::ZirBodyView<'_>) -> Result<FormatArgs, &'static str> {
        let count = u32::try_from(v.exprs.len()).map_err(|_| "too many expressions")?;
        for id in (0..count).map(ExprId) {
            if let Expr::FormatArgs { row } = v.expr(id).map_err(|_| "invalid expression")? {
                let node = v.row(row).map_err(|_| "invalid format row")?;
                return v.format_args(node).map_err(|_| "invalid format arguments");
            }
        }
        Err("missing format arguments")
    }

    #[test]
    fn one_argument_stream_preserves_spans_and_first_capture_order() -> Result<(), &'static str> {
        let src = r#"fn f(x: u32, width: usize) {
            let _ = format_args_nl!("{0}{1}{n:width$}{x}{n}{width}{x}",
                g::<u8, u16>(1, 2), (|a, b| a + b)(3, 4), /* , */ n = 5,);
        }"#;
        let alloc = blaze_own::testing::heap().alloc();
        let body = lower_body(src, Edition::E2024, &mut Enabled, &mut NoModule, alloc)
            .map_err(|_| "failed to lower format_args_nl!")?;
        let v = body.view();
        assert!(v.diags.is_empty(), "{:?}", v.diags);
        assert!(v.unhandled.is_empty(), "{:?}", v.unhandled);
        let format = first_format(&v)?;
        assert!(format.newline);
        let args = v.rows(format.args).map_err(|_| "invalid format argument list")?;
        assert_eq!(args.len(), 5);
        for (i, expected) in ["g::<u8, u16>(1, 2)", "(|a, b| a + b)(3, 4)", "5", "width", "x"].iter().enumerate() {
            let arg = FmtArg::decode(*args.get(i).ok_or("missing argument")?).map_err(|_| "invalid argument")?;
            assert_eq!(arg.captured, i >= 3);
            let range = v.expr_range(arg.expr).map_err(|_| "invalid expression range")?;
            assert_eq!(v.text_at(range).map_err(|_| "invalid argument span")?, *expected);
        }
        let pieces = v.rows(format.pieces).map_err(|_| "invalid format pieces")?;
        assert_eq!(pieces.len(), 7);
        for (&node, expected) in pieces.iter().zip([0, 1, 2, 4, 2, 3, 4]) {
            let FmtPiece::Arg { arg, .. } = v.fmt_piece(node).map_err(|_| "invalid piece")? else {
                return Err("expected argument");
            };
            assert_eq!(arg, expected);
        }
        Ok(())
    }

    #[test]
    fn interpolated_expressions_and_escaped_specs_keep_source_spans() -> Result<(), &'static str> {
        let src = r##"fn f() {
            let _ = f"{1 /* } */ + 2}{r#"a" } : "#.len():\x78}";
        }"##;
        let alloc = blaze_own::testing::heap().alloc();
        let body = lower_body(src, Edition::E2024, &mut Enabled, &mut NoModule, alloc)
            .map_err(|_| "failed to lower interpolation")?;
        let v = body.view();
        assert!(v.diags.is_empty(), "{:?}", v.diags);
        assert!(v.unhandled.is_empty(), "{:?}", v.unhandled);
        let format = first_format(&v)?;
        let args = v.rows(format.args).map_err(|_| "invalid format argument list")?;
        assert_eq!(args.len(), 2);
        let first = FmtArg::decode(*args.first().ok_or("missing argument")?).map_err(|_| "invalid argument")?;
        let range = v.expr_range(first.expr).map_err(|_| "invalid expression range")?;
        assert_eq!(v.text_at(range).map_err(|_| "invalid argument span")?, "1 /* } */ + 2");
        let pieces = v.rows(format.pieces).map_err(|_| "invalid format pieces")?;
        let node = *pieces.get(1).ok_or("missing second piece")?;
        let FmtPiece::Arg { arg: 1, spec } = v.fmt_piece(node).map_err(|_| "invalid piece")? else {
            return Err("expected second argument");
        };
        let text = v.text_at(spec).map_err(|_| "invalid spec span")?;
        assert_eq!(text, r"\x78");
        assert_eq!(fmt_spec(text).ok_or("invalid spec")?.presentation, Presentation::LowerHex);
        Ok(())
    }

    #[test]
    fn delimiters_inside_tokens_do_not_end_interpolation() {
        for expr in [
            "1 /* } */ + 2",
            "1 /* /* } */ : */ + 2",
            "1 // } :\n + 2",
            r##"r#"a" } : "#.len()"##,
            r###"br##"a" } : "##.len()"###,
            r##"cr#"a" } : "#.len()"##,
            "b'}'",
            "if ok { '}' } else { ':' }",
            "'a: loop { break 'a 1 }",
            "'a /* : */ : loop { break 'a 1 }",
            "m::f(x ?: y)",
            "m::x ?: y",
            r#"f"{ '{' }""#,
            r#"f"{ "{" }""#,
            r#"f"{x:x}""#,
            r#"f"{f"{ "}" }"}""#,
            r#"f"{{\u{7b}{x:x}}}""#,
            r##"f"{re#"["}]"#}""##,
            r##"f"{k#re#"x"}"#}""##,
        ] {
            let alloc = blaze_own::testing::heap().alloc();
            let mut text = crate::scratch::string(alloc);
            with alloc = alloc {
                text.push_str(expr);
                text.push_str(":x}more");
            }
            assert_eq!(interpolation(text.as_str(), 0, SkipOptions::CURRENT), Some((Some(expr.len()), expr.len() + 2)), "{expr}");
        }
        assert_eq!(interpolation("1 /* } */ + 2}", 0, SkipOptions::CURRENT), Some((None, 13)));
        assert_eq!(interpolation("1 /* } */", 0, SkipOptions::CURRENT), None);
    }

    #[test]
    fn interpolation_uses_the_edition_at_each_literal_boundary() {
        let guarded = r#"#"}"}"#;
        assert_eq!(interpolation(guarded, 0, SkipOptions::RUST_2021), Some((None, guarded.len() - 1)));
        assert_eq!(interpolation(guarded, 0, SkipOptions::CURRENT), Some((None, 2)));
        let inner = r##"f"{#"}"}"}"##;
        assert_eq!(interpolation(inner, 0, SkipOptions::RUST_2021), Some((None, inner.len() - 1)));
        assert_eq!(interpolation(inner, 0, SkipOptions::CURRENT), Some((None, inner.len() - 3)));
        let regex = r##"re#"["}]"#}"##;
        assert_eq!(interpolation(regex, 0, SkipOptions::CURRENT), Some((None, regex.len() - 1)));
        assert_eq!(interpolation(regex, 0, SkipOptions::RUST_2021), Some((None, 6)));
        let slash = r#"re"\"}"#;
        assert_eq!(interpolation(slash, 0, SkipOptions::CURRENT), Some((None, slash.len() - 1)));
        assert_eq!(interpolation(slash, 0, SkipOptions::RUST_2021), None);
        let legacy = r#"cr#"}"}"#;
        assert_eq!(interpolation(legacy, 0, SkipOptions::RUST_2015), Some((None, legacy.len() - 1)));
        assert_eq!(interpolation(legacy, 0, SkipOptions::RUST_2021), None);
        let nested = r#"before{f"{x:x}"}after"#;
        assert_eq!(interpolation(nested, 7, SkipOptions::RUST_2021), Some((None, nested.len() - 6)));
    }

    #[test]
    fn incomplete_nested_literals_do_not_expose_inner_braces() {
        for text in [
            r#"f"{x}"#, r#"f"{f"{x}"}"#, r#"f"{ "}" }"#,
            r##"re#"x"}"##, r#"f"\u{1"}"#, r#"f"}"}"#,
        ] {
            assert_eq!(interpolation(text, 0, SkipOptions::CURRENT), None, "{text}");
        }
    }

    #[test]
    fn nested_format_lowering_reports_depth_at_the_first_refused_literal() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for depth in [MAX_FORMAT_DEPTH, MAX_FORMAT_DEPTH + 1] {
            let mut src = crate::scratch::string(alloc);
            with alloc = alloc {
                src.push_str("fn f() { let _ = ");
                for _ in 0..depth {
                    src.push_str("f\"{");
                }
                src.push_str("1");
                for _ in 0..depth {
                    src.push_str("}\"");
                }
                src.push_str("; }");
            }
            let body = lower_body(src.as_str(), Edition::E2024, &mut Enabled, &mut NoModule, alloc)
                .map_err(|_| "failed to lower nested interpolation")?;
            let view = body.view();
            assert!(view.diags.is_empty(), "{:?}", view.diags);
            let mut refused = view.unhandled();
            if depth > MAX_FORMAT_DEPTH {
                let literal = refused.next().ok_or("missing depth refusal")?;
                assert_eq!(literal.why, Why::TooDeep);
                assert_eq!(view.text_at(literal.range).map_err(|_| "invalid refusal span")?, "f\"{1}\"");
            }
            assert!(refused.next().is_none());
        }
        Ok(())
    }

    #[test]
    fn nesting_limit_counts_the_enclosing_string() {
        for depth in [127, 128] {
            let alloc = blaze_own::testing::heap().alloc();
            let mut text = crate::scratch::string(alloc);
            with alloc = alloc {
                for _ in 0..depth {
                    text.push_str("f\"{");
                }
                text.push_str("x");
                for _ in 0..depth {
                    text.push_str("}\"");
                }
                text.push_str("}");
            }
            let expected = (depth == 127).then_some((None, text.len() - 1));
            assert_eq!(interpolation(text.as_str(), 0, SkipOptions::CURRENT), expected);
        }
    }

    #[test]
    fn escaped_counts_preserve_argument_indices_and_literal_precision() -> Result<(), &'static str> {
        assert_eq!(fmt_spec(r"\x31$").ok_or("escaped width")?.width, Some(Count::Index(1)));
        assert_eq!(fmt_spec(r".\x32").ok_or("escaped precision")?, fmt_spec(".2").ok_or("precision")?);
        let spec = fmt_spec(r"1\u{32}\x24.\x33\u{24}X").ok_or("escaped indices")?;
        assert_eq!(spec.width, Some(Count::Index(12)));
        assert_eq!(spec.precision, Some(Count::Index(3)));
        assert_eq!(spec.presentation, Presentation::UpperHex);
        assert_eq!(fmt_spec(r"0\x24").ok_or("zero index")?.width, Some(Count::Index(0)));
        let spec = fmt_spec(r"width\x24.\x2a").ok_or("escaped star")?;
        assert_eq!(spec.width, Some(Count::Name("width")));
        assert_eq!(spec.precision, Some(Count::Star));
        assert_eq!(fmt_spec(r"429496729\x36$"), None);
        Ok(())
    }

    #[test]
    fn source_escapes_preserve_flags_counts_and_presentation() -> Result<(), &'static str> {
        assert_eq!(fmt_spec(r"\x78"), fmt_spec("x"));
        assert_eq!(fmt_spec(r"\u{78}\x3f"), fmt_spec("x?"));
        assert_eq!(fmt_spec(r"\x20\u{3e}\x2b\x23\x30width$.2\u{58}"), fmt_spec(" >+#0width$.2X"));
        assert_eq!(fmt_spec(r"\x78").ok_or("escaped hex")?.presentation, Presentation::LowerHex);
        assert_eq!(fmt_spec(r"\x23width$\x78").ok_or("escaped flags")?.width, Some(Count::Name("width")));
        assert_eq!(fmt_spec(r"\x7"), None);
        assert_eq!(fmt_spec(r"\u{110000}"), None);
        assert_eq!(fmt_spec(r"\x78x"), None);
        Ok(())
    }
}
