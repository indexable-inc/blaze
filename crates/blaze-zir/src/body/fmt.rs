//! `format_args!` (and `format_args_nl!`, `const_format_args!`) as one node with its template
//! parsed, as rustc's `rustc_builtin_macros::format` makes `ast::FormatArgs`: the template's
//! pieces, the written arguments (each parsed as an expression by the same parser and lowered
//! by the same machine, in place), and the arguments the template captures (`{x}`, `{:w$}`),
//! each a path expression resolved here when it names a local.
//!
//! What stays for the checker: unused arguments, an index past the arguments, and the
//! format specs' meaning (kept as ranges).

use blaze_own::{Alloc, DropWith, LinearGuard, cap};
use blaze_surface::Range;
use parser::{LexedStr, OutlineStep, PrefixEntryPoint, Step, SyntaxKind};

use crate::body::form::*;
use crate::body::machine::{Machine, V, idx};

/// The byte offsets of a string token's contents in `text`: `"..."` and `r#"..."#`.
pub(crate) fn string_contents(text: &str) -> Option<(usize, usize)> {
    if let Some(raw) = text.strip_prefix('r') {
        let hashes = raw.len() - raw.trim_start_matches('#').len();
        let start = 1 + hashes + 1;
        let end = text.len().checked_sub(hashes + 1)?;
        return (start <= end).then_some((start, end));
    }
    let end = text.len().checked_sub(1)?;
    (text.starts_with('"') && text.ends_with('"') && end >= 1).then_some((1, end))
}

/// A template literal's VALUE, the string a format string is (the Reference, "String
/// literals": a non-raw literal's escapes applied, a raw literal's value its text), with the
/// source offset of each value byte. rustc parses the value
/// (rustc_builtin_macros format.rs, `rustc_parse_format::Parser`) and maps it back to the
/// snippet only for spans. So `\u{e9}` is one char, and `\x7b` is a brace.
pub(crate) struct TemplateValue<'a> {
    buffers: LinearGuard<(TemplateBuffers, Alloc<'a>), fn((TemplateBuffers, Alloc<'a>))>,
    /// The first escape the literal's rules refuse, by its range in the contents (its value
    /// is left out of `value`).
    pub(crate) bad: Option<core::ops::Range<usize>>,
}

struct TemplateBuffers {
    value: cap::String,
    /// `src[k]`: the source offset of value byte `k`, with the contents' length at the end.
    src: cap::Vec<u32>,
}

impl TemplateBuffers {
    fn release((buffers, alloc): (Self, Alloc<'_>)) {
        let Self { value, src } = buffers;
        value.drop_with(alloc);
        src.drop_with(alloc);
    }
}

/// [`TemplateValue`] of a string literal's `contents` (between its quotes); `raw` for
/// `r".."` and `r#".."#`.
pub(crate) fn template_value<'a>(contents: &str, raw: bool, alloc: blaze_own::Alloc<'a>) -> TemplateValue<'a> {
    let mut buffers = LinearGuard::new(
        (TemplateBuffers { value: cap::String::new(), src: cap::Vec::new() }, alloc),
        TemplateBuffers::release as fn(_),
    );
    let mut bad = None;
    let mut each = |r: core::ops::Range<usize>, c: Result<char, parser::unescape::EscapeError>| match c {
        Ok(c) => {
            with alloc = alloc {
                for _ in 0..c.len_utf8() {
                    buffers.0.src.push(idx(r.start));
                }
                buffers.0.value.push(c);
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
    with alloc = alloc { buffers.0.src.push(idx(contents.len())) };
    TemplateValue { buffers, bad }
}

/// The first token at or after `from` that is not trivia, in `lexed`.
fn non_trivia(lexed: &LexedStr<'_>, from: usize) -> Option<usize> {
    (from..lexed.len()).find(|&i| !lexed.kind(i).is_trivia() && lexed.kind(i) != SyntaxKind::EOF)
}

/// Whether byte `colon` inside `bytes[start..]` is immediately preceded by a loop/block label
/// lifetime (`'a: loop { ... }`), so it must not be treated as a `:fmt` format specifier.
fn preceded_by_label_lifetime(bytes: &[u8], start: usize, colon: usize) -> bool {
    let mut k = colon;
    while k > start && (bytes[k - 1].is_ascii_alphanumeric() || bytes[k - 1] == b'_') {
        k -= 1;
    }
    k < colon
        && k > start
        && bytes[k - 1] == b'\''
        && (k - 1 == start || bytes[k - 2] != b'\\')
}

/// How many lexer tokens a parse's steps took.
fn consumed(output: &parser::Output) -> usize {
    let mut n = 0usize;
    for step in output.steps() {
        match step {
            OutlineStep::Step(Step::Token { n_input_tokens, .. }) => n += usize::from(n_input_tokens),
            OutlineStep::Step(Step::FloatSplit { .. }) => n += 1,
            OutlineStep::Lazy { n_input_tokens, .. } => n += n_input_tokens as usize,
            OutlineStep::Step(_) => {}
        }
    }
    n
}

/// One written argument: its name with `name = expr`, its expression and range.
#[derive(Clone, Copy)]
struct Written {
    name: Option<NameIdx>,
    expr: ExprId,
    range: Range,
}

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
        with alloc = self.scratch_allocator() { self.builtin_format_args_in(template, args, r) }
    }

    fn builtin_format_args_in(
        &mut self,
        template: Option<(ExprId, Range)>,
        args: &[(Node, Range)],
        r: Range,
    ) -> Result<ExprId, Why> using alloc: Alloc<'_> {
        let Some((t, tr)) = template else { return Err(Why::NonStringTemplate) };
        if !matches!(Expr::decode(self.out.buffers.0.exprs[t.0 as usize]), Ok(Expr::Lit(_))) {
            return Err(Why::NonStringTemplate);
        }
        let Some((cs, ce)) = string_contents(tr.of(self.text())) else { return Err(Why::NonStringTemplate) };
        let template = Range::new(tr.start + idx(cs), tr.start + idx(ce));
        let mut written = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<Written>| with alloc = alloc { v.free() });
        for &(node, range) in args {
            let a = FmtArg::decode(node).map_err(|_| Why::NonStringTemplate)?;
            written.push(Written { name: a.name, expr: a.expr, range });
        }
        let raw = tr.of(self.text()).starts_with('r');
        self.format_args_of(template, raw, &written, false, r)
    }

    /// Lowers `format_args!(input)` (`input` the token tree's range, delimiters included).
    /// `Err` names why it is no builtin form: its template is not a string literal.
    pub(crate) fn format_args(&mut self, newline: bool, input: Range, r: Range) -> Result<ExprId, Why> {
        with alloc = self.scratch_allocator() { self.format_args_in(newline, input, r) }
    }

    fn format_args_in(&mut self, newline: bool, input: Range, r: Range) -> Result<ExprId, Why> using alloc: Alloc<'_> {
        let pe = crate::body::parser_edition(self.edition);
        let inner = Range::new(input.start + 1, input.end.saturating_sub(1).max(input.start + 1));
        // The input's text, copied out of the machine's (which an expansion lowered here may
        // grow), and read by ranges of the machine's.
        let mut owned = LinearGuard::new(cap::String::new(), move |s: cap::String| with alloc = alloc { s.free() });
        owned.push_str(inner.of(self.text()));
        let of = |r: Range| &owned[(r.start - inner.start) as usize..(r.end - inner.start) as usize];
        // The template: the first token, a string, then `,` or the end.
        let lexed = LexedStr::new(pe, of(inner));
        let Some(first) = non_trivia(&lexed, 0) else { return Err(Why::NonStringTemplate) };
        if lexed.kind(first) != SyntaxKind::STRING {
            return Err(Why::NonStringTemplate);
        }
        let tok_start = inner.start + idx(lexed.text_start(first));
        let tok_text = lexed.text(first);
        let raw = tok_text.starts_with('r');
        let Some((cs, ce)) = string_contents(tok_text) else { return Err(Why::NonStringTemplate) };
        let template = Range::new(tok_start + idx(cs), tok_start + idx(ce));
        let mut at = inner.start + idx(lexed.text_start(first) + lexed.text_len(first));
        // The written arguments, each `, [name =] expr`.
        let mut written = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<Written>| with alloc = alloc { v.free() });
        loop {
            let rest = Range::new(at, inner.end);
            let lexed = LexedStr::new(pe, of(rest));
            let Some(comma) = non_trivia(&lexed, 0) else { break };
            if lexed.kind(comma) != SyntaxKind::COMMA {
                self.diag(DiagKind::Syntax, Range::new(rest.start + idx(lexed.text_start(comma)), rest.end));
                break;
            }
            let Some(head) = non_trivia(&lexed, comma + 1) else { break };
            let mut name = None;
            let mut expr_at = head;
            if lexed.kind(head) == SyntaxKind::IDENT
                && let Some(eq) = non_trivia(&lexed, head + 1)
                && lexed.kind(eq) == SyntaxKind::EQ
                && (eq + 1 >= lexed.len() || lexed.kind(eq + 1) != SyntaxKind::EQ)
                && let Some(e) = non_trivia(&lexed, eq + 1)
            {
                let nr = Range::new(rest.start + idx(lexed.text_start(head)), rest.start + idx(lexed.text_start(head) + lexed.text_len(head)));
                name = Some(self.name(nr));
                expr_at = e;
            }
            let expr_start = rest.start + idx(lexed.text_start(expr_at));
            let expr_text = Range::new(expr_start, inner.end);
            let sub = LexedStr::new(pe, of(expr_text));
            let sub_input = sub.to_input(pe);
            let output = PrefixEntryPoint::Expr.parse(sub_input.tokens());
            let base = self.open_container();
            crate::body::feed::feed(self, &sub, &output, expr_start);
            let expr = self.vals.0[base..].iter().rev().find(|v| v.v == V::Expr).map(|v| (ExprId(v.id), v.range));
            self.close_container(base);
            // Where the expression ended: the token after the last it took.
            let taken = consumed(&output);
            let mut seen = 0usize;
            let mut end = sub.len();
            for i in 0..sub.len() {
                if seen == taken {
                    end = i;
                    break;
                }
                if !sub.kind(i).is_trivia() {
                    seen += 1;
                }
            }
            let end_at = expr_start + idx(if end < sub.len() { sub.text_start(end) } else { sub.as_str().len() });
            let Some((expr, range)) = expr else {
                self.diag(DiagKind::Syntax, Range::new(expr_start, inner.end));
                break;
            };
            written.push(Written { name, expr, range });
            if end_at <= at {
                break;
            }
            at = end_at;
        }
        self.format_args_of(template, raw, &written, newline, r)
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
        let tok_text = tok_range.of(self.text());
        let Some(inner_len) = tok_text.len().checked_sub(3) else {
            self.diag(DiagKind::Syntax, tok_range);
            return self.put_expr(Expr::Missing, r);
        };
        if !tok_text.starts_with("f\"") || !tok_text.ends_with('"') {
            self.diag(DiagKind::Syntax, tok_range);
            return self.put_expr(Expr::Missing, r);
        }
        let template = Range::new(tok_range.start + 2, tok_range.start + 2 + idx(inner_len));
        // Copy out of `self.text()` because lowering interpolated expressions may expand macros
        // and append to `self.text()`.
        let mut owned = LinearGuard::new(cap::String::new(), move |s: cap::String| with alloc = alloc { s.free() });
        owned.push_str(template.of(self.text()));
        let pe = crate::body::parser_edition(self.edition);
        let bytes = owned.as_bytes();
        let base = template.start;

        let mut pieces = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<(Node, Range)>| with alloc = alloc { v.free() });
        let mut args = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<(Node, Range)>| with alloc = alloc { v.free() });
        let mut captured = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<(u64, NameIdx, ExprId, Range)>| with alloc = alloc { v.free() });
        let mut i = 0usize;
        let mut run = 0usize;
        while i < bytes.len() {
            match bytes[i] {
                b'\\' => {
                    if bytes.get(i + 1..i + 3) == Some(b"u{") {
                        // Keep `\u{...}` unicode escapes intact inside literal text.
                        i += 3;
                        while i < bytes.len() && bytes[i] != b'}' {
                            i += 1;
                        }
                        if i < bytes.len() {
                            i += 1;
                        }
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
                    // Scan matching `}` and optional top-level `:fmt` specifier.
                    let mut j = i + 1;
                    let mut brace_depth = 1usize;
                    let mut paren_depth = 0usize;
                    let mut bracket_depth = 0usize;
                    let mut colon_pos: Option<usize> = None;
                    let mut close: Option<usize> = None;
                    while j < bytes.len() {
                        match bytes[j] {
                            b'"' => {
                                j += 1;
                                while j < bytes.len() {
                                    if bytes[j] == b'\\' {
                                        j += if j + 1 < bytes.len() { 2 } else { 1 };
                                    } else if bytes[j] == b'"' {
                                        j += 1;
                                        break;
                                    } else {
                                        j += 1;
                                    }
                                }
                            }
                            b'\'' => {
                                if bytes.get(j + 1) == Some(&b'\\') {
                                    j += 2;
                                    while j < bytes.len() && bytes[j] != b'\'' {
                                        j += if bytes[j] == b'\\' && j + 1 < bytes.len() { 2 } else { 1 };
                                    }
                                    if j < bytes.len() {
                                        j += 1;
                                    }
                                } else if let Some(&ch) = bytes.get(j + 1) {
                                    let ch_len = if ch < 0x80 { 1 } else { ch.leading_ones() as usize };
                                    if bytes.get(j + 1 + ch_len) == Some(&b'\'') {
                                        j += 2 + ch_len;
                                    } else {
                                        j += 1;
                                    }
                                } else {
                                    j += 1;
                                }
                            }
                            b'(' => {
                                paren_depth += 1;
                                j += 1;
                            }
                            b')' => {
                                paren_depth = paren_depth.saturating_sub(1);
                                j += 1;
                            }
                            b'[' => {
                                bracket_depth += 1;
                                j += 1;
                            }
                            b']' => {
                                bracket_depth = bracket_depth.saturating_sub(1);
                                j += 1;
                            }
                            b'{' => {
                                brace_depth += 1;
                                j += 1;
                            }
                            b'}' => {
                                brace_depth -= 1;
                                if brace_depth == 0 {
                                    close = Some(j);
                                    break;
                                }
                                j += 1;
                            }
                            b':' if brace_depth == 1
                                && paren_depth == 0
                                && bracket_depth == 0
                                && colon_pos.is_none()
                                && bytes.get(j + 1) != Some(&b':')
                                && (j == i + 1 || !matches!(bytes[j - 1], b':' | b'?'))
                                && !preceded_by_label_lifetime(bytes, i + 1, j) =>
                            {
                                colon_pos = Some(j);
                                j += 1;
                            }
                            _ => {
                                j += 1;
                            }
                        }
                    }
                    let Some(close) = close else {
                        self.diag(DiagKind::Syntax, Range::new(base + idx(i), template.end));
                        run = bytes.len();
                        break;
                    };
                    let expr_end = colon_pos.unwrap_or(close);
                    let raw_expr = &owned[i + 1..expr_end];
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
                        let output = PrefixEntryPoint::Expr.parse(sub_input.tokens());
                        let expr_base = self.open_container();
                        crate::body::feed::feed(self, &sub, &output, base + idx(es));
                        let parsed = self.vals.0[expr_base..]
                            .iter()
                            .rev()
                            .find(|v| v.v == V::Expr)
                            .map(|v| ExprId(v.id));
                        self.close_container(expr_base);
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
                            let spec_text = &owned[c + 1..close];
                            if let Some(parsed) = fmt_spec(spec_text) {
                                for count in [parsed.width, parsed.precision].into_iter().flatten() {
                                    if let Count::Name(word) = count {
                                        let off = word.as_ptr().addr() - spec_text.as_ptr().addr();
                                        let ws = c + 1 + off;
                                        let we = ws + word.len();
                                        self.fmt_named(&[], &mut captured, word, Range::new(base + idx(ws), base + idx(we)));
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
        for &(_, name, expr, range) in captured.iter() {
            args.push((FmtArg { name: Some(name), expr, captured: true }.encode(), range));
        }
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
    fn format_args_of(&mut self, template: Range, raw: bool, written: &[Written], newline: bool, r: Range) -> Result<ExprId, Why> using alloc: Alloc<'_> {
        let tv = template_value(template.of(self.text()), raw, alloc);
        let base = template.start;
        if let Some(bad) = &tv.bad {
            // The literal's rules refuse the escape (the Reference, "String literals"); its
            // value is not a template to cut.
            self.diag(DiagKind::Syntax, Range::new(base + idx(bad.start), base + idx(bad.end)));
        }
        // The source position of value byte `k`.
        let at = |k: usize| base + tv.buffers.0.src[k];
        let text = tv.buffers.0.value.as_str();
        let bytes = text.as_bytes();
        // The template's pieces, and the arguments it captures.
        let mut pieces = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<(Node, Range)>| with alloc = alloc { v.free() });
        let mut captured = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<(u64, NameIdx, ExprId, Range)>| with alloc = alloc { v.free() });
        let mut next = 0u32;
        let mut i = 0usize;
        let mut run = 0usize;
        while i < bytes.len() {
            match bytes[i] {
                b'{' if bytes.get(i + 1) == Some(&b'{') => i += 2,
                b'}' if bytes.get(i + 1) == Some(&b'}') => i += 2,
                b'{' => {
                    if run < i {
                        let piece = BodyRange::building(Range::new(at(run), at(i)));
                        pieces.push((FmtPiece::Text(piece).encode(), template));
                    }
                    let Some(close) = bytes[i + 1..].iter().position(|b| *b == b'}').map(|p| i + 1 + p) else {
                        self.diag(DiagKind::Syntax, Range::new(at(i), template.end));
                        run = bytes.len();
                        break;
                    };
                    let inside = &text[i + 1..close];
                    let colon = inside.find(':');
                    // The spec by value offsets, and by its source range for the record.
                    let (arg, spec_v) = match colon {
                        Some(c) => (&inside[..c], i + 2 + c..close),
                        None => (inside, close..close),
                    };
                    let spec = Range::new(at(spec_v.start), at(spec_v.end));
                    let spec_text = &text[spec_v.clone()];
                    // `name$` and `n$` in the spec name arguments; `.*` takes a positional
                    // before the value's own. Parse with `fmt_spec` (one concept, one
                    // home) so zero-pad flags (`:0full$x`), alignment fills (`:0<full$`), and
                    // precision names (`:.prec$`) extract the exact identifier span.
                    if let Some(parsed) = fmt_spec(spec_text) {
                        for count in [parsed.width, parsed.precision].into_iter().flatten() {
                            match count {
                                Count::Name(word) => {
                                    let start = word.as_ptr().addr() - spec_text.as_ptr().addr();
                                    let (ws, we) = (spec_v.start + start, spec_v.start + start + word.len());
                                    if let Some(name) = text.get(ws..we) {
                                        self.fmt_named(&written, &mut captured, name, Range::new(at(ws), at(we)));
                                    }
                                }
                                Count::Star => next += 1,
                                Count::Index(_) => {}
                            }
                        }
                    } else {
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
                                if let Some(name) = text.get(ws..we) {
                                    self.fmt_named(&written, &mut captured, name, Range::new(at(ws), at(we)));
                                }
                            }
                        }
                        if spec_text.contains(".*") {
                            next += 1;
                        }
                    }
                    let arg_text = arg.trim();
                    let positional = |index: u32| (index as usize) < written.len();
                    let index = if arg_text.is_empty() {
                        next += 1;
                        if !positional(next - 1) {
                            self.diag(DiagKind::FormatArgMissing, Range::new(at(i), at(close + 1)));
                        }
                        next - 1
                    } else if let Ok(n) = arg_text.parse::<u32>() {
                        if !positional(n) {
                            self.diag(DiagKind::FormatArgMissing, Range::new(at(i), at(close + 1)));
                        }
                        n
                    } else {
                        let ws = i + 1 + (arg.len() - arg.trim_start().len());
                        let we = ws + arg_text.len();
                        self.fmt_named(&written, &mut captured, &text[ws..we], Range::new(at(ws), at(we)))
                    };
                    let piece = FmtPiece::Arg { arg: index, spec: BodyRange::building(spec) };
                    pieces.push((piece.encode(), Range::new(at(i), at(close + 1))));
                    i = close + 1;
                    run = i;
                }
                b'}' => {
                    // rustc: "invalid format string: unmatched `}` found".
                    self.diag(DiagKind::Syntax, Range::new(at(i), at(i + 1)));
                    i += 1;
                }
                _ => i += 1,
            }
        }
        if run < bytes.len() {
            let piece = BodyRange::building(Range::new(at(run), template.end));
            pieces.push((FmtPiece::Text(piece).encode(), template));
        }
        let pieces = self.put_rows_of(&pieces);
        let mut args = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<(Node, Range)>| with alloc = alloc { v.free() });
        for w in written.iter() {
            args.push((FmtArg { name: w.name, expr: w.expr, captured: false }.encode(), w.range));
        }
        for &(_, name, expr, range) in captured.iter() {
            args.push((FmtArg { name: Some(name), expr, captured: true }.encode(), range));
        }
        let args = self.put_rows_of(&args);
        let row = self.put_row(FormatArgs { template: BodyRange::building(template), pieces, args, newline }.encode(), r);
        Ok(self.put_expr(Expr::FormatArgs { row }, r))
    }

    /// The argument `{name}` names at `wr`: a written one by its name, else one captured (made
    /// once per name). Its position among all the arguments.
    ///
    /// `text` is the name in the template's VALUE, and `wr` its source range: they differ only
    /// where an escape spells the name (`{\x61}` is `{a}`).
    fn fmt_named(
        &mut self,
        written: &[Written],
        captured: &mut cap::Vec<(u64, NameIdx, ExprId, Range)>,
        text: &str,
        wr: Range,
    ) -> u32 using alloc: Alloc<'_> {
        let spelled = text.strip_prefix("r#").unwrap_or(text);
        let hash = crate::body::form::Name::of(spelled).0;
        if let Some(at) = written.iter().position(|w| w.name.is_some_and(|n| self.out.buffers.0.names[n.0 as usize] == hash)) {
            return idx(at);
        }
        if let Some(at) = captured.iter().position(|c| c.0 == hash) {
            return idx(written.len() + at);
        }
        let name = if wr.of(self.text()) == text { self.name(wr) } else { self.synth_name(spelled, wr) };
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
        captured.push((hash, name, e, wr));
        idx(written.len() + captured.len() - 1)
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
fn count_at(s: &str) -> (Option<Count<'_>>, &str) {
    if s.starts_with(|c: char| c.is_ascii_digit()) {
        let end = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
        let (digits, rest) = s.split_at(end);
        return match (rest.strip_prefix('$'), digits.parse::<u32>()) {
            (Some(rest), Ok(i)) => (Some(Count::Index(i)), rest),
            // A plain number: a width or precision, no argument.
            _ => (None, rest),
        };
    }
    let end = s.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(s.len());
    let (word, rest) = s.split_at(end);
    match rest.strip_prefix('$') {
        Some(rest) if !word.is_empty() => (Some(Count::Name(word)), rest),
        // A word with no `$` is the type's (`x`, `e`).
        _ => (None, s),
    }
}

/// The format spec after `:` (the Reference's `std::fmt` grammar: `[[fill]align][sign]['#']
/// ['0'][width]['.' precision][type]`); `None` when it is none.
pub fn fmt_spec(spec: &str) -> Option<Spec<'_>> {
    let mut s = spec;
    let align = |c: char| matches!(c, '<' | '^' | '>');
    // `spec` is a raw source slice of the format string literal, so an escaped fill character
    // (`\0<pad$`, `\t>8`, `\x20^4`, `\u{0020}<10`, `\\<4`) occupies multiple source bytes
    // before the alignment character.
    let after_fill = if let Some(rest) = s.strip_prefix('\\') {
        let b = rest.as_bytes();
        let skip = match b.first().copied() {
            Some(b'n' | b'r' | b't' | b'0' | b'\\' | b'\'' | b'"') => Some(1),
            Some(b'x') if b.len() >= 3 && b[1].is_ascii_hexdigit() && b[2].is_ascii_hexdigit() => Some(3),
            Some(b'u') if b.get(1) == Some(&b'{') => rest.find('}').map(|end| end + 1),
            _ => None,
        };
        skip.and_then(|n| rest.get(n..))
    } else {
        s.chars().next().map(|c| &s[c.len_utf8()..])
    };
    if let Some(after) = after_fill
        && let Some(a) = after.chars().next()
        && align(a)
    {
        s = &after[a.len_utf8()..];
    } else if let Some(a) = s.chars().next()
        && align(a)
    {
        s = &s[a.len_utf8()..];
    }
    s = s.strip_prefix(['+', '-']).unwrap_or(s);
    s = s.strip_prefix('#').unwrap_or(s);
    if s.starts_with('0') && !s.starts_with("0$") {
        s = &s[1..];
    }
    let (width, rest) = count_at(s);
    s = rest;
    let mut precision = None;
    if let Some(rest) = s.strip_prefix('.') {
        if let Some(rest) = rest.strip_prefix('*') {
            precision = Some(Count::Star);
            s = rest;
        } else {
            let (p, rest) = count_at(rest);
            if rest.len() == s.len() - 1 && p.is_none() {
                return None;
            }
            precision = p;
            s = rest;
        }
    }
    let presentation = match s {
        "" => Presentation::Display,
        "?" | "x?" | "X?" => Presentation::Debug,
        "x" => Presentation::LowerHex,
        "X" => Presentation::UpperHex,
        "o" => Presentation::Octal,
        "b" => Presentation::Binary,
        "e" => Presentation::LowerExp,
        "E" => Presentation::UpperExp,
        "p" => Presentation::Pointer,
        _ => return None,
    };
    Some(Spec { presentation, width, precision })
}
