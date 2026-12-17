//! Scope and attribute queries shared by token rules.

use blaze_own::{Alloc, cap::Vec};

use crate::{Rule, RuleMask};
use crate::engine::K;
use crate::rules::{View, prefer_expect_over_allow::has_non_empty_reason};
use crate::sequences::{W_ALLOW, W_CFG_ATTR, W_EXPECT};

/// The lexer has already paired delimiters. Index only units with allow/expect/allow_unsafe tokens,
/// and allocate only for recognized suppressions. Attribute starts are monotone, so
/// each rule paints each covered token at most once, even with nested duplicate masks.
pub(crate) fn index(view: &View<'_, '_>, masks: &mut Vec<RuleMask>) -> Result<(), crate::LintError> using alloc: Alloc<'_> {
    let mut covered = [0usize; RuleMask::BITS];
    let mut inner_end = view.len();
    let mut i = 0;
    while i < view.len() {
        if !view.punct(i, b'#') {
            // Inner attributes must immediately follow the opener or other inner attributes.
            inner_end = if view.punct(i, b'{') { view.closing(i).unwrap_or(i) } else { 0 };
            i += 1;
            continue;
        }
        let mut outer_end = None;
        let mut outer_start = i;
        // Adjacent outer attributes share a single target scan.
        while view.punct(i, b'#') {
            let inner = view.punct(i + 1, b'!');
            let open = if inner { i + 2 } else { i + 1 };
            let Some(close) = view.closing(open).filter(|_| view.punct(open, b'[')) else {
                i += 1;
                break;
            };
            i = close + 1;
            if inner {
                outer_start = i;
            }
            // Like RootMarks, we have no active cfg set. Leave conditional
            // payloads to policy lints instead of granting a suppression.
            if view.tok(open + 1).is_some_and(|tok| tok.word() == W_CFG_ATTR) {
                continue;
            }
            let mut bits = if open + 2 == close && view.is_ident(open + 1, "allow_unsafe") {
                Rule::ForbidUnsafeByDefault.bit()
            } else {
                RuleMask::EMPTY
            };
            lint_attrs(view, open + 1, close, false, |expect, from, to| {
                let documented = expect && from == open + 3 && has_non_empty_reason(view, from, to);
                let mut j = from;
                while j < to {
                    let qualified = view.is_ident(j, "blaze") && view.colons(j + 1);
                    let name = if qualified { j + 3 } else { j };
                    if name < to && (name + 1 == to || view.punct(name + 1, b',')) {
                        if let Some(word) = view.ident(name) {
                            let selected = if qualified {
                                Rule::lint_bits(word)
                            } else if word == "unsafe_code" {
                                Rule::ForbidUnsafeByDefault.bit()
                            } else {
                                Rule::from_lint(word).map_or(RuleMask::EMPTY, Rule::bit)
                            };
                            // A group cannot self-suppress this lint, even with a reason.
                            if documented && Rule::PreferExpectOverAllow.lint() == Some(word) {
                                bits = bits.union(selected);
                            } else {
                                bits = bits.union(selected.without(Rule::PreferExpectOverAllow.bit()));
                            }
                        }
                    }
                    while j < to && !view.punct(j, b',') {
                        j = view.closing(j).unwrap_or(j) + 1;
                    }
                    j += 1;
                }
            });
            if bits.is_empty() {
                continue;
            }
            let end = if inner {
                inner_end
            } else {
                *outer_end.get_or_insert_with(|| annotated_end(view, i) + 1)
            };
            if i >= end {
                continue;
            }
            if masks.is_empty() {
                masks.try_resize(view.len(), RuleMask::EMPTY)?;
            }
            while let Some(bit) = bits.pop_first() {
                let id = usize::from(bit);
                // Macro definitions and legacy effects are diagnosed on the attribute itself. A
                // later allow on the same item covers earlier outer attributes.
                let from = if !inner && (id == Rule::NoMacrosInBlazeEdition.index()
                    || id == Rule::LegacyEffectAttr.index()
                    || id == Rule::ProcMacroFnLike.index())
                {
                    outer_start
                } else {
                    i
                };
                let start = from.max(covered[id]);
                if start < end {
                    for mask in &mut masks[start..end] {
                        *mask = mask.union(RuleMask::bit(bit));
                    }
                    covered[id] = end;
                }
            }
        }
    }
    Ok(())
}

/// Visit direct lint attributes and cfg_attr payloads in token order. Skip each
/// predicate and unrelated meta item as a group. Nested cfg_attr needs no recursion.
pub(crate) fn lint_attrs(
    view: &View<'_, '_>, mut at: usize, end: usize, skip_test: bool, mut visit: impl FnMut(bool, usize, usize),
) {
    while at < end {
        let Some(tok) = view.tok(at) else { break };
        let word = tok.word();
        if matches!(word, W_ALLOW | W_EXPECT | W_CFG_ATTR) && view.punct(at + 1, b'(') {
            let Some(close) = view.closing(at + 1).filter(|&close| close < end) else { break };
            if word == W_CFG_ATTR {
                at += 2;
                let predicate = at;
                while at < close && !view.punct(at, b',') {
                    at = view.closing(at).unwrap_or(at) + 1;
                }
                if skip_test && at == predicate + 1 && view.is_ident(predicate, "test") {
                    at = close;
                }
            } else {
                visit(word == W_EXPECT, at + 2, close);
                at = close;
            }
        }
        while at < end && !view.punct(at, b',') {
            at = view.closing(at).unwrap_or(at) + 1;
        }
        at += 1;
    }
}

#[inline]
pub(crate) fn is_locally_allowed(view: &View<'_, '_>, target_idx: usize, lint_name: &str) -> bool {
    let Some(&mask) = view.local_allows.get(target_idx) else { return false };
    !mask.is_empty() && Rule::from_lint(lint_name).is_some_and(|rule| mask.contains(rule))
}

pub(super) enum BlockContext {
    Statement,
    PostfixMatch,
    ClosureBody,
}

/// In statement position the parser accepts a postfix dot, question mark
/// or pipe before checking infix operators. A postfix match has already
/// entered the expression chain. Keep adjacent tuples and arrays outside
/// the attribute unless scanning a closure's expression body.
pub(super) fn continues_after_block(view: &View<'_, '_>, next: usize, context: BlockContext) -> bool {
    if view.punct(next, b'?') || view.pair(next, b'|', b'>')
        || (view.punct(next, b'.') && !view.pair(next, b'.', b'.'))
    {
        return true;
    }
    match context {
        BlockContext::Statement => return false,
        BlockContext::PostfixMatch => {}
        BlockContext::ClosureBody => {
            if matches!(view.kind(next), Some(K::P(b'(' | b'['))) || view.colons(next) {
                return true;
            }
        }
    }
    matches!(view.kind(next), Some(K::P(
        b'.' | b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^' | b'<' | b'>'
    ))) || view.is_ident(next, "as") || view.pair(next, b'!', b'=')
        || (view.punct(next, b'=') && !view.pair(next, b'=', b'>'))
}

/// A postfix match can end a statement without a semicolon unless chained.
pub(super) fn standalone_match_end(view: &View<'_, '_>, at: usize) -> Option<usize> {
    view.match_receiver_end(at)?;
    let end = view.closing(at + 1)?;
    (!continues_after_block(view, end + 1, BlockContext::PostfixMatch)).then_some(end)
}

/// Inclusive last token index covered by an outer attribute whose `]` is at `at - 1`.
pub(crate) fn annotated_end(view: &View<'_, '_>, mut at: usize) -> usize {
    let len = view.len();
    // 1. Skip chained outer attributes `#[...]`.
    // Bounded: advances `at` strictly past each attribute.
    while at < len && view.punct(at, b'#') {
        if view.punct(at + 1, b'[') {
            if let Some(close) = view.closing(at + 1) {
                at = close + 1;
                continue;
            }
        }
        break;
    }
    if view.is_ident(at, "async") {
        let body = super::after_capture_modifiers(view, at);
        if view.punct(body, b'{') {
            return super::closure_body_end(view, body, len, None, BlockContext::Statement).unwrap_or(body);
        }
        if let Some(end) = super::closure_end(view, body, len) {
            return end;
        }
    }
    // 2. Skip visibility, qualifiers, and loop labels (`'lbl:`).
    // Bounded: advances `at` monotonically.
    while at < len {
        if let Some(word) = view.ident(at) {
            match word {
                "inline" if view.is_ident(at + 1, "for") => {
                    at += 1;
                    continue;
                }
                "pub" => {
                    at += 1;
                    if view.punct(at, b'(') {
                        if let Some(c) = view.closing(at) {
                            at = c + 1;
                        }
                    }
                    continue;
                }
                modifier if crate::engine::is_fn_modifier(modifier)
                    && (matches!(modifier, "default" | "const" | "async" | "unsafe")
                        || view.ident(at + 1).is_some()) =>
                {
                    at += 1;
                    continue;
                }
                "extern" => {
                    at += 1;
                    if view.kind(at) == Some(K::Lit) {
                        at += 1;
                    }
                    continue;
                }
                _ => break,
            }
        } else if view.kind(at) == Some(K::Life) && view.punct(at + 1, b':') && !view.colons(at + 1) {
            at += 2;
            continue;
        }
        break;
    }

    if view.kind(at) == Some(K::Hole) {
        return at;
    }
    if at >= len {
        return len.saturating_sub(1);
    }
    if view.is_ident(at, "comptime") && view.punct(at + 1, b'{') {
        at += 1;
    }
    if view.punct(at, b'{') {
        return view.closing(at).unwrap_or(len.saturating_sub(1));
    }

    // A braced macro invocation is a complete item even without a semicolon.
    // Its expectation must not leak onto following functions.
    let mut path = if view.colons(at) { at + 2 } else { at };
    while view.path_ident(path).is_some() && view.colons(path + 1) {
        path += 3;
    }
    if view.path_ident(path).is_some() && view.punct(path + 1, b'!') {
        let body = if view.is_ident(path, "macro_rules") { path + 3 } else { path + 2 };
        if view.punct(body, b'{') {
            return view.closing(body).unwrap_or(body);
        }
    }
    let lead = view.ident(at);
    let declaration = matches!(
        lead,
        Some("fn" | "impl" | "trait" | "mod" | "struct" | "enum" | "union" | "macro")
    ) || (matches!(lead, Some("machine" | "quotient")) && view.path_ident(at + 1).is_some());
    if declaration {
        // Walk this target once, skipping groups in generics and const predicates.
        // A malformed declaration must not suppress the next item's findings.
        let Some(end) = super::item_terminator(view, at + 1, lead == Some("fn")) else { return at };
        return view.closing(end).unwrap_or(end);
    }
    // A missing semicolon must not extend a law's suppression into a sibling.
    if lead == Some("law") && super::decl_ident(view, at + 1).is_some() {
        return super::legacy_proof_syntax::law_terminator(view, at).unwrap_or(at);
    }
    // Validate a type alias's parameter header before scanning the statement.
    if lead == Some("type") && super::decl_ident(view, at + 1).is_some()
        && view.punct(at + 2, b'<') && matching_angle_close(view, at + 2).is_none()
    {
        return at;
    }
    let is_if = lead == Some("if");

    if matches!(lead, Some("for" | "while" | "loop" | "match" | "if")) {
        let mut p = at + 1;
        // Skip groups in one step, including nested attributed operands.
        while p < len {
            if view.punct(p, b';') || view.punct(p, b'}') || view.kind(p) == Some(K::Hole) {
                return p;
            }
            if view.punct(p, b'{') {
                let end = view.closing(p).unwrap_or(p);
                // Postfix match arms belong to the condition or iterator.
                // The following body (and any else branch) is still covered.
                if matches!(lead, Some("if" | "while" | "for" | "match"))
                    && view.match_receiver_end(p - 1).is_some()
                {
                    p = end + 1;
                    continue;
                }
                if !is_if || !view.is_ident(end + 1, "else") {
                    return end;
                }
                p = end + 2;
            } else {
                p = view.closing(p).unwrap_or(p) + 1;
            }
        }
        return len.saturating_sub(1);
    }

    // Statement, `use`, `type`, `const`/`static`, or struct field: scan to `;`, top-level `,`
    // (outside `<..>` generic arguments), or unmatched closing delimiter.
    let mut p = at;
    let mut angles = 0u32;
    let mut saw_eq = false;
    // Bounded: advances `p` up to `len`.
    while p < len {
        if view.punct(p, b'(') || view.punct(p, b'[') || view.punct(p, b'{') {
            let Some(close) = view.closing(p) else { return p };
            p = close;
        } else if view.punct(p, b')') || view.punct(p, b']') || view.punct(p, b'}') {
            return p.saturating_sub(1);
        } else {
            if view.punct(p, b';') {
                return p;
            }
            // Only a standalone postfix match may omit its semicolon.
            // An initializer or assignment continues through the whole RHS.
            if !saw_eq && !matches!(lead, Some("let" | "return" | "break" | "yield")) {
                if let Some(end) = standalone_match_end(view, p) {
                    return end;
                }
            }
            if super::discarded_error::assigns(view, p)
                && !(p > 0 && view.touching(p - 1) && matches!(view.str_at(p - 1), "=" | "!" | "<" | ">"))
            {
                saw_eq = true;
            }
            if !saw_eq {
                if view.punct(p, b'<') {
                    angles = angles.saturating_add(1);
                } else if view.punct(p, b'>') && !view.after_pipe(p + 1)
                    && !(p > 0 && view.pair(p - 1, b'-', b'>')) && !(p > 0 && view.pair(p - 1, b'=', b'>')) {
                    angles = angles.saturating_sub(1);
                } else if view.punct(p, b',') && angles == 0 {
                    return p;
                }
            }
        }
        p += 1;
    }
    len.saturating_sub(1)
}

/// True when token `i` immediately follows a single `.` (not `..`), read in O(1) from `Tok::flags`.
#[inline]
pub(crate) fn is_method_at(view: &View<'_, '_>, i: usize) -> bool {
    view.tok(i).is_some_and(|t| t.after_dot())
}

/// Keep at most 256 preceding path segments. A generated path can contain
/// a rule trigger in every segment, each requesting a separate diagnostic span.
pub(crate) fn path_start(view: &View<'_, '_>, mut i: usize) -> usize {
    for _ in 0..256 {
        if i < 3 || !view.colons(i - 2) || view.path_ident(i - 3).is_none() {
            break;
        }
        i -= 3;
    }
    i
}

/// A qualified pipe target may start with an absolute path separator.
pub(crate) fn piped_path(view: &View<'_, '_>, owner: usize) -> bool {
    let start = path_start(view, owner);
    view.after_pipe(start) || (start >= 2 && view.colons(start - 2) && view.after_pipe(start - 2))
}

/// Candidate type angles share the lexer's delimiter index. Looking up
/// every opener in a comparison chain or nested type stays linear overall.
pub(crate) fn matching_angle_close(view: &View<'_, '_>, open: usize) -> Option<usize> {
    if !view.punct(open, b'<') {
        return None;
    }
    crate::loop_tokens::match_delim(view.match_pos, open)
}

/// True when token `i` is the declared name after `struct`, `enum`, `union`, `trait`, `mod`, `fn`,
/// `type`, or an alias target after `as` (read in O(1) from `Tok::flags`).
#[inline]
pub(crate) fn is_decl_name(view: &View<'_, '_>, i: usize) -> bool {
    view.tok(i).is_some_and(|t| t.is_decl_name())
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn law_suppression_stops_before_the_next_law() {
        for src in [
            "trait T { #[allow(blaze::legacy_proof_syntax)] law broken(): true law visible(): true; }",
            "trait T { #[allow(blaze::legacy_proof_syntax)] law broken<U>(x: U): check(x) law visible(): true; }",
            "trait T {
                 #[allow(blaze::legacy_proof_syntax)]
                 law broken(): check::<T
                 law visible(x: u8): x > 0;
             }",
        ] {
            assert_eq!(found(Rule::LegacyProofSyntax, src, FILE.in_blaze_edition()), [
                ("legacy-law", "law visible"),
            ], "{src}");
        }
        let src = "trait T { #[allow(blaze::async_await_in_edition)]
                   law hidden<U>(x: U): { let a = [x; 2]; valid(a) }.await;
                   law visible(): async {}; }";
        assert_eq!(found(Rule::AsyncAwaitInEdition, src, FILE.in_blaze_edition()), [
            ("async-block", "async {"),
        ]);
    }

    #[test]
    fn proof_suppression_ends_at_the_quotient_body() {
        let src = "#[allow(blaze::legacy_proof_syntax)] quotient Q { law a(): true; }
                   trait T { law b(): true; }";
        assert_eq!(found(Rule::LegacyProofSyntax, src, FILE.in_blaze_edition()), [
            ("legacy-law", "law b"),
        ]);
    }

    #[test]
    fn where_const_predicate_does_not_end_impl_suppression() {
        let src = "#[allow(blaze::legacy_proof_syntax)] impl<T> S<T> where const { small::<T>() } { spec fn f() {} }
                   spec fn visible() {}";
        assert_eq!(found(Rule::LegacyProofSyntax, src, FILE.in_blaze_edition()), [
            ("spec-fn", "spec fn visible"),
        ]);
    }

    #[test]
    fn effect_rows_inside_bounds_stay_in_the_header() {
        for src in [
            "#[allow(blaze::legacy_proof_syntax)] fn f<F: FnOnce() / {}>() { spec fn hidden() {} }",
            "#[allow(blaze::legacy_proof_syntax)] fn f<F: Fn() / {panic}, T>() { spec fn hidden() {} }",
            "#[allow(blaze::legacy_proof_syntax)] fn f<F: Fn() / {} + Send>() { spec fn hidden() {} }",
            "#[allow(blaze::legacy_proof_syntax)] trait T<F: Fn() / {}> { spec fn hidden(); }",
            "#[allow(blaze::legacy_proof_syntax)] trait T<F: FnOnce() / {} = fn()> { spec fn hidden(); }",
        ] {
            let text = crate::tests::fixture_text(format_args!("{src} spec fn visible() {{}}"));
            assert_eq!(found(Rule::LegacyProofSyntax, text.as_str(), FILE.in_blaze_edition()), [
                ("spec-fn", "spec fn visible"),
            ], "{src}");
        }
    }

    #[test]
    fn record_return_type_does_not_end_function_suppression() {
        for clause in ["", "where R: Copy", "/ {}", "using (alloc)", "requires(true)", "ensures(true)"] {
            let text = crate::tests::fixture_text(format_args!(
                "#[allow(blaze::async_await_in_edition)] fn f<R>(e: {{ ..R }}) -> {{ ..R }} {clause}
                 {{ let _ = async {{}}; e }} async fn visible() {{}}"
            ));
            assert_eq!(found(Rule::AsyncAwaitInEdition, text.as_str(), FILE.in_blaze_edition()), [
                ("async-fn", "async fn"),
            ], "{clause}");
        }
        let src = "trait T { #[allow(blaze::async_await_in_edition)] fn f<R>() -> { ..R }; async fn visible(); }";
        assert_eq!(found(Rule::AsyncAwaitInEdition, src, FILE.in_blaze_edition()), [
            ("async-fn", "async fn"),
        ]);
    }

    #[test]
    fn incomplete_generic_headers_cannot_suppress_siblings() {
        for src in [
            "#[allow(blaze::legacy_proof_syntax)] trait Broken<F: FnOnce() == fn()> { spec fn visible(); }",
            "#[allow(blaze::legacy_proof_syntax)] trait Broken<F: FnOnce() => fn()> { spec fn visible(); }",
            "#[allow(blaze::legacy_proof_syntax)] trait Broken<F: FnOnce() / {} == fn()> { spec fn visible(); }",
            "#[allow(blaze::legacy_proof_syntax)] trait Broken<T { spec fn visible(); }",
            "#[allow(blaze::legacy_proof_syntax)] fn broken<T() { spec fn visible() {} }",
            "#[allow(blaze::legacy_proof_syntax)] trait Broken<T trait Next<U> { spec fn visible(); }",
            "#[allow(blaze::legacy_proof_syntax)] struct Broken<T spec fn visible();",
            "#[allow(blaze::legacy_proof_syntax)] type Broken<T spec fn visible();",
            "#[allow(blaze::legacy_proof_syntax)] law broken<T spec fn visible();",
            "#[allow(blaze::legacy_proof_syntax)] impl<T struct Next { } spec fn visible() {}",
        ] {
            assert_eq!(found(Rule::LegacyProofSyntax, src, FILE.in_blaze_edition()), [
                ("spec-fn", "spec fn visible"),
            ], "{src}");
        }
    }

    #[test]
    fn large_generic_headers_keep_suppression_through_the_body_only() {
        use core::fmt::Write;

        for (head, tail) in [
            ("trait T", " { spec fn hidden(); }"),
            ("fn outer", "() { spec fn hidden() {} }"),
        ] {
            let mut src = blaze_own::FixedString::<32768>::new();
            assert!(src.write_fmt(format_args!("#[allow(blaze::legacy_proof_syntax)] {head}<")).is_ok());
            for i in 0..2049 {
                assert!(src.write_fmt(format_args!("T{i},")).is_ok());
            }
            assert!(src.write_str("F: Fn([u8; 1]) -> A<B>, X: C<{1}>>").is_ok());
            assert!(src.write_str(tail).is_ok());
            assert!(src.write_str(" spec fn visible() {}").is_ok());
            assert_eq!(found(Rule::LegacyProofSyntax, src.as_str(), FILE.in_blaze_edition()), [
                ("spec-fn", "spec fn visible"),
            ], "{head}");
        }
    }

    #[test]
    fn generic_defaults_do_not_end_the_annotated_item() {
        for src in [
            "#[allow(blaze::legacy_proof_syntax)] trait T<F: FnOnce() = fn()> {
                 law ok(): true;
             } trait U { law visible(): true; }",
            "#[allow(blaze::legacy_proof_syntax)] trait T<const N: usize = {1}> {
                 law ok(): true;
             } trait U { law visible(): true; }",
            "#[allow(blaze::legacy_proof_syntax)] trait T<F: Fn() -> A<B>, const N: usize = {1}> {
                 law ok(): true;
             } trait U { law visible(): true; }",
            "#[allow(blaze::legacy_proof_syntax)] struct S<const N: usize = {1}>;
             trait U { law visible(): true; }",
        ] {
            assert_eq!(found(Rule::LegacyProofSyntax, src, FILE.in_blaze_edition()), [
                ("legacy-law", "law visible"),
            ], "{src}");
        }
    }

    #[test]
    fn async_suppression_includes_continuations_but_stops_at_siblings() {
        let rule = Rule::AsyncAwaitInEdition;
        let scope = FILE.in_blaze_edition();
        for src in [
            "fn f() { #[allow(blaze::async_await_in_edition)] async move |x, y| { x.await } }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async || { x.await } }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {}.match { value => value }.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {}.match { value => 1 } + x.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {}.match { value => 1 } != x.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {}.match { value => 1 } & x.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async { x.await }.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async gen move {}?.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {} |> run(x.await); }",
        ] {
            assert!(found(rule, src, scope).is_empty(), "{src}");
        }
        for src in [
            "fn f() { #[allow(blaze::async_await_in_edition)] async {}.match { value => () } y.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {} (x.await); }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async gen move {} [x.await]; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {} &x.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {} ..x.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {}.match { value => 1 } (x.await); }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async {}.match { value => 1 } [x.await]; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async gen move {}.next().match { x => x }.await.match { x => () } y.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async move {} y.await; }",
            "fn f() { #[allow(blaze::async_await_in_edition)] async gen move {} y.await; }",
        ] {
            assert_eq!(found(rule, src, scope), [("postfix-await", ".await")], "{src}");
        }
    }

    #[test]
    fn postfix_match_preserves_the_enclosing_expectation() {
        let rule = Rule::UnwrapExpectInProd;
        for src in [
            "#[expect(blaze::unwrap_expect_in_prod)] #[blaze::reflect] pub comptime fn t() -> type using { a: A } { r.unwrap() } fn g() { s.expect(msg) }",
            "#[expect(blaze::unwrap_expect_in_prod)] machine M { state End; } fn g() { s.expect(msg) }",
            "fn f() { #[expect(blaze::unwrap_expect_in_prod)] inline for x in xs { r.unwrap(); } s.expect(msg); }",
            "fn f() { #[expect(blaze::unwrap_expect_in_prod)] let y = x.match { A => 0 } + r.unwrap(); s.expect(msg); }",
            "fn f() { #[expect(blaze::unwrap_expect_in_prod)] if x.match { A => true } { r.unwrap(); } s.expect(msg); }",
            "fn f() { #[expect(blaze::unwrap_expect_in_prod)] while x |> match { A => true } { r.unwrap(); } s.expect(msg); }",
            "fn f() { #[expect(blaze::unwrap_expect_in_prod)] x.match { A => r.unwrap() } s.expect(msg); }",
            "fn f() { #[expect(blaze::unwrap_expect_in_prod)] x == y |> match { true => r.unwrap() } s.expect(msg); }",
        ] {
            assert_eq!(found(rule, src, FILE.in_blaze_edition()), [(rule.name(), "expect")], "{src}");
        }
    }

    #[test]
    fn conditional_attributes_do_not_grant_unconditional_suppressions() {
        let rule = Rule::UncheckedNanPartialCmpSort;
        for src in [
            "#[cfg_attr(test, allow(blaze::unchecked_nan_partial_cmp_sort))]
             fn f(xs: &mut [f64]) { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "#![cfg_attr(any(), expect(blaze::unchecked_nan_partial_cmp_sort))]
             fn f(xs: &mut [f64]) { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "#[cfg_attr(feature = \"x\", cfg_attr(test, allow(blaze::unchecked_nan_partial_cmp_sort)))]
             fn f(xs: &mut [f64]) { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
        ] {
            assert_eq!(found(rule, src, FILE), [("unchecked-nan-partial-cmp-sort", "sort_by")], "{src}");
        }
    }

    #[test]
    fn suppressions_require_a_real_lint_attribute_and_end_at_the_target() {
        let src = r#"
            #[expect(blaze::clone_in_loop, reason = "generated")]
            make_items! {}
            #[custom(expect(blaze::clone_in_loop))]
            fn f(s: &String) { loop { let x = s.clone(); break; } }
        "#;
        assert!(found(Rule::CloneInLoop, src, FILE) == [("clone-in-loop", ".clone()")]);
    }
}
