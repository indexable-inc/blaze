//! Request-local body demand. The outline walk operates on base names. Only production
//! tasks, with their concrete views and source keys, enter the final partition.
use super::{Frame, Kind, Name, Planned, SVec, SharedAlloc};
use blaze_ids::ContentId;
use crate::lazy_demand::is_rust_keyword;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DeferredReason {
    Dependency,
    ColdTarget,
    ExportWalk,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct DeferredBody {
    pub(super) name: Name,
    pub(super) file: Name,
    pub(super) source: ContentId,
    pub(super) reason: DeferredReason,
}

pub(super) struct DemandPlan<'a> {
    /// The entry and soundness seeds, before following references.
    pub(super) roots: SVec<'a, Name>,
    /// Every retained body is a direct scheduler root, including transitive callees.
    pub(super) reachable: SVec<'a, Name>,
    pub(super) deferred: SVec<'a, DeferredBody>,
}

impl<'a> DemandPlan<'a> {
    pub(super) fn from_tasks(
        planned: &[Planned],
        alloc: SharedAlloc<'a>,
        classify: impl Fn(&Planned) -> (bool, Option<DeferredReason>),
    ) -> Self {
        let mut roots = SVec::new_in(alloc);
        let mut reachable = SVec::new_in(alloc);
        let mut deferred = SVec::new_in(alloc);
        for task in planned.iter().filter(|task| task.name.kind == Kind::BodyCheck) {
            let (root, reason) = classify(task);
            if let Some(reason) = reason {
                deferred.push(DeferredBody { name: task.name, file: task.file, source: task.source, reason });
            } else {
                reachable.push(task.name);
                if root {
                    roots.push(task.name);
                }
            }
        }
        roots.sort_unstable();
        roots.dedup();
        reachable.sort_unstable();
        reachable.dedup();
        deferred.sort_unstable_by_key(|body| body.name);
        deferred.dedup_by_key(|body| body.name);
        Self { roots, reachable, deferred }
    }

    pub(super) fn skipped(&self) -> (u32, u32) {
        let mut deps = 0u32;
        let mut target = 0u32;
        for body in &self.deferred {
            match body.reason {
                DeferredReason::Dependency => deps = deps.saturating_add(1),
                DeferredReason::ColdTarget | DeferredReason::ExportWalk => target = target.saturating_add(1),
            }
        }
        (deps, target)
    }
}

/// One outlined source file handed into the pure sans-IO reachability core
/// ([`compute_reachable_body_names`]).
pub(super) struct ReachableSourceFile<'a> {
    pub(super) name: Name,
    pub(super) path: &'a str,
    pub(super) view: blaze_surface::FileItemsView<'a>,
    pub(super) text: &'a str,
    /// Sorted base `Kind::BodyCheck` part names emitted by this file's outline.
    pub(super) body_parts: &'a [Name],
}

/// Pure sans-IO result of [`compute_reachable_body_names`].
pub(super) struct ReachablePlan<'a> {
    pub(super) root_bases: blaze_own::Vec<Name, &'a Frame>,
    /// Sorted, deduplicated base `Kind::BodyCheck` names reachable from entry + soundness roots.
    pub(super) reachable_bases: blaze_own::Vec<Name, &'a Frame>,
    /// Sorted, deduplicated set of ALL base `Kind::BodyCheck` names positively mapped to an
    /// outline item. Any planned task whose base name is absent from `mapped_bases` is retained
    /// conservatively (fail-closed — only positively-mapped unreachable items are pruned).
    pub(super) mapped_bases: blaze_own::Vec<Name, &'a Frame>,
}

/// Traits whose methods can be invoked implicitly by the compiler (drop glue, operators,
/// indexing, deref, formatting, closures, futures, iterators, `?`, global allocator, coercion)
/// without their method name appearing in the caller's tokens.
#[inline]
fn is_implicit_trait(name: &str) -> bool {
    matches!(
        name,
        "Drop" | "DropWith" | "Deref" | "DerefMut" | "Index" | "IndexMut"
            | "Fn" | "FnMut" | "FnOnce" | "AsyncFn" | "AsyncFnMut" | "AsyncFnOnce"
            | "Future" | "IntoFuture" | "Iterator" | "IntoIterator"
            | "Try" | "FromResidual" | "Termination"
            | "Display" | "Debug" | "LowerHex" | "UpperHex" | "Octal" | "Binary"
            | "Pointer" | "LowerExp" | "UpperExp"
            | "PartialEq" | "Eq" | "PartialOrd" | "Ord" | "Hash"
            | "Add" | "Sub" | "Mul" | "Div" | "Rem" | "Neg" | "Not"
            | "BitAnd" | "BitOr" | "BitXor" | "Shl" | "Shr"
            | "AddAssign" | "SubAssign" | "MulAssign" | "DivAssign" | "RemAssign"
            | "BitAndAssign" | "BitOrAssign" | "BitXorAssign" | "ShlAssign" | "ShrAssign"
            | "From" | "Into" | "TryFrom" | "TryInto" | "AsRef" | "AsMut"
            | "Borrow" | "BorrowMut" | "Clone" | "Copy" | "Default" | "Error"
            | "GlobalAlloc" | "Allocator" | "Write" | "Read"
            | "CoerceUnsized" | "DispatchFromDyn"
    )
}

#[inline]
fn is_soundness_attr_name(name: &str, multi_segment: bool) -> bool {
    matches!(
        name,
        "start" | "no_mangle" | "export_name" | "used" | "link_section" | "linkage"
            | "global_allocator" | "panic_handler" | "alloc_error_handler"
            | "lang" | "rustc_std_internal_symbol" | "ctor" | "dtor"
    ) || (multi_segment && matches!(name, "main" | "entry"))
}

/// Recursively walks comma-separated attribute meta items inside `#[...]`, `unsafe(...)`, and
/// `cfg_attr(<pred>, ...)` (to arbitrary nesting depth) to detect linker/runtime soundness roots.
fn attr_meta_list_has_soundness_root(tokens: &[(blaze_lex::TokenKind, &str)]) -> bool {
    use blaze_lex::TokenKind;
    let mut start = 0usize;
    let mut depth = 0u32;
    let mut idx = 0usize;
    while idx <= tokens.len() {
        let at_split = if idx == tokens.len() {
            true
        } else {
            match tokens[idx].0 {
                TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                    depth += 1;
                    false
                }
                TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                    depth = depth.saturating_sub(1);
                    false
                }
                TokenKind::Comma if depth == 0 => true,
                _ => false,
            }
        };
        if at_split {
            let item = &tokens[start..idx];
            if attr_meta_item_has_soundness_root(item) {
                return true;
            }
            start = idx + 1;
        }
        idx += 1;
    }
    false
}

fn attr_meta_item_has_soundness_root(item: &[(blaze_lex::TokenKind, &str)]) -> bool {
    use blaze_lex::TokenKind;
    if item.is_empty() {
        return false;
    }
    let mut pos = 0usize;
    let mut last_seg: Option<&str> = None;
    let mut multi_seg = false;
    while pos < item.len() {
        match item[pos] {
            (TokenKind::Ident | TokenKind::RawIdent, word) => {
                let ident = word.strip_prefix("r#").unwrap_or(word);
                last_seg = Some(ident);
                pos += 1;
            }
            (TokenKind::Colon, _) => {
                if last_seg.is_some() {
                    multi_seg = true;
                }
                pos += 1;
            }
            _ => break,
        }
    }
    let Some(seg) = last_seg else {
        return false;
    };
    if is_soundness_attr_name(seg, multi_seg) {
        return true;
    }
    if multi_seg || !matches!(seg, "unsafe" | "cfg_attr") {
        return false;
    }
    if !matches!(item.get(pos), Some((TokenKind::OpenParen, _))) {
        return false;
    }
    let inner_start = pos + 1;
    let mut depth = 1u32;
    let mut scan = inner_start;
    let mut inner_end = item.len();
    while scan < item.len() {
        match item[scan].0 {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => depth += 1,
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    inner_end = scan;
                    break;
                }
            }
            _ => {}
        }
        scan += 1;
    }
    let inner = &item[inner_start..inner_end];
    if seg == "unsafe" {
        return attr_meta_list_has_soundness_root(inner);
    }
    // `cfg_attr(<predicate>, <attr1>, <attr2>, ...)`: skip the predicate up to the first depth-0 comma.
    let mut pdepth = 0u32;
    for (at, &(kind, _)) in inner.iter().enumerate() {
        match kind {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => pdepth += 1,
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                pdepth = pdepth.saturating_sub(1);
            }
            TokenKind::Comma if pdepth == 0 => {
                return attr_meta_list_has_soundness_root(&inner[at + 1..]);
            }
            _ => {}
        }
    }
    false
}

/// Returns `true` when an outer attribute marks a linker/runtime soundness root (`#[start]`,
/// `#[no_mangle]`, `#[export_name]`, `#[used]`, `#[link_section]`, `#[global_allocator]`,
/// `#[panic_handler]`, `#[alloc_error_handler]`, `#[lang]`, `#[ctor]`, `#[dtor]`,
/// `#[unsafe(no_mangle)]`, arbitrarily nested `#[cfg_attr(..., cfg_attr(..., unsafe(no_mangle)))]`,
/// or `#[tokio::main]` / `#[blaze::entry]`).
pub(super) fn is_soundness_root_attr(attr_text: &str, frame: &Frame) -> bool {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
    let mut tokens: blaze_own::Vec<(TokenKind, &str), &Frame> = blaze_own::Vec::new_in(frame);
    let mut pos = 0usize;
    for tok in tokenize(attr_text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let len = usize::try_from(tok.len).unwrap_or(0);
        pos = pos.saturating_add(len);
        if matches!(tok.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        if let Some(word) = attr_text.get(start..pos) {
            tokens.push((tok.kind, word));
        }
    }
    let slice = tokens.as_slice();
    let Some(open) = slice.iter().position(|&(k, _)| k == TokenKind::OpenBracket) else {
        return attr_meta_list_has_soundness_root(slice);
    };
    let Some(close) = slice.iter().rposition(|&(k, _)| k == TokenKind::CloseBracket) else {
        return attr_meta_list_has_soundness_root(&slice[open + 1..]);
    };
    if close <= open {
        return false;
    }
    attr_meta_list_has_soundness_root(&slice[open + 1..close])
}

#[inline]
fn is_ident_start_char(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

#[inline]
fn is_ident_continue_char(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

/// Extracts Rust 2021+ implicit format-string identifier captures (`"{IDENT}"`, `"{CAFÉ:?}"`)
/// AND width/precision `$`-parameter captures (`"{:WIDTH$}"`, `"{:.PREC$}"`) from a string
/// literal without heap allocation.
pub(super) fn scan_format_captures<'a>(lit: &'a str, emit: &mut impl FnMut(&'a str)) {
    let bytes = lit.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            if bytes.get(i + 1) == Some(&b'{') {
                i += 2;
                continue;
            }
            let inner_start = i + 1;
            let mut end = inner_start;
            while end < bytes.len() && bytes[end] != b'}' {
                end += 1;
            }
            if end < bytes.len()
                && let Some(inner) = lit.get(inner_start..end)
            {
                let (arg_part, spec_part) = match inner.find(':') {
                    Some(colon) => (&inner[..colon], Some(&inner[colon + 1..])),
                    None => (inner, None),
                };
                // Format captures spell raw identifiers without their r# prefix.
                let mut arg_chars = arg_part.chars();
                if let Some(first) = arg_chars.next()
                    && is_ident_start_char(first)
                    && arg_chars.all(is_ident_continue_char)
                {
                    emit(arg_part);
                }
                if let Some(spec) = spec_part {
                    // Scan for `<ident>$` width/precision parameter captures (e.g. `WIDTH$`, `.PREC$`).
                    let mut chars = spec.char_indices().peekable();
                    while let Some((start_idx, ch)) = chars.next() {
                        if is_ident_start_char(ch) {
                            let mut stop_idx = start_idx + ch.len_utf8();
                            while let Some(&(next_idx, next_ch)) = chars.peek() {
                                if is_ident_continue_char(next_ch) {
                                    stop_idx = next_idx + next_ch.len_utf8();
                                    chars.next();
                                } else {
                                    break;
                                }
                            }
                            if matches!(chars.peek(), Some(&(_, '$')))
                                && let Some(ident) = spec.get(start_idx..stop_idx)
                            {
                                emit(ident);
                            }
                        }
                    }
                }
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
}

/// Zero-allocation streaming identifier extractor over a Rust source slice (`blaze_lex::tokenize`).
/// Automatically skips comments and whitespace while capturing raw idents and format captures.
fn scan_idents_in_slice<'a>(slice: &'a str, emit: &mut impl FnMut(&'a str)) {
    use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
    let mut pos = 0usize;
    for tok in tokenize(slice, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let len = usize::try_from(tok.len).unwrap_or(0);
        pos = pos.saturating_add(len);
        match tok.kind {
            TokenKind::Ident => {
                if let Some(word) = slice.get(start..pos)
                    && !is_rust_keyword(word)
                {
                    emit(word);
                }
            }
            TokenKind::RawIdent => {
                if let Some(word) = slice.get(start..pos) {
                    let unraw = word.strip_prefix("r#").unwrap_or(word);
                    if !unraw.is_empty() {
                        emit(unraw);
                    }
                }
            }
            TokenKind::Literal { kind: LiteralKind::Str { .. } | LiteralKind::RawStr { .. }, .. } => {
                if let Some(word) = slice.get(start..pos) {
                    scan_format_captures(word, emit);
                }
            }
            _ => {}
        }
    }
}

/// Extracts `orig as alias` rename edges from a `use` item's text into `aliases` as `(alias, orig)`.
fn extract_use_aliases<'a>(use_text: &'a str, aliases: &mut blaze_own::Vec<(&'a str, &'a str), &Frame>) {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
    let mut pos = 0usize;
    let mut prev_ident: Option<&'a str> = None;
    let mut saw_as = false;
    for tok in tokenize(use_text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let len = usize::try_from(tok.len).unwrap_or(0);
        pos = pos.saturating_add(len);
        match tok.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => continue,
            TokenKind::Ident | TokenKind::RawIdent => {
                let Some(word) = use_text.get(start..pos) else { continue };
                if saw_as {
                    if let Some(orig) = prev_ident.take()
                        && word != "_"
                        && !is_rust_keyword(word)
                        && !is_rust_keyword(orig)
                    {
                        // Check keywords before stripping r# so raw names remain valid on either side.
                        aliases.push((blaze_scope::task::unraw(word), blaze_scope::task::unraw(orig)));
                    }
                    saw_as = false;
                } else if word == "as" {
                    saw_as = true;
                } else {
                    prev_ident = Some(word);
                }
            }
            _ => {
                saw_as = false;
                if matches!(tok.kind, TokenKind::Comma | TokenKind::Semi | TokenKind::OpenBrace | TokenKind::CloseBrace) {
                    prev_ident = None;
                }
            }
        }
    }
}

pub(super) struct ParsedImplHeader<'a> {
    pub(super) trait_name: Option<&'a str>,
    pub(super) uncertain: bool,
}

#[inline]
fn is_arrow_gt(tokens: &[(blaze_lex::TokenKind, &str)], at: usize) -> bool {
    at > 0 && matches!(tokens[at - 1].0, blaze_lex::TokenKind::Minus | blaze_lex::TokenKind::Eq)
}

#[inline]
fn is_path_prefix(tokens: &[(blaze_lex::TokenKind, &str)], at: usize) -> bool {
    matches!(tokens.get(at + 1), Some((blaze_lex::TokenKind::Colon, _)))
        && matches!(tokens.get(at + 2), Some((blaze_lex::TokenKind::Colon, _)))
}

/// Parses an `impl` header (`impl<...> [Trait<...> for] SelfTy<...> [where ...]`), returning
/// `ParsedImplHeader` (with `trait_name` and fail-closed `uncertain` flag) and pushing every
/// concrete non-keyword, non-generic-param, non-module-prefix type identifier mentioned in the
/// `Self` type or trait generic arguments into `header_types`.
pub(super) fn parse_impl_header<'a>(
    sig: &'a str,
    header_types: &mut blaze_own::Vec<&'a str, &Frame>,
    frame: &Frame,
) -> ParsedImplHeader<'a> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
    let mut tokens: blaze_own::Vec<(TokenKind, &'a str), &Frame> = blaze_own::Vec::new_in(frame);
    let mut pos = 0usize;
    for tok in tokenize(sig, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let len = usize::try_from(tok.len).unwrap_or(0);
        pos = pos.saturating_add(len);
        if matches!(tok.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        if let Some(word) = sig.get(start..pos) {
            tokens.push((tok.kind, word));
        }
    }
    let slice = tokens.as_slice();
    let mut idx = 0usize;
    let mut bracket_depth = 0u32;
    let mut found_impl = false;
    while idx < slice.len() {
        match slice[idx] {
            (TokenKind::OpenBracket, _) => bracket_depth += 1,
            (TokenKind::CloseBracket, _) => bracket_depth = bracket_depth.saturating_sub(1),
            (TokenKind::Ident, "impl") if bracket_depth == 0 => {
                found_impl = true;
                idx += 1;
                break;
            }
            _ => {}
        }
        idx += 1;
    }
    if !found_impl {
        return ParsedImplHeader { trait_name: None, uncertain: true };
    }
    let mut generic_params: blaze_own::Vec<&'a str, &Frame> = blaze_own::Vec::new_in(frame);
    let mut uncertain = false;
    if matches!(slice.get(idx), Some((TokenKind::Lt, _))) {
        let mut depth = 0u32;
        let mut paren_depth = 0u32;
        let mut expect_param = true;
        while idx < slice.len() {
            match slice[idx] {
                (TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace, _) => paren_depth += 1,
                (TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace, _) => {
                    paren_depth = paren_depth.saturating_sub(1);
                }
                (TokenKind::Lt, _) if paren_depth == 0 => {
                    depth += 1;
                    if depth == 1 {
                        expect_param = true;
                    }
                }
                (TokenKind::Gt, _) if paren_depth == 0 && !is_arrow_gt(slice, idx) => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        idx += 1;
                        break;
                    }
                }
                (TokenKind::Comma, _) if depth == 1 && paren_depth == 0 => {
                    expect_param = true;
                }
                (TokenKind::Colon | TokenKind::Eq, _) if depth == 1 && paren_depth == 0 => {
                    expect_param = false;
                }
                (TokenKind::Ident | TokenKind::RawIdent, word) if depth == 1 && paren_depth == 0 && expect_param => {
                    if word != "const" {
                        generic_params.push(blaze_scope::task::unraw(word));
                        expect_param = false;
                    }
                }
                _ => {}
            }
            idx += 1;
        }
        if depth != 0 || paren_depth != 0 {
            uncertain = true;
        }
    }
    let head_start = idx;
    let mut head_end = slice.len();
    let mut for_at: Option<usize> = None;
    let mut depth = 0u32;
    for at in head_start..slice.len() {
        match slice[at] {
            (TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace, _) => depth += 1,
            (TokenKind::Gt, _) if !is_arrow_gt(slice, at) => depth = depth.saturating_sub(1),
            (TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace, _) => {
                depth = depth.saturating_sub(1);
            }
            (TokenKind::Ident, "where") if depth == 0 => {
                head_end = at;
                break;
            }
            (TokenKind::Ident, "for") if depth == 0 && for_at.is_none() => {
                for_at = Some(at);
            }
            _ => {}
        }
    }
    if depth != 0 {
        uncertain = true;
    }
    let trait_name = for_at.and_then(|for_idx| {
        let mut d = 0u32;
        let mut last = None;
        for at in head_start..for_idx {
            match slice[at] {
                (TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace, _) => d += 1,
                (TokenKind::Gt, _) if !is_arrow_gt(slice, at) => d = d.saturating_sub(1),
                (TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace, _) => {
                    d = d.saturating_sub(1);
                }
                (TokenKind::Ident | TokenKind::RawIdent, word) if d == 0 => {
                    if !is_rust_keyword(word) {
                        last = Some(blaze_scope::task::unraw(word));
                    }
                }
                _ => {}
            }
        }
        last
    });
    let mut push_type_ident = |at: usize, word: &'a str| {
        if is_path_prefix(slice, at) {
            return;
        }
        let ident = blaze_scope::task::unraw(word);
        if !is_rust_keyword(word)
            && !generic_params.iter().any(|&p| p == ident)
            && trait_name != Some(ident)
            && !header_types.iter().any(|&t| t == ident)
        {
            header_types.push(ident);
        }
    };
    if let Some(for_idx) = for_at {
        // Collect concrete type arguments inside trait `<...>` (never module prefixes like `std::fmt`).
        let mut d = 0u32;
        for at in head_start..for_idx {
            match slice[at] {
                (TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace, _) => d += 1,
                (TokenKind::Gt, _) if !is_arrow_gt(slice, at) => d = d.saturating_sub(1),
                (TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace, _) => {
                    d = d.saturating_sub(1);
                }
                (TokenKind::Ident | TokenKind::RawIdent, word) if d > 0 => push_type_ident(at, word),
                _ => {}
            }
        }
        // Collect concrete type identifiers in the `Self` type (`for_idx + 1 .. head_end`).
        for at in (for_idx + 1)..head_end {
            if matches!(slice[at].0, TokenKind::Ident | TokenKind::RawIdent) {
                push_type_ident(at, slice[at].1);
            }
        }
    } else {
        for at in head_start..head_end {
            if matches!(slice[at].0, TokenKind::Ident | TokenKind::RawIdent) {
                push_type_ident(at, slice[at].1);
            }
        }
    }
    ParsedImplHeader { trait_name, uncertain }
}

#[inline]
fn range_in_sorted_by_key<'index, 'src, V>(
    slice: &'index [(&'src str, V)],
    key: &str,
) -> &'index [(&'src str, V)] {
    let lo = slice.partition_point(|&(k, _)| k < key);
    let hi = slice.partition_point(|&(k, _)| k <= key);
    &slice[lo..hi]
}

/// Pure sans-IO demand-driven BFS/Kahn reachability core (Rule 14): computes the exact set of
/// base `Kind::BodyCheck` names in `files` transitively reachable from `entry_root` + `entry_items`
/// and all runtime/linker soundness roots (`#[start]`, `#[no_mangle]`, `#[export_name]`,
/// `#[used]`, `#[link_section]`, `#[global_allocator]`, `#[panic_handler]`,
/// `#[alloc_error_handler]`, `#[lang]`, anonymous `const _`, and macro-call expansions).
///
/// Unreachable function/const/static bodies are NEVER lexed (only their `FileItemsView` headers
/// are indexed, hitting `O(reachable_bytes + item_headers)`). Returns `None` (fail-closed) when
/// `files` contain `BodyCheck` items yet zero entry/soundness roots were identified.
pub(super) fn compute_reachable_body_names<'a, 'f>(
    files: &[ReachableSourceFile<'a>],
    entry_root: &str,
    entry_items: &[&str],
    frame: &'f Frame,
) -> Option<ReachablePlan<'f>> {
    use blaze_surface::{Item, ItemIndex, ItemKind};

    struct Node<'a> {
        file_idx: usize,
        item: Item,
        name: &'a str,
        parent: Option<usize>,
        end_node: usize,
        base_body_name: Option<Name>,
    }

    struct ImplInfo<'a> {
        node_id: usize,
        trait_name: Option<&'a str>,
        implicit_trait: bool,
        has_local_type: bool,
        has_member_macro: bool,
    }

    let entry_file_name = Name::file(entry_root.as_bytes());
    let total_entries: usize = files.iter().map(|f| f.view.len()).sum();
    let mut nodes: blaze_own::Vec<Node<'a>, &'f Frame> = blaze_own::Vec::with_capacity_in(total_entries, frame);
    let mut by_ident: blaze_own::Vec<(&'a str, usize), &'f Frame> = blaze_own::Vec::with_capacity_in(total_entries, frame);
    let mut defined_types: blaze_own::BTreeSet<&'a str, &'f Frame> = blaze_own::BTreeSet::new_in(frame);
    let mut use_aliases: blaze_own::Vec<(&'a str, &'a str), &'f Frame> = blaze_own::Vec::new_in(frame);
    let mut impl_nodes: blaze_own::Vec<usize, &'f Frame> = blaze_own::Vec::with_capacity_in(total_entries, frame);
    let mut mapped_bases: blaze_own::Vec<Name, &'f Frame> = blaze_own::Vec::with_capacity_in(total_entries, frame);

    // Step A: Build item table & symbol indexes from `FileItemsView` headers (0 body lexing!).
    for (fi, file) in files.iter().enumerate() {
        let base_node = nodes.len();
        for (raw_idx, entry) in file.view.items().enumerate() {
            let item_idx = ItemIndex(u32::try_from(raw_idx).unwrap_or(u32::MAX));
            let item = entry.item;
            let unraw = blaze_scope::task::unraw(entry.name);
            let parent = item.parent.map(|p| base_node + p.at());
            let end_node = base_node + item.end.at();
            let base_body_name = if !file.body_parts.is_empty()
                && (crate::work::checked_body_view(file.view, &item).is_some()
                    || crate::work::expansion_entry_view(file.view, &item, file.text))
            {
                let candidate = crate::work::body_name_from_chain(
                    file.name,
                    crate::signature::stored_chain(file.view, item_idx),
                );
                if file.body_parts.binary_search(&candidate).is_ok() {
                    mapped_bases.push(candidate);
                    Some(candidate)
                } else {
                    None
                }
            } else {
                None
            };
            let node_id = nodes.len();
            nodes.push(Node {
                file_idx: fi,
                item,
                name: unraw,
                parent,
                end_node,
                base_body_name,
            });
            match item.kind() {
                ItemKind::Function
                | ItemKind::Const
                | ItemKind::Static
                | ItemKind::Struct
                | ItemKind::Enum
                | ItemKind::Union
                | ItemKind::TypeAlias
                | ItemKind::Trait
                | ItemKind::TraitAlias
                | ItemKind::MacroRules
                | ItemKind::Macro2 => {
                    if !unraw.is_empty() {
                        by_ident.push((unraw, node_id));
                    }
                    if matches!(item.kind(), ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::TypeAlias)
                        && !unraw.is_empty()
                    {
                        defined_types.insert(unraw);
                    }
                }
                ItemKind::Variant => {
                    if let Some(enum_node) = parent.filter(|_| !unraw.is_empty()) {
                        by_ident.push((unraw, enum_node));
                    }
                }
                ItemKind::Impl => {
                    impl_nodes.push(node_id);
                }
                ItemKind::Use => {
                    if let Some(use_slice) = item.range.get(file.text) {
                        extract_use_aliases(use_slice, &mut use_aliases);
                    }
                }
                _ => {}
            }
        }
    }
    mapped_bases.sort_unstable();
    mapped_bases.dedup();
    if mapped_bases.is_empty() {
        return Some(ReachablePlan {
            root_bases: blaze_own::Vec::new_in(frame),
            reachable_bases: blaze_own::Vec::new_in(frame),
            mapped_bases,
        });
    }

    by_ident.sort_unstable();
    by_ident.dedup();
    use_aliases.sort_unstable();
    use_aliases.dedup();

    // Index `impl` blocks by header type/trait names (lexing ONLY the tiny impl signature!),
    // resolving trait aliases through `use_aliases` so `use core::ops::Drop as Cleanup; impl Cleanup for Guard`
    // is still classified as an implicit trait.
    let mut impl_infos: blaze_own::Vec<ImplInfo<'a>, &'f Frame> = blaze_own::Vec::with_capacity_in(impl_nodes.len(), frame);
    let mut impls_by_type: blaze_own::Vec<(&'a str, usize), &'f Frame> = blaze_own::Vec::new_in(frame);
    let mut impls_by_trait: blaze_own::Vec<(&'a str, usize), &'f Frame> = blaze_own::Vec::with_capacity_in(impl_nodes.len(), frame);
    let mut header_types: blaze_own::Vec<&'a str, &'f Frame> = blaze_own::Vec::new_in(frame);
    let mut alias_stack: blaze_own::Vec<&'a str, &'f Frame> = blaze_own::Vec::with_capacity_in(use_aliases.len() + 1, frame);
    let mut alias_seen: blaze_own::BTreeSet<&'a str, &'f Frame> = blaze_own::BTreeSet::new_in(frame);
    for &node_id in impl_nodes.iter() {
        let node = &nodes[node_id];
        let file = &files[node.file_idx];
        let sig_slice = node.item.in_file(node.item.signature).get(file.text).unwrap_or("");
        header_types.clear();
        let parsed = parse_impl_header(sig_slice, &mut header_types, frame);
        let trait_name = parsed.trait_name;
        let impl_idx = impl_infos.len();
        let mut implicit_trait = parsed.uncertain;
        if let Some(tr) = trait_name {
            alias_stack.clear();
            alias_seen.clear();
            alias_stack.push(tr);
            while let Some(cur) = alias_stack.pop() {
                if !alias_seen.insert(cur) {
                    continue;
                }
                impls_by_trait.push((cur, impl_idx));
                if is_implicit_trait(cur) {
                    implicit_trait = true;
                }
                for &(_, orig) in range_in_sorted_by_key(use_aliases.as_slice(), cur) {
                    alias_stack.push(orig);
                }
            }
        }
        let has_member_macro = (node_id + 1..node.end_node.min(nodes.len()))
            .any(|child| nodes[child].item.kind() == ItemKind::MacroCall && nodes[child].base_body_name.is_some());
        let mut has_local_type = false;
        for &ty_ident in header_types.iter() {
            if defined_types.contains(ty_ident) {
                has_local_type = true;
            }
            impls_by_type.push((ty_ident, impl_idx));
        }
        impl_infos.push(ImplInfo {
            node_id,
            trait_name,
            implicit_trait,
            has_local_type,
            has_member_macro,
        });
    }

    impls_by_type.sort_unstable();
    impls_by_type.dedup();
    impls_by_trait.sort_unstable();
    impls_by_trait.dedup();

    // Step B: Seed Wave 0 (entry points + linker/runtime soundness roots).
    let mut visited_nodes = blaze_own::Vec::from_elem_in(false, nodes.len(), frame);
    let mut activated_impls = blaze_own::Vec::from_elem_in(false, impl_infos.len(), frame);
    // Maintain the inverse join as each type is reached. Trait activation then
    // needs one bit per impl instead of revisiting every type edge.
    let mut has_reached_type = blaze_own::Vec::from_elem_in(false, impl_infos.len(), frame);
    let mut visited_idents: blaze_own::BTreeSet<&'a str, &'f Frame> = blaze_own::BTreeSet::new_in(frame);
    let mut reached_types: blaze_own::BTreeSet<&'a str, &'f Frame> = blaze_own::BTreeSet::new_in(frame);
    let mut reached_traits: blaze_own::BTreeSet<&'a str, &'f Frame> = blaze_own::BTreeSet::new_in(frame);
    let mut frontier: blaze_own::Vec<usize, &'f Frame> = blaze_own::Vec::with_capacity_in(nodes.len(), frame);
    let mut next_frontier: blaze_own::Vec<usize, &'f Frame> = blaze_own::Vec::with_capacity_in(nodes.len(), frame);
    let mut pending_idents: blaze_own::Vec<&'a str, &'f Frame> = blaze_own::Vec::new_in(frame);

    let seed_node = |node_id: usize, visited_nodes: &mut [bool], frontier: &mut blaze_own::Vec<usize, &'f Frame>| {
        if let Some(slot) = visited_nodes.get_mut(node_id).filter(|slot| !**slot) {
            *slot = true;
            frontier.push(node_id);
        }
    };

    let activate_impl = |impl_idx: usize,
                         impl_infos: &[ImplInfo<'a>],
                         nodes: &[Node<'a>],
                         activated_impls: &mut [bool],
                         visited_nodes: &mut [bool],
                         target_frontier: &mut blaze_own::Vec<usize, &'f Frame>| {
        if activated_impls[impl_idx] {
            return;
        }
        activated_impls[impl_idx] = true;
        let impl_node = impl_infos[impl_idx].node_id;
        let end = nodes[impl_node].end_node.min(nodes.len());
        if !visited_nodes[impl_node] {
            visited_nodes[impl_node] = true;
            target_frontier.push(impl_node);
        }
        for child in (impl_node + 1)..end {
            if nodes[child].base_body_name.is_some() && !visited_nodes[child] {
                visited_nodes[child] = true;
                target_frontier.push(child);
            }
        }
    };

    let mut entry_items = blaze_own::Vec::from_slice_in(entry_items, frame);
    entry_items.sort_unstable();
    let mut entry_file_has_bodies = false;
    let mut entry_fn_seeded = false;
    for (node_id, node) in nodes.iter().enumerate() {
        let file = &files[node.file_idx];
        let is_entry_file = file.name == entry_file_name || file.path == entry_root;
        if is_entry_file && node.base_body_name.is_some() {
            entry_file_has_bodies = true;
        }
        let mut is_root = false;
        if is_entry_file
            && node.item.kind() == ItemKind::Function
            && entry_items.binary_search(&node.name).is_ok()
            && node.parent.is_none_or(|p| nodes[p].item.kind() == ItemKind::Module)
        {
            is_root = true;
            entry_fn_seeded = true;
        }
        if !is_root && node.base_body_name.is_some() {
            let has_root_attr = file.view.attrs(&node.item).any(|attr| {
                !attr.inner
                    && !matches!(attr.kind, blaze_surface::AttrKind::Doc | blaze_surface::AttrKind::Cfg)
                    && is_soundness_root_attr(node.item.text(file.text, attr.range), frame)
            });
            let is_anon_const = node.item.kind() == ItemKind::Const && node.item.name.is_none();
            let is_macro_call = node.item.kind() == ItemKind::MacroCall;
            if has_root_attr || is_anon_const || is_macro_call {
                is_root = true;
            }
        }
        if is_root {
            seed_node(node_id, visited_nodes.as_mut_slice(), &mut frontier);
        }
    }

    // Handle re-exported entry point in `entry_root` independently of attribute roots
    // (e.g. `mod inner; pub use inner::entry as alias; pub use alias as main;`), following
    // alias chains to a fixed point.
    if !entry_fn_seeded {
        for node in nodes.iter() {
            let file = &files[node.file_idx];
            if (file.name != entry_file_name && file.path != entry_root) || node.item.kind() != ItemKind::Use {
                continue;
            }
            if let Some(use_slice) = node.item.range.get(file.text) {
                scan_idents_in_slice(use_slice, &mut |ident| {
                    if entry_items.binary_search(&ident).is_ok() {
                        pending_idents.push(ident);
                    }
                });
            }
        }
        alias_seen.clear();
        for &seed_ident in pending_idents.iter() {
            alias_stack.clear();
            alias_stack.push(seed_ident);
            while let Some(ident) = alias_stack.pop() {
                if !alias_seen.insert(ident) {
                    continue;
                }
                for &(_, orig) in range_in_sorted_by_key(use_aliases.as_slice(), ident) {
                    alias_stack.push(orig);
                }
                for &(_, target) in range_in_sorted_by_key(by_ident.as_slice(), ident) {
                    seed_node(target, visited_nodes.as_mut_slice(), &mut frontier);
                }
            }
        }
        pending_idents.clear();
    }

    for (impl_idx, info) in impl_infos.iter().enumerate() {
        if info.implicit_trait && !info.has_local_type {
            activate_impl(
                impl_idx,
                impl_infos.as_slice(),
                nodes.as_slice(),
                activated_impls.as_mut_slice(),
                visited_nodes.as_mut_slice(),
                &mut frontier,
            );
        }
    }

    if frontier.is_empty() && entry_file_has_bodies {
        return None;
    }

    let mut root_bases = blaze_own::Vec::new_in(frame);
    root_bases.extend(frontier.iter().filter_map(|&id| nodes[id].base_body_name));
    root_bases.sort_unstable();
    root_bases.dedup();

    // Step C: BFS / Kahn frontier waves (lazy lexing of reached items ONLY!).
    while !frontier.is_empty() {
        next_frontier.clear();
        pending_idents.clear();

        for &node_id in frontier.iter() {
            let node = &nodes[node_id];
            let file = &files[node.file_idx];

            if let Some(parent_id) = node.parent {
                if nodes[parent_id].item.kind() == ItemKind::Impl && !visited_nodes[parent_id] {
                    visited_nodes[parent_id] = true;
                    next_frontier.push(parent_id);
                }
            }

            match node.item.kind() {
                ItemKind::Impl => {
                    let sig_slice = node.item.in_file(node.item.signature).get(file.text).unwrap_or("");
                    scan_idents_in_slice(sig_slice, &mut |ident| pending_idents.push(ident));
                }
                ItemKind::Trait | ItemKind::TraitAlias => {
                    // Activate default-method / associated-const bodies on any reached trait.
                    let end = node.end_node.min(nodes.len());
                    for child in (node_id + 1)..end {
                        if nodes[child].base_body_name.is_some() && !visited_nodes[child] {
                            visited_nodes[child] = true;
                            next_frontier.push(child);
                        }
                    }
                    if !node.name.is_empty() && reached_traits.insert(node.name) {
                        for &(_, impl_idx) in range_in_sorted_by_key(impls_by_trait.as_slice(), node.name) {
                            let info = &impl_infos[impl_idx];
                            if !info.has_local_type
                                || info.implicit_trait
                                || has_reached_type[impl_idx]
                            {
                                activate_impl(
                                    impl_idx,
                                    impl_infos.as_slice(),
                                    nodes.as_slice(),
                                    activated_impls.as_mut_slice(),
                                    visited_nodes.as_mut_slice(),
                                    &mut next_frontier,
                                );
                            }
                        }
                    }
                    let sig_slice = node.item.in_file(node.item.signature).get(file.text).unwrap_or("");
                    scan_idents_in_slice(sig_slice, &mut |ident| pending_idents.push(ident));
                }
                ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::TypeAlias => {
                    if !node.name.is_empty() && reached_types.insert(node.name) {
                        for &(_, impl_idx) in range_in_sorted_by_key(impls_by_type.as_slice(), node.name) {
                            has_reached_type[impl_idx] = true;
                            let info = &impl_infos[impl_idx];
                            if info.implicit_trait
                                || info.has_member_macro
                                || info.trait_name.is_some_and(|tr| reached_traits.contains(tr))
                            {
                                activate_impl(
                                    impl_idx,
                                    impl_infos.as_slice(),
                                    nodes.as_slice(),
                                    activated_impls.as_mut_slice(),
                                    visited_nodes.as_mut_slice(),
                                    &mut next_frontier,
                                );
                            }
                        }
                    }
                    if let Some(full) = node.item.range.get(file.text) {
                        scan_idents_in_slice(full, &mut |ident| pending_idents.push(ident));
                    }
                }
                ItemKind::Function
                | ItemKind::Const
                | ItemKind::Static
                | ItemKind::MacroCall
                | ItemKind::MacroRules
                | ItemKind::Macro2 => {
                    if let Some(full) = node.item.range.get(file.text) {
                        scan_idents_in_slice(full, &mut |ident| pending_idents.push(ident));
                    }
                }
                _ => {}
            }
        }

        for &raw_ident in pending_idents.iter() {
            alias_stack.clear();
            alias_stack.push(raw_ident);
            while let Some(ident) = alias_stack.pop() {
                if !visited_idents.insert(ident) {
                    continue;
                }
                for &(_, orig) in range_in_sorted_by_key(use_aliases.as_slice(), ident) {
                    alias_stack.push(orig);
                }
                for &(_, target) in range_in_sorted_by_key(by_ident.as_slice(), ident) {
                    if !visited_nodes[target] {
                        visited_nodes[target] = true;
                        next_frontier.push(target);
                    }
                }
                if !range_in_sorted_by_key(impls_by_trait.as_slice(), ident).is_empty()
                    && reached_traits.insert(ident)
                {
                    for &(_, impl_idx) in range_in_sorted_by_key(impls_by_trait.as_slice(), ident) {
                        let info = &impl_infos[impl_idx];
                        if !info.has_local_type
                            || info.implicit_trait
                            || has_reached_type[impl_idx]
                        {
                            activate_impl(
                                impl_idx,
                                impl_infos.as_slice(),
                                nodes.as_slice(),
                                activated_impls.as_mut_slice(),
                                visited_nodes.as_mut_slice(),
                                &mut next_frontier,
                            );
                        }
                    }
                }
                if !range_in_sorted_by_key(impls_by_type.as_slice(), ident).is_empty()
                    && reached_types.insert(ident)
                {
                    for &(_, impl_idx) in range_in_sorted_by_key(impls_by_type.as_slice(), ident) {
                        has_reached_type[impl_idx] = true;
                        let info = &impl_infos[impl_idx];
                        if info.implicit_trait
                            || info.has_member_macro
                            || info.trait_name.is_some_and(|tr| reached_traits.contains(tr))
                        {
                            activate_impl(
                                impl_idx,
                                impl_infos.as_slice(),
                                nodes.as_slice(),
                                activated_impls.as_mut_slice(),
                                visited_nodes.as_mut_slice(),
                                &mut next_frontier,
                            );
                        }
                    }
                }
            }
        }

        core::mem::swap(&mut frontier, &mut next_frontier);
    }

    // Step D: Collect sorted base `Kind::BodyCheck` names for every reached body-bearing node.
    let mut reachable_bases: blaze_own::Vec<Name, &'f Frame> = blaze_own::Vec::new_in(frame);
    for (node_id, node) in nodes.iter().enumerate() {
        if let Some(base_name) = node.base_body_name.filter(|_| visited_nodes[node_id]) {
            reachable_bases.push(base_name);
        }
    }
    reachable_bases.sort_unstable();
    reachable_bases.dedup();
    if reachable_bases.is_empty() && !mapped_bases.is_empty() {
        return None;
    }
    Some(ReachablePlan {
        root_bases,
        reachable_bases,
        mapped_bases,
    })
}

#[cfg(test)]
#[test]
fn raw_keywords_survive_alias_lookup_and_impl_indexing() {
    let frame = Frame::new(bstd::mem::Tag::Query).expect("frame");
    let mut aliases = blaze_own::Vec::new_in(&frame);
    extract_use_aliases("use crate::{r#as as r#type, r#match as invoke};", &mut aliases);
    aliases.sort_unstable();
    let mut called = blaze_own::Vec::new_in(&frame);
    scan_idents_in_slice("r#type(); invoke();", &mut |ident| {
        for &(_, original) in range_in_sorted_by_key(aliases.as_slice(), ident) {
            called.push(original);
        }
    });
    assert_eq!(called.as_slice(), &["as", "match"]);

    let mut types = blaze_own::Vec::new_in(&frame);
    let parsed = parse_impl_header("impl<r#const> r#trait for r#struct<r#const>", &mut types, &frame);
    assert_eq!(parsed.trait_name, Some("trait"));
    assert!(!parsed.uncertain);
    assert_eq!(types.as_slice(), &["struct"]);

    let mut captures = blaze_own::Vec::new_in(&frame);
    scan_format_captures("{type:match$.loop$}", &mut |name| captures.push(name));
    assert_eq!(captures.as_slice(), &["type", "match", "loop"]);
}
