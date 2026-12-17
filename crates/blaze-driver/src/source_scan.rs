//! Lexical scans and surface ownership for front-end planning.

use blaze_own::{Alloc, Vec};
use blaze_surface::ItemIndex;

/// Traits whose methods can be invoked implicitly by the compiler (drop glue, operators,
/// indexing, deref, formatting, closures, futures, iterators, `?`, global allocator, coercion)
/// without their method name appearing in the caller's tokens.
#[inline]
pub fn is_implicit_trait(name: &str) -> bool {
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
pub fn scan_format_captures<'a>(lit: &'a str, emit: &mut impl FnMut(&'a str)) {
    let bytes = lit.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes.get(i) == Some(&b'{') {
            if bytes.get(i + 1) == Some(&b'{') {
                i += 2;
                continue;
            }
            if let Some((inner, rest)) = lit.get(i + 1..).and_then(|tail| tail.split_once('}')) {
                let (arg_part, spec_part) = match inner.split_once(':') {
                    Some((arg, spec)) => (arg, Some(spec)),
                    None => (inner, None),
                };
                // Format captures spell raw identifiers without their r# prefix.
                let mut arg_chars = arg_part.chars();
                if arg_chars.next().is_some_and(is_ident_start_char) && arg_chars.all(is_ident_continue_char) {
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
                            if matches!(chars.peek(), Some(&(_, '$'))) {
                                if let Some(ident) = spec.get(start_idx..stop_idx) {
                                    emit(ident);
                                }
                            }
                        }
                    }
                }
                i = bytes.len() - rest.len();
                continue;
            }
            // No later opening brace can close either.
            break;
        }
        i += 1;
    }
}

/// Zero-allocation streaming identifier extractor over a Rust source slice (`blaze_lex::tokenize`).
/// Automatically skips comments and whitespace while capturing raw idents and format captures.
pub fn scan_idents_in_slice<'a>(slice: &'a str, emit: &mut impl FnMut(&'a str)) {
    use blaze_lex::{LiteralKind, TokenKind};
    for (kind, _, _, word) in significant_tokens(slice) {
        if kind == TokenKind::Ident {
            emit(word);
        } else if kind == TokenKind::RawIdent {
            let unraw = unraw(word);
            if !unraw.is_empty() {
                emit(unraw);
            }
        } else if matches!(kind, TokenKind::Literal { kind: LiteralKind::Str { .. } | LiteralKind::RawStr { .. }, .. }) {
            scan_format_captures(word, emit);
        }
    }
}

pub(crate) fn unraw(word: &str) -> &str {
    word.strip_prefix("r#").unwrap_or(word)
}

/// Recognize the opening delimiter of a crate-level entry point in significant tokens.
#[derive(Default)]
pub(crate) struct MainScan<'s> {
    depth: usize,
    prev: (&'s str, &'s str),
}

impl<'s> MainScan<'s> {
    pub(crate) fn at_root(&self) -> bool {
        self.depth == 0
    }

    pub(crate) fn push(&mut self, token: &'s str) -> bool {
        let main = self.at_root() && self.prev.0 == "fn" && unraw(self.prev.1) == "main"
            && matches!(token, "(" | "<");
        if matches!(token, "{" | "(" | "[") {
            self.depth += 1;
        } else if matches!(token, "}" | ")" | "]") {
            self.depth = self.depth.saturating_sub(1);
        }
        self.prev = (self.prev.1, token);
        main
    }
}

/// Extracts `orig as alias` rename edges from a `use` item's text as `(alias, orig)`.
pub fn extract_use_aliases<'a>(
    use_text: &'a str,
    alloc: Alloc<'_>,
    mut alias: impl FnMut((&'a str, &'a str)),
    mut imported: impl FnMut(&'a str),
) {
    use blaze_lex::TokenKind;
    let mut prev_ident: Option<&'a str> = None;
    let mut prefixes: Vec<Option<&'a str>, Alloc<'_>> = Vec::new_in(alloc);
    let mut saw_as = false;
    let mut in_path = false;
    for (kind, _, _, word) in significant_tokens(use_text) {
        if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) {
            if !in_path {
                in_path = word == "use";
                continue;
            }
            let ident = unraw(word);
            imported(ident);
            if saw_as {
                if let Some(orig) = prev_ident.take().filter(|_| word != "_") {
                    alias((ident, orig));
                }
                saw_as = false;
            } else if word == "as" {
                saw_as = true;
            } else if word == "self" {
                // Each nested use tree inherits its enclosing path's last segment.
                prev_ident = prefixes.last().copied().flatten().or(Some(ident));
            } else {
                prev_ident = Some(ident);
            }
        } else {
            saw_as = false;
            if kind == TokenKind::OpenBrace {
                let prefix = prev_ident.take().or_else(|| prefixes.last().copied().flatten());
                prefixes.push(prefix);
            } else if kind == TokenKind::CloseBrace {
                let _ = prefixes.pop();
                prev_ident = None;
            } else if matches!(kind, TokenKind::Comma | TokenKind::Semi) {
                prev_ident = None;
            }
        }
    }
}

/// All rows for one identifier in an index sorted by identifier.
#[inline]
pub fn range_in_sorted_by_key<'index, 'src, V>(
    slice: &'index [(&'src str, V)],
    key: &str,
) -> &'index [(&'src str, V)] {
    let lo = slice.partition_point(|&(k, _)| k < key);
    let hi = slice.partition_point(|&(k, _)| k <= key);
    &slice[lo..hi]
}

pub struct ParsedImplHeader<'a> {
    pub trait_name: Option<&'a str>,
    pub explicit_foreign: bool,
    pub uncertain: bool,
}

#[inline]
fn is_arrow_gt(tokens: &[(blaze_lex::TokenKind, &str)], at: usize) -> bool {
    matches!(at.checked_sub(1).and_then(|i| tokens.get(i)), Some((blaze_lex::TokenKind::Minus | blaze_lex::TokenKind::Eq, _)))
}

#[inline]
fn is_path_prefix(tokens: &[(blaze_lex::TokenKind, &str)], at: usize) -> bool {
    matches!(tokens.get(at + 1), Some((blaze_lex::TokenKind::Colon, _)))
        && matches!(tokens.get(at + 2), Some((blaze_lex::TokenKind::Colon, _)))
}

/// Parses an `impl` header (`impl<...> [Trait<...> for] SelfTy<...> [where ...]`), returning
/// `ParsedImplHeader` (with `trait_name` and fail-closed `uncertain` flag) and emitting each
/// concrete non-keyword, non-generic-param, non-module-prefix type identifier mentioned in the
/// `Self` type or trait generic arguments to the caller, which handles duplicates.
pub fn parse_impl_header<'a>(
    sig: &'a str,
    alloc: Alloc<'_>,
    mut emit: impl FnMut(&'a str),
) -> ParsedImplHeader<'a> {
    use blaze_lex::TokenKind;
    let mut tokens: Vec<(TokenKind, &'a str), Alloc<'_>> = Vec::new_in(alloc);
    for (kind, _, _, word) in significant_tokens(sig) {
        tokens.push((kind, word));
    }
    let slice = tokens.as_slice();
    let mut idx = 0usize;
    let mut bracket_depth = 0u32;
    let mut found_impl = false;
    while let Some(&(kind, word)) = slice.get(idx) {
        if kind == TokenKind::OpenBracket {
            bracket_depth += 1;
        } else if kind == TokenKind::CloseBracket {
            bracket_depth = bracket_depth.saturating_sub(1);
        } else if kind == TokenKind::Ident && word == "impl" && bracket_depth == 0 {
            found_impl = true;
            idx += 1;
            break;
        }
        idx += 1;
    }
    if !found_impl {
        return ParsedImplHeader { trait_name: None, explicit_foreign: false, uncertain: true };
    }
    let mut generic_params: Vec<&'a str, Alloc<'_>> = Vec::new_in(alloc);
    let mut uncertain = false;
    if matches!(slice.get(idx), Some((TokenKind::Lt, _))) {
        let mut depth = 0u32;
        let mut paren_depth = 0u32;
        let mut expect_param = true;
        while let Some(&(kind, word)) = slice.get(idx) {
            if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                paren_depth += 1;
            } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                paren_depth = paren_depth.saturating_sub(1);
            } else if kind == TokenKind::Lt && paren_depth == 0 {
                depth += 1;
                if depth == 1 {
                    expect_param = true;
                }
            } else if kind == TokenKind::Gt && paren_depth == 0 && !is_arrow_gt(slice, idx) {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    idx += 1;
                    break;
                }
            } else if kind == TokenKind::Comma && depth == 1 && paren_depth == 0 {
                expect_param = true;
            } else if matches!(kind, TokenKind::Colon | TokenKind::Eq) && depth == 1 && paren_depth == 0 {
                expect_param = false;
            } else if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && depth == 1 && paren_depth == 0 && expect_param {
                if word != "const" {
                    generic_params.push(unraw(word));
                    expect_param = false;
                }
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
    for (at, &(kind, word)) in slice.iter().enumerate().skip(head_start) {
        if matches!(kind, TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            depth += 1;
        } else if kind == TokenKind::Gt && !is_arrow_gt(slice, at) {
            depth = depth.saturating_sub(1);
        } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
            depth = depth.saturating_sub(1);
        } else if kind == TokenKind::Ident && word == "where" && depth == 0 {
            head_end = at;
            break;
        } else if kind == TokenKind::Ident && word == "for" && depth == 0 && for_at.is_none() {
            for_at = Some(at);
        }
    }
    if depth != 0 {
        uncertain = true;
    }
    // Only inspect the outer path. A qualified argument in Local<dep::T>
    // says nothing about the origin of Local itself.
    let mut explicit_foreign = false;
    let trait_name = for_at.and_then(|for_idx| {
        let mut d = 0u32;
        let mut last = None;
        for (at, &(kind, word)) in slice.iter().enumerate().take(for_idx).skip(head_start) {
            if matches!(kind, TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                d += 1;
            } else if kind == TokenKind::Gt && !is_arrow_gt(slice, at) {
                d = d.saturating_sub(1);
            } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                d = d.saturating_sub(1);
            } else if kind == TokenKind::Colon && d == 0 {
                explicit_foreign = !matches!(slice.get(head_start), Some((_, "crate" | "self" | "super")));
            } else if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && d == 0 {
                last = Some(unraw(word));
            }
        }
        last
    });
    let mut push_type_ident = |at: usize, word: &'a str| {
        if is_path_prefix(slice, at) {
            return;
        }
        let ident = unraw(word);
        if !generic_params.contains(&ident) {
            emit(ident);
        }
    };
    if let Some(for_idx) = for_at {
        // Collect concrete type arguments inside trait `<...>` (never module prefixes like `core::fmt`).
        let mut d = 0u32;
        for (at, &(kind, word)) in slice.iter().enumerate().take(for_idx).skip(head_start) {
            if matches!(kind, TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                d += 1;
            } else if kind == TokenKind::Gt && !is_arrow_gt(slice, at) {
                d = d.saturating_sub(1);
            } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                d = d.saturating_sub(1);
            } else if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && d > 0 {
                push_type_ident(at, word);
            }
        }
    }
    let self_start = for_at.map_or(head_start, |at| at + 1);
    for (at, &(kind, word)) in slice.iter().enumerate().take(head_end).skip(self_start) {
        if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) {
            push_type_ident(at, word);
        }
    }
    uncertain |= for_at.is_some() && trait_name.is_none();
    ParsedImplHeader { trait_name, explicit_foreign, uncertain }
}

/// Only plain non-exportable free functions can go straight to the second
/// tier. Keep types, aliases, consts, impls, trait members, re-exports and
/// potential macro outputs together, even inside a private module. The
/// recursive freezer still follows every dependency under its actual owner.
pub fn private_function(view: blaze_surface::FileItemsView<'_>, entry: blaze_surface::FileItem<'_>) -> bool {
    let item = &entry.item;
    matches!(item.detail, blaze_surface::ItemDetail::Fn { body_holds_items: false })
        && !matches!(item.visibility, blaze_surface::WrittenVis::Pub)
        // A root main can expand implicitly (work::may_expand_view).
        && !(item.parent.is_none() && unraw(entry.name) == "main")
        && view.attrs(item).len() == 0
        && item.parent.map_or(true, |parent| {
            view.item(parent).map_or(false, |entry| entry.item.kind() == blaze_surface::ItemKind::Module)
        })
}

/// Non-trivia tokens with byte bounds and spelling in the original source.
pub(crate) fn significant_tokens(text: &str) -> impl Iterator<Item = (blaze_lex::TokenKind, usize, usize, &str)> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

    let mut offset = 0usize;
    tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE).filter_map(move |token| {
        let start = offset;
        offset += bstd::int::idx(token.len);
        if matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. } | TokenKind::Frontmatter { .. }) {
            return None;
        }
        Some((token.kind, start, offset, text.get(start..offset)?))
    })
}

/// First block, function, impl, trait or assembly invocation forbidden by
/// Stage-2 `UnsafePolicy::ForbidNonBlessed`, including foreign blocks and functions.
pub fn scan_stage2_unsafe_tokens(text: &str) -> Option<(usize, usize, &'static str)> {
    use blaze_lex::{LiteralKind, TokenKind};

    let mut tokens = significant_tokens(text).peekable();
    let mut scoped = None;
    while let Some((kind, start, _, word)) = tokens.next() {
        // Keep scanning inside parentheses so a macro argument cannot hide assembly.
        if let Some((block_start, depth)) = scoped {
            if kind == TokenKind::OpenParen {
                scoped = Some((block_start, depth + 1));
            } else if kind == TokenKind::CloseParen {
                if depth == 1 {
                    if let Some(&(TokenKind::OpenBrace, _, end, _)) = tokens.peek() {
                        return Some((block_start, end, "`unsafe` block"));
                    }
                    scoped = None;
                } else {
                    scoped = Some((block_start, depth - 1));
                }
            }
        }
        if !matches!(kind, TokenKind::Ident | TokenKind::RawIdent) {
            continue;
        }
        if matches!(unraw(word), "asm" | "global_asm" | "naked_asm") {
            if let Some((_, _, end, _)) = tokens.next_if(|t| t.0 == TokenKind::Bang) {
                if matches!(tokens.peek(), Some((TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace, ..))) {
                    return Some((start, end, "inline assembly (`asm!`)"));
                }
            }
        }
        if kind != TokenKind::Ident || word != "unsafe" {
            continue;
        }
        if scoped.is_none() && tokens.next_if(|t| t.0 == TokenKind::OpenParen).is_some() {
            scoped = Some((start, 1usize));
            continue;
        }
        // Only consume qualifiers. A different token may start its own violation.
        let modifier = tokens.next_if(|t| matches!(t.3, "auto" | "default")).map(|t| t.3);
        let &(next, _, end, spelling) = tokens.peek()?;
        if next == TokenKind::Ident {
            if spelling == "impl" && matches!(modifier, None | Some("default")) {
                return Some((start, end, "`unsafe impl`"));
            }
            if spelling == "trait" && matches!(modifier, None | Some("auto")) {
                return Some((start, end, "`unsafe trait`"));
            }
        }
        if modifier.is_some() {
            continue;
        }
        let qualified = tokens.next_if(|&(_, _, _, s)| matches!(s, "const" | "async")).is_some();
        let foreign = tokens.next_if(|&(_, _, _, s)| s == "extern").is_some();
        if foreign {
            let _ = tokens.next_if(|&(kind, lo, hi, _)| matches!(
                kind,
                TokenKind::Literal {
                    kind: LiteralKind::Str { terminated: true } | LiteralKind::RawStr { n_hashes: Some(_) },
                    suffix_start,
                } if bstd::int::idx(suffix_start) == hi - lo
            ));
        }
        let &(next, _, end, spelling) = tokens.peek()?;
        if next == TokenKind::Ident && spelling == "fn" {
            return Some((start, end, "`unsafe fn`"));
        }
        if !qualified && next == TokenKind::OpenBrace {
            return Some((start, end, "`unsafe` block"));
        }
    }
    None
}

/// The frozen static head checks the exact prefix through the initializer delimiter.
/// The outline's signature stops at the preceding token, so scan just the gap for `=`.
pub fn static_head_prefix<'t>(item: &blaze_surface::Item, text: &'t str, body_start: u32) -> Option<&'t [u8]> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

    if item.signature.end > body_start {
        return None;
    }
    let gap = item.text(text, blaze_surface::Range::new(item.signature.end, body_start));
    let mut end = item.signature.end;
    for token in tokenize(gap, FrontmatterAllowed::No, Cpu::BASELINE) {
        end = end.checked_add(token.len)?;
        if token.kind == TokenKind::Eq {
            return Some(item.text(text, blaze_surface::Range::new(0, end)).as_bytes());
        }
        if !matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            break;
        }
    }
    None
}

/// Mirrors `signature.rs` `own_head` for direct `FileItemsView` placement.
const fn own_head_kind(kind: blaze_surface::ItemKind) -> bool {
    matches!(
        kind,
        blaze_surface::ItemKind::Function
            | blaze_surface::ItemKind::Const
            | blaze_surface::ItemKind::Static
            | blaze_surface::ItemKind::Struct
            | blaze_surface::ItemKind::Enum
            | blaze_surface::ItemKind::Union
            | blaze_surface::ItemKind::Trait
            | blaze_surface::ItemKind::TraitAlias
            | blaze_surface::ItemKind::Impl
            | blaze_surface::ItemKind::TypeAlias
    )
}

/// Mirrors `signature.rs` `in_modules_only` directly over a serialized `FileItemsView`.
fn in_modules_only_view(view: blaze_surface::FileItemsView<'_>, item: &blaze_surface::Item) -> bool {
    let mut parent = item.parent;
    while let Some(at) = parent {
        let Some(up) = view.item(at) else { return false };
        if up.kind() != blaze_surface::ItemKind::Module {
            return false;
        }
        parent = up.parent;
    }
    true
}

/// Mirrors `signature.rs` `is_signature_entry` directly over a serialized `FileItemsView`.
fn is_signature_entry_view(view: blaze_surface::FileItemsView<'_>, item: &blaze_surface::Item) -> bool {
    if let Some(parent) = item.parent {
        if let Some(up) = view.item(parent) {
            if item.kind() == blaze_surface::ItemKind::Function && up.kind() == blaze_surface::ItemKind::Impl {
                return in_modules_only_view(view, &up.item);
            }
        }
    }
    if own_head_kind(item.kind()) || matches!(item.kind(), blaze_surface::ItemKind::MacroCall | blaze_surface::ItemKind::ExternBlock) {
        return in_modules_only_view(view, item);
    }
    false
}

/// Mirrors `signature.rs` `covering_entry` directly over a serialized `FileItemsView`.
pub fn covering_entry_view(view: blaze_surface::FileItemsView<'_>, at: ItemIndex) -> Option<ItemIndex> {
    let entry = view.item(at)?;
    if is_signature_entry_view(view, &entry.item) {
        return Some(at);
    }
    let parent = entry.parent?;
    let up = view.item(parent)?;
    (matches!(up.kind(), blaze_surface::ItemKind::Trait | blaze_surface::ItemKind::Impl | blaze_surface::ItemKind::ExternBlock)
        && in_modules_only_view(view, &up.item))
        .then_some(parent)
}

/// Mirrors `holding_entry` directly over a serialized `FileItemsView`.
pub fn holding_entry_view(view: blaze_surface::FileItemsView<'_>, at: ItemIndex) -> Option<ItemIndex> {
    let mut parent = view.item(at)?.parent;
    for _ in 0..view.len() {
        let up = parent?;
        if let Some(cover) = covering_entry_view(view, up) {
            return Some(cover);
        }
        parent = view.item(up)?.parent;
    }
    None
}

/// Whether an outline item owns local items or block macros whose names can change without
/// moving its signature source.
fn item_body_holds_items(item: &blaze_surface::Item) -> bool {
    matches!(item.detail, blaze_surface::ItemDetail::Fn { body_holds_items: true } | blaze_surface::ItemDetail::Const { body_holds_items: true } | blaze_surface::ItemDetail::Static { body_holds_items: true })
}

/// Whether the item at `from` is in a body that the covering entry `cover` owns. The same
/// ancestor walk assigns a block head to its owner in the fresh listing and marks that owner's
/// unit names read in the edit path.
pub fn body_holds_items(outline: &blaze_zir::file_items::Outline<'_>, from: ItemIndex, cover: ItemIndex) -> bool {
    let mut at = Some(from);
    for _ in 0..=outline.items().len() {
        let Some(index) = at else { return false };
        if item_body_holds_items(outline.item(index)) {
            return true;
        }
        if index == cover {
            return false;
        }
        at = outline.item(index).parent;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{
        Vec, extract_use_aliases, parse_impl_header, private_function, range_in_sorted_by_key,
        scan_format_captures, scan_idents_in_slice, scan_stage2_unsafe_tokens,
    };
    use blaze_ids::ContentId;
    use blaze_surface::Edition;

    #[test]
    fn only_unattributed_private_free_functions_yield_to_api_heads() -> Result<(), &'static str> {
        let text = "fn hidden() {} pub(crate) fn local() {} pub fn api() {} type Alias = u8;
                    pub use api as exported; impl S { fn method() {} } #[expand] fn entry() {}
                    fn nested() { struct Local; } fn main() {} fn r#main() {}
                    mod inner { pub fn visible() {} pub(super) fn restricted() {} }
                    pub use inner::visible;";
        let alloc = blaze_own::testing::heap().alloc();
        let outline = blaze_zir::file_items::outline(text, Edition::E2024, alloc);
        let bytes = outline.to_file_items(text, ContentId::of("head tiers", text.as_bytes()), alloc)
            .map_err(|_| "serialize outline")?;
        let view = blaze_surface::FileItemsView::read(&bytes).map_err(|_| "open outline")?;
        let mut private = Vec::new_in(alloc);
        for entry in view.items().filter(|entry| private_function(view, *entry)) {
            private.push(entry.name);
        }
        assert_eq!(private.as_slice(), &["hidden", "local", "restricted"]);
        Ok(())
    }

    #[test]
    fn raw_keywords_survive_alias_lookup_and_impl_indexing() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut aliases = Vec::new_in(alloc);
        extract_use_aliases("use crate::{r#as as r#type, r#match as invoke};", alloc, |pair| aliases.push(pair), |_| {});
        aliases.sort_unstable();
        let mut called = Vec::new_in(alloc);
        scan_idents_in_slice("r#type(); invoke();", &mut |ident| {
            for &(_, original) in range_in_sorted_by_key(aliases.as_slice(), ident) {
                called.push(original);
            }
        });
        assert_eq!(called.as_slice(), &["as", "match"]);

        let mut types = Vec::new_in(alloc);
        let parsed = parse_impl_header("impl<r#const> r#trait for r#struct<r#const>", alloc, |ident| types.push(ident));
        assert_eq!(parsed.trait_name, Some("trait"));
        assert!(!parsed.uncertain);
        assert_eq!(types.as_slice(), &["struct"]);
    }

    #[test]
    fn impl_paths_distinguish_trait_qualification_from_nested_types() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut types = Vec::new_in(alloc);
        for (sig, foreign) in [
            ("impl ::dep::Callback for &Local", true),
            ("impl dep::Callback for [Local]", true),
            ("impl crate::Callback for [Local; N]", false),
            ("impl self::Callback for (Local, u32)", false),
            ("impl super::Callback for fn() -> Local", false),
            ("impl Callback<dep::Arg> for Local", false),
            ("impl dep::Local for Local", true),
        ] {
            types.clear();
            let parsed = parse_impl_header(sig, alloc, |ident| types.push(ident));
            assert_eq!(parsed.explicit_foreign, foreign, "{sig}");
            assert!(!parsed.uncertain && types.contains(&"Local"), "{sig}");
        }
    }

    #[test]
    fn self_aliases_follow_nested_use_prefixes() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut aliases = Vec::new_in(alloc);
        extract_use_aliases("use foo::{Bar::{self as Baz, union as call}, self as parent};", alloc, |pair| aliases.push(pair), |_| {});
        assert_eq!(aliases.as_slice(), &[("Baz", "Bar"), ("call", "union"), ("parent", "foo")]);
    }

    #[test]
    fn unclosed_fields_have_no_captures() {
        let mut captured = None;
        scan_format_captures("{a{b{c", &mut |name| captured = Some(name));
        assert_eq!(captured, None);
    }

    #[test]
    fn raw_keywords_in_format_captures() {
        let mut captures = Vec::new_in(blaze_own::testing::heap().alloc());
        scan_format_captures("{type:match$.loop$}", &mut |name| captures.push(name));
        assert_eq!(captures.as_slice(), &["type", "match", "loop"]);
    }

    #[test]
    fn unsafe_function_span_includes_qualifiers_and_abi() {
        for text in [
            "unsafe fn f() {}",
            r#"unsafe extern "C" fn f() {}"#,
            "unsafe extern fn f() {}",
            "unsafe async fn f() {}",
            "unsafe const fn f() {}",
            r#"unsafe const extern "C" fn f() {}"#,
            r##"unsafe async /* comment */ extern r#"C"# fn f() {}"##,
        ] {
            let end = text.len() - " f() {}".len();
            assert_eq!(scan_stage2_unsafe_tokens(text), Some((0, end, "`unsafe fn`")), "{text}");
        }
    }

    #[test]
    fn scoped_blocks_and_qualified_items_include_the_whole_prefix() {
        for (text, prefix, label) in [
            ("unsafe(raw_ptr) { *p }", "unsafe(raw_ptr) {", "`unsafe` block"),
            ("unsafe(auto(ptr) | ffi) {}", "unsafe(auto(ptr) | ffi) {", "`unsafe` block"),
            ("unsafe auto trait Marker {}", "unsafe auto trait", "`unsafe trait`"),
            ("unsafe default impl Trait for Foo {}", "unsafe default impl", "`unsafe impl`"),
        ] {
            assert_eq!(scan_stage2_unsafe_tokens(text), Some((0, prefix.len(), label)), "{text}");
        }
        assert_eq!(scan_stage2_unsafe_tokens("#[unsafe(no_mangle)] fn f() {}"), None);
    }

    #[test]
    fn assembly_requires_a_macro_delimiter() {
        let comparison = "fn different(r#asm: u8, asm: u8) -> bool { r#asm != 0 && asm != 1 }";
        assert_eq!(scan_stage2_unsafe_tokens(comparison), None);
        assert_eq!(scan_stage2_unsafe_tokens("global_asm!"), None);
        for (text, prefix) in [("asm! /* gap */ []", "asm!"), ("r#naked_asm!{}", "r#naked_asm!")] {
            assert_eq!(scan_stage2_unsafe_tokens(text), Some((0, prefix.len(), "inline assembly (`asm!`)")));
        }
    }

    #[test]
    fn raw_assembly_names_are_macros_but_raw_keywords_are_identifiers() {
        let text = r#"core::arch::r#global_asm!("nop")"#;
        assert_eq!(
            scan_stage2_unsafe_tokens(text),
            Some(("core::arch::".len(), "core::arch::r#global_asm!".len(), "inline assembly (`asm!`)")),
        );
        assert_eq!(scan_stage2_unsafe_tokens("fn r#unsafe() {}"), None);
        assert_eq!(scan_stage2_unsafe_tokens("tokens!(r#unsafe {})"), None);
    }

    #[test]
    fn unsafe_policy_distinguishes_blocks_and_ignores_unrelated_tokens() {
        for (text, label) in [
            ("unsafe trait", "`unsafe trait`"),
            ("unsafe impl", "`unsafe impl`"),
        ] {
            assert_eq!(scan_stage2_unsafe_tokens(text), Some((0, text.len(), label)));
        }
        for text in ["unsafe {", "unsafe extern {", r#"unsafe extern "C" {"#, r#"unsafe extern r"C" {"#] {
            assert_eq!(scan_stage2_unsafe_tokens(text), Some((0, text.len(), "`unsafe` block")));
        }
        for text in [
            r#"extern "C" fn f() {} // unsafe fn f() {}"#,
            r#"/* unsafe impl */ const S: &str = "unsafe extern fn";"#,
            r##"let s = r#"unsafe extern "C" fn"#;"##,
            "tokens!(unsafe extern, fn f() {})",
            "tokens!(unsafe async {}, unsafe const {})",
        ] {
            assert_eq!(scan_stage2_unsafe_tokens(text), None, "{text}");
        }
    }
}
