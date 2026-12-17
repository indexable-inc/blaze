//! Direct ZIR structural registration and extraction for Blaze's 2040 typed comptime
//! metaprogramming (`Type::struct_from` synthesized structs and `comptime for` `impl` blocks).
//!
//! Registration writes ZIR directly. To recover function modifiers, impl expansion
//! reparses each distinct function template once and reuses its flags across fields.
//!
//! - [`synthesize_struct_slab`] registers a validated [`SynthesizedStructEntry`] directly as a
//!   first-class `ItemKind::Struct` + `ItemKind::Field` [`ZirSlab`] passing [`ZirView::validate`].
//! - [`expand_impl_for_to_slab`] registers an [`ExpandedAssocList`] directly as a first-class
//!   `ItemKind::Impl` + `ItemKind::Fn`/`Const`/`Type` [`ZirSlab`] passing [`ZirView::validate`].
//! - [`extract_comptime_type_alias`] and [`extract_comptime_for_blocks`] inspect lowered
//!   [`ZirView`] columns directly (strictly gated on `!view.extensions.is_none()` so plain Rust
//!   `edition = "2015"`..`"2024"` is 100% unaffected).

#![blaze::sans_io]

use blaze_blake3::Hasher;
use blaze_comptime::{
    AssocItemKind, ComptimeTypeArena, ExistingAssocItem, ExpandedAssocList, FieldVis, StructRepr,
    SynthesizedStructEntry,
};
use blaze_own::cap::Vec as CapVec;
use blaze_own::Alloc;
use blaze_surface::WrittenVis;
use parser::{Edition, Extensions, SyntaxKind as K};

use crate::{
    BpTreeBuilder, ItemIdx, ItemKind, ItemMetadata, NONE, ParseError, RangeU32, ReprMetadata,
    ZirFile, ZirInst, ZirSlab, ZirTag, ZirView, blaze_flags, inst_flags, repr_flags,
};

const SYNTH_FIELD_HASH_DOMAIN: &str = "blaze.zir.synth_field.v1";
const SYNTH_IMPL_HASH_DOMAIN: &str = "blaze.zir.synth_impl.v1";
const SYNTH_ASSOC_HASH_DOMAIN: &str = "blaze.zir.synth_assoc.v1";

/// Converts a comptime [`StructRepr`] into ZIR's [`ReprMetadata`].
#[inline]
pub const fn struct_repr_to_zir_metadata(repr: StructRepr) -> ReprMetadata {
    match repr {
        StructRepr::Rust => ReprMetadata { flags: repr_flags::RUST, align: 0, packed: 0 },
        StructRepr::C => ReprMetadata { flags: repr_flags::C, align: 0, packed: 0 },
        StructRepr::Packed => ReprMetadata { flags: 0, align: 0, packed: 1 },
        StructRepr::Wire => ReprMetadata { flags: repr_flags::WIRE, align: 0, packed: 0 },
    }
}

/// Lowers a validated [`SynthesizedStructEntry`] directly into a first-class [`ZirSlab`]
/// containing the `ItemKind::Struct` and all of its `ItemKind::Field` children — zero re-lexing,
/// zero token streams, and passing [`ZirView::validate`].
pub fn synthesize_struct_slab(
    struct_name: &str,
    entry: &SynthesizedStructEntry,
    arena: &ComptimeTypeArena,
    edition: Edition,
    extensions: Extensions,
) -> Result<ZirSlab, ParseError> using alloc: Alloc<'_> {
    let empty = ZirFile::empty(edition, extensions, parser::VerificationEnabled::Disabled);
    let file = crate::lower::fill_file(empty, |file| {
        file.line_starts.try_push(0).map_err(ParseError::refused)?;

        let fields = arena.synthesized_fields(entry);
        let field_count = u32::try_from(fields.len()).map_err(ParseError::size_limit)?;
        let total_insts = 1u32.checked_add(field_count).ok_or(ParseError::TooLarge)?;

        let mut topology = BpTreeBuilder::new();
        topology.open().map_err(ParseError::topology)?;

        // Struct item (item 0, instruction 0).
        let struct_name_ptr = push_zir_name_with_detail(file, struct_name, entry.repr.as_str())?;
        let struct_meta = ItemMetadata {
            repr: struct_repr_to_zir_metadata(entry.repr),
            blaze: blaze_flags::REFLECT,
        };
        let struct_data = u64::from(u16::from(K::STRUCT)) | (u64::from(total_insts) << 32);
        push_synth_inst(file, ZirTag::AdtSig, inst_flags::PUBLIC, struct_data, 0)?;
        push_synth_item(
            file,
            ItemKind::Struct,
            struct_meta,
            NONE,
            struct_name_ptr,
            RangeU32 { start: 0, end: total_insts },
            entry.key.0,
        )?;

        // Child fields (items 1..=field_count, instructions 1..=field_count).
        let mut ty_buf = crate::scratch::vector::<u8>(alloc);
        for (idx, field) in fields.iter().enumerate() {
            let field_item = u32::try_from(idx + 1).map_err(ParseError::size_limit)?;
            topology.open().map_err(ParseError::topology)?;
            topology.close().map_err(ParseError::topology)?;

            ty_buf.clear();
            arena
                .format_type_name(field.ty, &mut ty_buf)
                .map_err(ParseError::allocation)?;
            let ty_spelling = core::str::from_utf8(ty_buf.as_slice()).map_err(ParseError::Utf8)?;
            let fname = arena.str_at(field.name);
            let fname_ptr = push_zir_name_with_detail(file, fname, ty_spelling)?;
            let fflags = if field.vis.is_pub() { inst_flags::PUBLIC } else { 0 };
            let fdata = u64::from(u16::from(K::RECORD_FIELD)) | (1u64 << 32);
            push_synth_inst(file, ZirTag::Item, fflags, fdata, field_item)?;

            let fhash = derive_child_hash(
                SYNTH_FIELD_HASH_DOMAIN,
                &entry.key.0,
                field_item,
                fname,
                &field.ty_key.0,
            )?;
            push_synth_item(
                file,
                ItemKind::Field,
                ItemMetadata::default(),
                0,
                fname_ptr,
                RangeU32 { start: field_item, end: field_item.checked_add(1).ok_or(ParseError::TooLarge)? },
                fhash,
            )?;
        }

        topology.close().map_err(ParseError::topology)?;
        let tree = topology.finish().map_err(ParseError::topology)?;
        file.item_bp_bytes.try_extend_from_slice(tree.as_bytes()).map_err(ParseError::allocation)?;

        file.view().validate().map_err(ParseError::record)
    })?;
    Ok(ZirSlab { file })
}

/// Lowers an [`ExpandedAssocList`] from `comptime for f in T::FIELDS { ... }` directly into a
/// first-class [`ZirSlab`] containing an `ItemKind::Impl` root and every validated expanded
/// associated item (`ItemKind::Fn`, `ItemKind::Const`, or `ItemKind::Type`).
///
/// This entry point can detect verification only from the surviving template snippets.
/// When the source file is available, pass `view.verification` to
/// [`expand_impl_for_to_slab_with_verification`] to preserve file-level settings.
pub fn expand_impl_for_to_slab(
    impl_target_name: &str,
    expanded: &ExpandedAssocList,
    edition: Edition,
    extensions: Extensions,
) -> Result<ZirSlab, ParseError> using alloc: Alloc<'_> {
    // Each block stores its snippets once in order, then reuses their spans for every field.
    let mut verification = parser::VerificationEnabled::Disabled;
    let mut scanned_end = 0;
    for item in expanded.items() {
        let span = item.body_snippet;
        if span.start >= scanned_end && span.len != 0 {
            scanned_end = span.start.checked_add(span.len).ok_or(ParseError::TooLarge)?;
            verification = crate::detect_verification_enabled(expanded.str_at(span));
            if verification.is_enabled() {
                break;
            }
        }
    }
    expand_impl_for_to_slab_with_verification(impl_target_name, expanded, edition, extensions, verification)
}

/// Lower an expanded impl using the source file's verification mode for every template
/// and for the resulting slab's fingerprints. The supplied mode is authoritative.
pub fn expand_impl_for_to_slab_with_verification(
    impl_target_name: &str,
    expanded: &ExpandedAssocList,
    edition: Edition,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
) -> Result<ZirSlab, ParseError> using alloc: Alloc<'_> {
    let file = crate::lower::fill_file(ZirFile::empty(edition, extensions, verification), |file| {
        file.line_starts.try_push(0).map_err(ParseError::refused)?;

        let items = expanded.items();
        let count = u32::try_from(items.len()).map_err(ParseError::size_limit)?;
        let total_insts = 1u32.checked_add(count).ok_or(ParseError::TooLarge)?;

        let mut topology = BpTreeBuilder::new();
        topology.open().map_err(ParseError::topology)?;

        let impl_name_ptr = push_zir_name_with_detail(file, impl_target_name, "")?;
        let impl_data = u64::from(u16::from(K::IMPL)) | (u64::from(total_insts) << 32);
        push_synth_inst(file, ZirTag::ImplHead, 0, impl_data, 0)?;
        // The field expansion alone is shared by impls on different receivers.
        // Commit to the full receiver spelling, including its generic arguments.
        let mut key = Hasher::new_derive_key(SYNTH_IMPL_HASH_DOMAIN);
        key.update(&[
            crate::syntax::edition_byte(edition), extensions.bits(),
            u8::from(file.verification.is_enabled()),
        ]);
        let name_len = u64::try_from(impl_target_name.len()).map_err(ParseError::size_limit)?;
        key.update(&name_len.to_le_bytes());
        key.update(impl_target_name.as_bytes());
        key.update(&expanded.digest());
        let digest = key.finalize();
        push_synth_item(
            file,
            ItemKind::Impl,
            ItemMetadata::default(),
            NONE,
            impl_name_ptr,
            RangeU32 { start: 0, end: total_insts },
            digest,
        )?;

        // Expansion visits each block field-first. The first field introduces
        // its templates in span order, then every field repeats those spans.
        let mut modifiers = crate::scratch::vector::<((u32, u32), u8)>(alloc);
        for (idx, item) in items.iter().enumerate() {
            let child_idx = u32::try_from(idx + 1).map_err(ParseError::size_limit)?;
            topology.open().map_err(ParseError::topology)?;
            topology.close().map_err(ParseError::topology)?;

            let name = expanded.item_name(item);
            let body_snippet = expanded.str_at(item.body_snippet);
            let name_ptr = push_zir_name_with_detail(file, name, body_snippet)?;
            let (kind, syntax, tag, mut flags) = match item.kind {
                AssocItemKind::Fn => {
                    let span = (item.body_snippet.start, item.body_snippet.len);
                    let flags = match modifiers.as_slice().binary_search_by_key(&span, |entry| entry.0) {
                        Ok(slot) => modifiers.get(slot).ok_or(ParseError::TooLarge)?.1,
                        Err(slot) if slot == modifiers.len() => {
                            let flags = template_fn_modifiers(
                                body_snippet, file.edition, file.extensions, file.verification, alloc,
                            ).ok_or(ParseError::BadExpansion("invalid function template header"))?;
                            modifiers.try_push((span, flags)).map_err(ParseError::refused)?;
                            flags
                        }
                        Err(_) => return Err(ParseError::BadExpansion("out-of-order function template span")),
                    };
                    (ItemKind::Fn, K::FN, ZirTag::FnSig, flags)
                }
                AssocItemKind::Const => (ItemKind::Const, K::CONST, ZirTag::Item, inst_flags::CONST),
                AssocItemKind::Type => (ItemKind::Type, K::TYPE_ALIAS, ZirTag::Item, 0),
            };
            if item.vis.is_pub() {
                flags |= inst_flags::PUBLIC;
            }
            let data = u64::from(u16::from(syntax)) | (1u64 << 32);
            push_synth_inst(file, tag, flags, data, child_idx)?;

            let hash = derive_child_hash(
                SYNTH_ASSOC_HASH_DOMAIN,
                &digest,
                child_idx,
                name,
                &item.source_field_ty_key.0,
            )?;
            push_synth_item(
                file,
                kind,
                ItemMetadata::default(),
                0,
                name_ptr,
                RangeU32 { start: child_idx, end: child_idx.checked_add(1).ok_or(ParseError::TooLarge)? },
                hash,
            )?;
        }

        topology.close().map_err(ParseError::topology)?;
        let tree = topology.finish().map_err(ParseError::topology)?;
        file.item_bp_bytes.try_extend_from_slice(tree.as_bytes()).map_err(ParseError::allocation)?;

        file.view().validate().map_err(ParseError::record)
    })?;
    Ok(ZirSlab { file })
}

/// Extracted `type Alias = ComptimeFn(Arg);` call from a lowered [`ZirView`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ComptimeTypeCall<'a> {
    pub alias_item: ItemIdx,
    pub alias_name: &'a str,
    pub fn_name: &'a str,
    pub arg_text: &'a str,
    pub parent_item: u32,
}

/// Find the mate of an already consumed opener, counting only its own delimiter pair.
pub(crate) fn group_close(
    inside: core::ops::Range<usize>,
    open: K,
    close: K,
    kind: impl Fn(usize) -> K,
) -> Option<usize> {
    let mut depth = 1u32;
    for i in inside {
        let k = kind(i);
        if k == open {
            depth = depth.checked_add(1)?;
        } else if k == close {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// Inspects a lowered `ItemKind::Type` item in `view` for a Blaze comptime structural type call
/// (`type UserPatch = Partial(User);` or `type Patch = Partial(T);`).
///
/// Strictly gated on `!view.extensions.is_none()`: plain Rust (`edition = "2015"`..`"2024"`,
/// `Extensions::NONE`) always returns `None`.
pub fn extract_comptime_type_alias<'a>(
    view: ZirView<'a>,
    item: ItemIdx,
) -> Option<ComptimeTypeCall<'a>> {
    if view.extensions.is_none() {
        return None;
    }
    let idx = usize::try_from(item.0).ok()?;
    if *view.item_kind.get(idx)? != ItemKind::Type.byte() {
        return None;
    }
    let toks = *view.item_tokens.get(idx)?;
    let start = usize::try_from(toks.start).ok()?;
    let end = usize::try_from(toks.end).ok()?;
    let words = view.raw_tokens.get(start..end)?;
    if words.is_empty() || words.iter().any(|&w| parser::token_word(w).is_err()) {
        return None;
    }
    let kind_at = |i: usize| view.raw_tokens.get(i).copied().map_or(K::EOF, parser::word_kind);

    // Locate top-level `type` keyword first (skipping leading outer attributes like `#[doc = "..."]`),
    // then find the top-level `=` outside `<...>`, `(...)`, `[...]`, `{...}` (never matching a
    // generic parameter default like `type Patch<T = u8> = Partial(T);`).
    let mut saw_type = false;
    let mut eq_at = None;
    let mut delim_depth = 0u32;
    let mut angle_depth = 0u32;
    for t in start..end {
        let kind = kind_at(t);
        if kind.is_l_delimiter() {
            delim_depth = delim_depth.checked_add(1)?;
        } else if kind.is_r_delimiter() {
            delim_depth = delim_depth.saturating_sub(1);
        } else if delim_depth == 0 {
            if !saw_type {
                saw_type = kind == K::TYPE_KW;
            } else if kind == K::L_ANGLE {
                angle_depth = angle_depth.checked_add(1)?;
            } else if kind == K::R_ANGLE {
                // The raw token stream splits `->`. Its second token must not
                // expose a later generic default as the alias's top-level `=`.
                if t == start || kind_at(t - 1) != K::MINUS {
                    angle_depth = angle_depth.saturating_sub(1);
                }
            } else if kind == K::EQ && angle_depth == 0 {
                eq_at = Some(t);
                break;
            }
        }
    }
    let rhs = eq_at?.checked_add(1)?;
    if rhs.checked_add(3)? >= end {
        return None;
    }
    // Collect path prefix up to `(` (supports `Partial(User)` and `meta::Partial(User)`).
    let mut lparen = None;
    let mut scan = rhs;
    while scan < end {
        let kind = kind_at(scan);
        if kind == K::L_PAREN {
            lparen = Some(scan);
            break;
        }
        if !matches!(kind, K::IDENT | K::COLON | K::SELF_KW | K::SUPER_KW | K::CRATE_KW) {
            return None;
        }
        scan += 1;
    }
    let lp = lparen?;
    if lp == rhs {
        return None;
    }
    // Find matching `)` at depth 0.
    let rp = group_close(lp + 1..end, K::L_PAREN, K::R_PAREN, kind_at)?;
    // Ensure nothing follows `)` except `;` (or `where` clause).
    if rp + 1 < end {
        let after = kind_at(rp + 1);
        if !matches!(after, K::SEMICOLON | K::WHERE_KW) {
            return None;
        }
    }

    let fn_lo = usize::try_from(view.token_ranges.get(rhs)?.start).ok()?;
    let fn_hi = usize::try_from(view.token_ranges.get(lp - 1)?.end).ok()?;
    let fn_name = core::str::from_utf8(view.strings.get(fn_lo..fn_hi)?).ok()?.trim();

    let arg_text = if lp + 1 < rp {
        let arg_lo = usize::try_from(view.token_ranges.get(lp + 1)?.start).ok()?;
        let arg_hi = usize::try_from(view.token_ranges.get(rp - 1)?.end).ok()?;
        core::str::from_utf8(view.strings.get(arg_lo..arg_hi)?).ok()?.trim()
    } else {
        ""
    };

    Some(ComptimeTypeCall {
        alias_item: item,
        alias_name: view.item_name_text(idx),
        fn_name,
        arg_text,
        parent_item: *view.item_parent.get(idx)?,
    })
}

/// One template associated item extracted from a `comptime for` block in a lowered [`ZirView`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZirComptimeForTemplateItem<'a> {
    pub item: ItemIdx,
    pub kind: AssocItemKind,
    pub vis: FieldVis,
    pub name_template: &'a str,
    pub body_snippet: &'a str,
}

/// Extracted `comptime for <loop_var> in <iter_target> { ... }` block inside an `impl` item.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZirComptimeForBlock<'a> {
    pub impl_item: ItemIdx,
    pub for_inst: ZirInst,
    pub loop_var: &'a str,
    pub iter_target: &'a str,
    pub token_range: RangeU32,
}

/// Extracts all `comptime for <var> in <expr> { ... }` blocks inside `impl_item` directly from
/// a lowered [`ZirView`] (strictly gated on `!view.extensions.is_none()`).
pub fn extract_comptime_for_blocks<'a>(
    view: ZirView<'a>,
    impl_item: ItemIdx,
) -> CapVec<ZirComptimeForBlock<'a>> using alloc: Alloc<'_> {
    if view.extensions.is_none() {
        return CapVec::new();
    }
    let Ok(idx) = usize::try_from(impl_item.0) else { return CapVec::new() };
    if view.item_kind.get(idx).copied() != Some(ItemKind::Impl.byte()) {
        return CapVec::new();
    }
    let Some(body) = view.item_body_range.get(idx) else { return CapVec::new() };
    let mut out = crate::scratch::guard(CapVec::<ZirComptimeForBlock<'a>>::new(), alloc);
    for inst in body.start..body.end {
        let Ok(i) = usize::try_from(inst) else { return CapVec::new() };
        let Some(&tag) = view.tags.get(i) else { break };
        // A nested method or local impl owns its own loops.
        if tag != ZirTag::Loop.byte() || view.inst_item.get(i) != Some(&impl_item.0) {
            continue;
        }
        let Some(&data) = view.data.get(i) else { break };
        if data & 0xffff != u64::from(u16::from(K::FOR_EXPR)) {
            continue;
        }
        let Some(&toks) = view.inst_tokens.get(i) else { break };
        let Ok(start) = usize::try_from(toks.start) else { return CapVec::new() };
        let Ok(end) = usize::try_from(toks.end) else { return CapVec::new() };
        let Some(words) = view.raw_tokens.get(start..end) else { continue };
        let [_, for_word, _, in_word, rest @ ..] = words else { continue };
        if parser::token_word(*for_word).is_err() || parser::token_word(*in_word).is_err() {
            continue;
        }
        // Must start with `comptime` + `for` + `<var>` + `in`.
        let t0 = view.raw_token_text(start);
        let k1 = parser::word_kind(*for_word);
        if t0 != "comptime" || k1 != K::FOR_KW {
            continue;
        }
        let loop_var = view.raw_token_text(start + 2);
        if parser::word_kind(*in_word) != K::IN_KW {
            continue;
        }
        let mut len = 0usize;
        for &w in rest {
            if parser::token_word(w).is_err() {
                return CapVec::new();
            }
            if parser::word_kind(w) == K::L_CURLY {
                break;
            }
            len += 1;
        }
        if len == rest.len() {
            continue;
        }
        let Some(iter) = view.token_ranges.get(start + 4..start + 4 + len) else { continue };
        let (Some(first), Some(last)) = (iter.first(), iter.last()) else { continue };
        let Ok(iter_lo) = usize::try_from(first.start) else { return CapVec::new() };
        let Ok(iter_hi) = usize::try_from(last.end) else { return CapVec::new() };
        let Some(iter_target) =
            view.strings.get(iter_lo..iter_hi).and_then(|b| core::str::from_utf8(b).ok())
        else {
            continue;
        };
        if out.try_push(ZirComptimeForBlock {
            impl_item,
            for_inst: ZirInst(inst),
            loop_var,
            iter_target: iter_target.trim(),
            token_range: toks,
        }).is_err() {
            return CapVec::new();
        }
    }
    out.into_inner()
}

// ExpandedAssocList keeps the declaration text but has no modifier column.
// A suffix has no function header. Body diagnostics cannot change written modifiers.
fn template_fn_modifiers(
    text: &str, edition: Edition, extensions: Extensions,
    verification: parser::VerificationEnabled, alloc: Alloc<'_>,
) -> Option<u8> {
    let lexed = parser::LexedStr::new(edition, text);
    let input = lexed.to_input(edition);
    // Ordinary comments and whitespace are already trivia. Skip file-level
    // attributes and inner docs, leaving outer attributes on the declaration.
    let tokens = input.tokens();
    let mut start = 0;
    loop {
        if matches!(tokens.kind(start), K::SHEBANG | K::FRONTMATTER | K::INNER_DOC_COMMENT) {
            start += 1;
        } else if tokens.kind(start) == K::POUND && tokens.kind(start + 1) == K::BANG
            && tokens.kind(start + 2) == K::L_BRACK
        {
            start += 3;
            let mut depth = 1usize;
            while depth != 0 {
                let kind = tokens.kind(start);
                if kind == K::EOF {
                    return None;
                }
                if kind == K::L_BRACK {
                    depth += 1;
                } else if kind == K::R_BRACK {
                    depth -= 1;
                }
                start += 1;
            }
        } else {
            break;
        }
    }
    // A caller may supply just the signature suffix, the body, or no snippet.
    if matches!(tokens.kind(start), K::EOF | K::L_PAREN | K::L_ANGLE | K::L_CURLY) {
        return Some(0);
    }
    let words = input.words().get(start..)?;
    let tokens = if start == 0 { tokens } else { parser::Tokens::new(words, true) };
    let mut adapted = crate::scratch::vector::<u32>(alloc);
    let tokens = crate::syntax::metatype_tokens(
        tokens, words, true, extensions, false, &mut adapted,
    ).with_verification(verification);
    let (output, kind, consumed) = parser::Reparser::comptime_for_item()
        .parse(tokens).into_first_node()?;
    if kind != K::FN || consumed != tokens.len() {
        return None;
    }
    parser::FnQualifier::fold_steps(output.iter(), 0, |flags, q| {
        flags | crate::lower::fn_modifier_flag(q)
    })
}

fn assoc_kind(byte: u8) -> Option<AssocItemKind> {
    match ItemKind::from_byte(byte)? {
        ItemKind::Fn => Some(AssocItemKind::Fn),
        ItemKind::Const => Some(AssocItemKind::Const),
        ItemKind::Type => Some(AssocItemKind::Type),
        ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Trait | ItemKind::Impl
        | ItemKind::Mod | ItemKind::Use | ItemKind::Static | ItemKind::MacroDef | ItemKind::MacroCall
        | ItemKind::ExternBlock | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field
        | ItemKind::MacroRules | ItemKind::TraitAlias | ItemKind::Machine => None,
    }
}

/// Collects the template associated items declared directly inside `block` from `view`.
pub fn extract_comptime_for_template_items<'a>(
    view: ZirView<'a>,
    block: ZirComptimeForBlock<'a>,
) -> CapVec<ZirComptimeForTemplateItem<'a>> using alloc: Alloc<'_> {
    // The loop's preorder instruction range indexes only its own declarations.
    // Jump over each child subtree, including any items nested in its body.
    let Ok(root) = usize::try_from(block.for_inst.0) else { return CapVec::new() };
    if view.tags.get(root).copied() != Some(ZirTag::Loop.byte()) {
        return CapVec::new();
    }
    let Some(&data) = view.data.get(root) else { return CapVec::new() };
    let Ok(width) = usize::try_from(data >> 32) else { return CapVec::new() };
    let Some(end) = root.checked_add(width).filter(|&n| n <= view.tags.len()) else {
        return CapVec::new();
    };
    let mut out = crate::scratch::guard(CapVec::<ZirComptimeForTemplateItem<'a>>::new(), alloc);
    let mut cursor = root + 1;
    let outline = view.outline();
    while cursor < end {
        let inst = cursor;
        cursor += 1;
        let Some(&owner) = view.inst_item.get(inst) else { return CapVec::new() };
        let item = ItemIdx(owner);
        let Ok(i) = usize::try_from(item.0) else { return CapVec::new() };
        if view.item_parent.get(i) != Some(&block.impl_item.0)
            || view.item_sig_range.get(i).and_then(|sig| usize::try_from(sig.start).ok()) != Some(inst)
        {
            continue;
        }
        let Some(body) = view.item_body_range.get(i) else { return CapVec::new() };
        let Ok(body_end) = usize::try_from(body.end) else { return CapVec::new() };
        cursor = cursor.max(body_end);
        let Some(toks) = view.item_tokens.get(i) else { return CapVec::new() };
        if toks.start < block.token_range.start || toks.end > block.token_range.end {
            continue;
        }
        let Some(kind) = view.item_kind.get(i).copied().and_then(assoc_kind) else { continue };
        // PUBLIC on parsed instructions means a `pub` token was present.
        // Only an unrestricted declaration may export a synthetic PUBLIC bit.
        let Some(child) = outline.item(item) else { return CapVec::new() };
        let vis = match child.visibility() {
            WrittenVis::Pub => FieldVis::Pub,
            WrittenVis::Crate => FieldVis::PubCrate,
            WrittenVis::Super => FieldVis::PubSuper,
            WrittenVis::In(path) => {
                let Ok(start) = usize::try_from(path.start) else { return CapVec::new() };
                let Ok(end) = usize::try_from(path.end) else { return CapVec::new() };
                match view.strings.get(start..end) {
                    Some(b"crate") => FieldVis::PubCrate,
                    Some(b"super") => FieldVis::PubSuper,
                    // FieldVis cannot encode arbitrary paths. Keep the original
                    // spelling in the snippet and never widen its visibility.
                    Some(_) => FieldVis::Private,
                    None => return CapVec::new(),
                }
            }
            WrittenVis::Private | WrittenVis::SelfOnly | WrittenVis::WithoutIn(_) => FieldVis::Private,
        };
        let name_template = view.item_name_text(i);
        let Some(body_snippet) = view.item_source_text(i) else { return CapVec::new() };
        if out.try_push(ZirComptimeForTemplateItem {
            item,
            kind,
            vis,
            name_template,
            body_snippet,
        }).is_err() {
            return CapVec::new();
        }
    }
    out.into_inner()
}

/// Reads the auxiliary detail string recorded by [`synthesize_struct_slab`] (field type spelling
/// or struct repr) or [`expand_impl_for_to_slab`] (associated item signature/body snippet).
pub fn synthesized_item_detail_text<'a>(view: ZirView<'a>, index: usize) -> Option<&'a str> {
    let p = usize::try_from(*view.item_name.get(index)?).ok()?;
    let &[_, _, offset, len, ..] = view.extra.get(p..)? else { return None };
    let start = usize::try_from(offset).ok()?;
    let end = start.checked_add(usize::try_from(len).ok()?)?;
    core::str::from_utf8(view.strings.get(start..end)?).ok()
}

/// Extracts the receiver type text of an `ItemKind::Impl` header (`impl Receiver { ... }` or
/// `impl Trait for Receiver { ... }`) directly from `view`'s signature tokens.
pub fn extract_impl_receiver_name<'a>(view: ZirView<'a>, impl_item: ItemIdx) -> Option<&'a str> {
    let idx = usize::try_from(impl_item.0).ok()?;
    if *view.item_kind.get(idx)? != ItemKind::Impl.byte() {
        return None;
    }
    // The parser already delimited the generic list, optional trait and
    // receiver. Walk only direct children of IMPL. Neither split nor joined
    // arrows inside a type can terminate a generic list or introduce a `for`.
    let sig = *view.item_sig_range.get(idx)?;
    let mut cursor = usize::try_from(sig.start).ok()?.checked_add(1)?;
    let end = usize::try_from(sig.end).ok()?;
    let mut after_impl = false;
    let mut receiver = None;
    while cursor < end {
        let tag = *view.tags.get(cursor)?;
        let data = *view.data.get(cursor)?;
        let syntax = u16::try_from(data & 0xffff).ok()?;
        if tag == ZirTag::Token.byte() {
            if syntax == u16::from(K::IMPL_KW) {
                after_impl = true;
            } else if syntax == u16::from(K::FOR_KW) {
                receiver = None;
            }
            cursor += 1;
        } else if tag == ZirTag::MacroCall.byte() {
            cursor += 1;
        } else {
            if syntax == u16::from(K::WHERE_CLAUSE) || syntax == u16::from(K::IMPL_DELEGATE) {
                break;
            }
            if after_impl && syntax != u16::from(K::GENERIC_PARAM_LIST) {
                receiver = Some(*view.inst_tokens.get(cursor)?);
            }
            let width = usize::try_from(data >> 32).ok()?;
            if width == 0 {
                return None;
            }
            cursor = cursor.checked_add(width)?;
        }
    }
    let tokens = receiver?;
    if tokens.start >= tokens.end {
        return None;
    }
    let first = usize::try_from(tokens.start).ok()?;
    let last = usize::try_from(tokens.end - 1).ok()?;
    let lo = usize::try_from(view.token_ranges.get(first)?.start).ok()?;
    let hi = usize::try_from(view.token_ranges.get(last)?.end).ok()?;
    core::str::from_utf8(view.strings.get(lo..hi)?).ok()
}

/// Collects explicit (non-`comptime for`) associated items already declared on `impl_item`
/// along with their [`AssocItemKind`] for namespace-aware collision checking.
pub fn extract_explicit_impl_items<'a>(
    view: ZirView<'a>,
    impl_item: ItemIdx,
    for_blocks: &[ZirComptimeForBlock<'_>],
) -> CapVec<ExistingAssocItem<'a>> using alloc: Alloc<'_> {
    let Ok(idx) = usize::try_from(impl_item.0) else { return CapVec::new() };
    if view.item_kind.get(idx).copied() != Some(ItemKind::Impl.byte()) {
        return CapVec::new();
    }
    // An item belongs to a loop iff a loop starting no later than the item
    // reaches its end. Prefix maxima cover nested and unordered loop ranges.
    let Ok(storage) = CapVec::<RangeU32>::try_with_capacity(for_blocks.len()) else {
        return CapVec::new();
    };
    let mut ranges = crate::scratch::guard(storage, alloc);
    for block in for_blocks {
        if ranges.try_push(block.token_range).is_err() {
            return CapVec::new();
        }
    }
    if ranges.as_slice().windows(2).any(|pair| matches!(pair, [a, b] if a.start > b.start)) {
        ranges.sort_unstable_by_key(|range| range.start);
    }
    let mut past = 0;
    let mut furthest = 0;
    // Items and extracted loops are both in preorder. Merge once within
    // this impl, retaining the furthest enclosing end for nested loops.
    let first = idx + 1;
    let Ok(size) = usize::try_from(view.item_subtree_size(impl_item.0)) else {
        return CapVec::new();
    };
    let Some(end) = idx.checked_add(size)
        .filter(|&n| n <= view.item_kind.len()) else {
        return CapVec::new();
    };
    let mut out = crate::scratch::guard(CapVec::<ExistingAssocItem<'a>>::new(), alloc);
    for i in first..end {
        if view.item_parent.get(i) != Some(&impl_item.0) {
            continue;
        }
        let Some(toks) = view.item_tokens.get(i) else { return CapVec::new() };
        while let Some(range) = ranges.get(past) {
            if range.start > toks.start {
                break;
            }
            furthest = furthest.max(range.end);
            past += 1;
        }
        if past != 0 && toks.end <= furthest {
            continue;
        }
        let Some(kind) = view.item_kind.get(i).copied().and_then(assoc_kind) else { continue };
        let name = view.item_name_text(i);
        if !name.is_empty() && out.try_push(ExistingAssocItem { kind, name }).is_err() {
            return CapVec::new();
        }
    }
    drop(ranges);
    out.into_inner()
}

fn push_zir_name_with_detail(
    file: &mut ZirFile,
    name: &str,
    detail: &str,
) -> Result<u32, ParseError> using alloc: Alloc<'_> {
    let name_start = u32::try_from(file.strings.len()).map_err(ParseError::size_limit)?;
    let name_len = u32::try_from(name.len()).map_err(ParseError::size_limit)?;
    let detail_start = name_start.checked_add(name_len).ok_or(ParseError::TooLarge)?;
    let detail_len = u32::try_from(detail.len()).map_err(ParseError::size_limit)?;
    detail_start.checked_add(detail_len).ok_or(ParseError::TooLarge)?;
    let ptr = u32::try_from(file.extra.len()).map_err(ParseError::size_limit)?;
    ptr.checked_add(4).ok_or(ParseError::TooLarge)?;
    file.strings.try_extend_from_slice(name.as_bytes()).map_err(ParseError::allocation)?;
    file.strings.try_extend_from_slice(detail.as_bytes()).map_err(ParseError::allocation)?;
    file.extra.try_extend_from_slice(&[name_start, name_len, detail_start, detail_len])
        .map_err(ParseError::allocation)?;
    Ok(ptr)
}

fn push_synth_inst(file: &mut ZirFile, tag: ZirTag, flag: u8, data: u64, item: u32) -> Result<(), ParseError>
using alloc: Alloc<'_>
{
    file.tags.try_push(tag.byte()).map_err(ParseError::refused)?;
    file.flags.try_push(flag).map_err(ParseError::refused)?;
    file.data.try_push(data).map_err(ParseError::refused)?;
    file.inst_tokens.try_push(RangeU32 { start: 0, end: 0 }).map_err(ParseError::refused)?;
    file.inst_item.try_push(item).map_err(ParseError::refused)?;
    file.inst_span_delta.try_push(0).map_err(ParseError::refused)?;
    file.inst_span_delta.try_push(0).map_err(ParseError::refused)?;
    Ok(())
}

// Synthesized items have one signature instruction followed by their children.
// Their key commits to the whole item, so it covers both fingerprint columns.
fn push_synth_item(
    file: &mut ZirFile,
    kind: ItemKind,
    metadata: ItemMetadata,
    parent: u32,
    name_ptr: u32,
    insts: RangeU32,
    hash: [u8; 32],
) -> Result<(), ParseError> using alloc: Alloc<'_> {
    file.item_kind.try_push(kind.byte()).map_err(ParseError::refused)?;
    file.item_flags.try_push(0).map_err(ParseError::refused)?;
    file.item_metadata.try_push(metadata).map_err(ParseError::refused)?;
    file.item_parent.try_push(parent).map_err(ParseError::refused)?;
    file.item_name.try_push(name_ptr).map_err(ParseError::refused)?;
    file.item_disambig.try_push(0).map_err(ParseError::refused)?;
    let body = insts.start.checked_add(1).ok_or(ParseError::TooLarge)?;
    file.item_sig_range.try_push(RangeU32 { start: insts.start, end: body }).map_err(ParseError::refused)?;
    file.item_body_range.try_push(RangeU32 { start: body, end: insts.end }).map_err(ParseError::refused)?;
    file.item_sig_hash.try_push(hash).map_err(ParseError::refused)?;
    file.item_body_hash.try_push(hash).map_err(ParseError::refused)?;
    file.item_file_starts.try_push(file.source_len).map_err(ParseError::refused)?;
    file.item_tokens.try_push(RangeU32 { start: 0, end: 0 }).map_err(ParseError::refused)?;
    file.item_sig_tokens.try_push(RangeU32 { start: 0, end: 0 }).map_err(ParseError::refused)?;
    Ok(())
}

fn derive_child_hash(
    domain: &str,
    parent_key: &[u8; 32],
    index: u32,
    name: &str,
    ty_key: &[u8; 32],
) -> Result<[u8; 32], ParseError> {
    let mut h = Hasher::new_derive_key(domain);
    h.update(parent_key);
    h.update(&index.to_le_bytes());
    let name_len = u64::try_from(name.len()).map_err(ParseError::size_limit)?;
    h.update(&name_len.to_le_bytes());
    h.update(name.as_bytes());
    h.update(ty_key);
    Ok(h.finalize())
}

#[cfg(test)]
mod tests {
    use blaze_comptime::{
        AssocItemTemplate, ComptimeTypeArena, FieldDesc, PrimType, StructRepr, TypeKey,
        expand_impl_for, synthesize_partial, synthesize_soa_columns,
    };

    use super::{
        AssocItemKind, Edition, ExistingAssocItem, Extensions, FieldVis, ItemIdx, ItemKind,
        blaze_flags, expand_impl_for_to_slab, expand_impl_for_to_slab_with_verification,
        extract_comptime_for_blocks,
        extract_comptime_for_template_items, extract_comptime_type_alias, extract_explicit_impl_items,
        extract_impl_receiver_name, inst_flags, synthesize_struct_slab, synthesized_item_detail_text,
        template_fn_modifiers,
    };
    use crate::lower_file;
    use crate::scratch::guard;

    #[test]
    fn impl_receiver_uses_parsed_types_across_arrows() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = br#"
            impl<F: Fn() -> u8> W<F> {}
            impl<F: Fn() -> u8> Trait<fn() -> u8> for W<F> where F: Copy {}
            impl Trait for W<fn() -> u8> {}
        "#;
        with alloc = alloc {
            let file = guard(lower_file(src, Edition::Edition2024, Extensions::NONE).map_err(|_| "lower impls")?, alloc);
            let view = file.view();
            assert_eq!(extract_impl_receiver_name(view, ItemIdx(0)), Some("W<F>"));
            assert_eq!(extract_impl_receiver_name(view, ItemIdx(1)), Some("W<F>"));
            assert_eq!(extract_impl_receiver_name(view, ItemIdx(2)), Some("W<fn() -> u8>"));
        }
        Ok(())
    }

    #[test]
    fn impl_loops_partition_restricted_templates_and_explicit_items() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            impl W {
                comptime for f in S::FIELDS {
                    pub(crate) const unsafe fn get_{f.name}() {}
                    pub(super) async fn set_{f.name}() {}
                }
                fn between() {}
                comptime for f in S::FIELDS {
                    pub(self) fn local_{f.name}() {}
                    pub(in crate::nested) fn scoped_{f.name}() {}
                }
            }
            impl Other { fn outside() {} }
        "#;
        with alloc = alloc {
            let file = guard(lower_file(src, Edition::Edition2024, ext).map_err(|_| "lower impls")?, alloc);
            let view = file.view();
            let blocks = guard(extract_comptime_for_blocks(view, ItemIdx(0)), alloc);
            assert_eq!(blocks.len(), 2);
            let first = guard(extract_comptime_for_template_items(view, blocks[0]), alloc);
            let second = guard(extract_comptime_for_template_items(view, blocks[1]), alloc);
            assert_eq!(first.len(), 2);
            assert_eq!(second.len(), 2);
            assert_eq!(first[0].vis, FieldVis::PubCrate);
            assert_eq!(first[1].vis, FieldVis::PubSuper);
            assert_eq!(second[0].vis, FieldVis::Private);
            assert_eq!(second[1].vis, FieldVis::Private);
            let reversed = [blocks[1], blocks[0]];
            let explicit = guard(extract_explicit_impl_items(view, ItemIdx(0), &reversed), alloc);
            assert_eq!(explicit.as_slice(), &[ExistingAssocItem { kind: AssocItemKind::Fn, name: "between" }]);
        }
        Ok(())
    }

    #[test]
    fn template_modifiers_stop_before_suffix_types() {
        let alloc = blaze_own::testing::heap().alloc();
        let classify = |text: &str| template_fn_modifiers(
            text, Edition::Edition2024, Extensions::ALL_BLAZE, parser::VerificationEnabled::Enabled, alloc,
        );
        for (text, flags) in [
            ("pub comptime fn Pair(T: type, U: type) -> type { T }", inst_flags::COMPTIME),
            ("comptime fn f() -> type { type }", inst_flags::COMPTIME),
            ("#[cfg_attr(any(), marker(comptime fn))] fn f() {}", 0),
            ("#[cfg_attr(any(), marker(fn))] ghost fn f() {}", 0),
            ("#[attr(comptime)] fn f() { const X: usize = 1; }", 0),
            ("pub(crate) fn f(self) -> unsafe fn() { callback }", 0),
            ("#[attr(unsafe)] pub /* visibility */ (in crate::m) async fn f() -> unsafe fn() {}", inst_flags::ASYNC),
            ("#[attr(unsafe, fn)] async ghost fn f() -> unsafe fn() {}", inst_flags::ASYNC),
            ("pure proof fn f() { ghost { proof { } } }", inst_flags::PURE),
            ("const spec fn f() {}", inst_flags::CONST),
            ("gen unsafe fn f() -> u8 { yield 1; }", inst_flags::UNSAFE),
            ("unsafe fn f<T>() {}", inst_flags::UNSAFE),
            ("unsafe fn f<const N: usize>() {}", inst_flags::UNSAFE),
            ("#[inline] unsafe fn f() {}", inst_flags::UNSAFE),
            ("unsafe fn f() -> impl Trait { value }", inst_flags::UNSAFE),
            ("unsafe fn f(x: impl Trait) {}", inst_flags::UNSAFE),
        ] {
            assert_eq!(classify(text), Some(flags), "{text}");
        }
        for suffix in [
            "",
            "(&self) -> unsafe fn() { callback }",
            "<const N: usize, F: Fn(unsafe fn())>(&self) {}",
            "{ const F: unsafe fn() = callback; }",
        ] {
            assert_eq!(classify(suffix), Some(0), "{suffix}");
        }
        for invalid in [
            "pub () {}", "pub (self) -> T { value }",
            "#[attr(async, unsafe)] pub(crate) (&self) -> unsafe fn() { callback }",
            "gen unsafe", "fn f() {} gen unsafe", "safe fn f() {}",
            "ghost proof fn f() {}", "const X: usize = 1;", "#![attr([x]) unsafe fn f() {}",
        ] {
            assert_eq!(classify(invalid), None, "{invalid}");
        }
    }

    #[test]
    fn extracted_templates_inherit_file_verification() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = br#"
            #![feature(blaze_verify)]
            impl S {
                comptime for f in S::FIELDS {
                    pub async ghost fn get_{f.name}() { proof {} }
                }
            }
        "#;
        with alloc = alloc {
            let file = guard(
                lower_file(src, Edition::Edition2024, Extensions::ALL_BLAZE).map_err(|_| "lower source")?,
                alloc,
            );
            let view = file.view();
            assert!(view.verification.is_enabled());
            let blocks = guard(extract_comptime_for_blocks(view, ItemIdx(0)), alloc);
            let [block] = blocks.as_slice() else { return Err("expected one loop") };
            let items = guard(extract_comptime_for_template_items(view, *block), alloc);
            let [item] = items.as_slice() else { return Err("expected one template") };
            let template = AssocItemTemplate {
                kind: item.kind,
                vis: item.vis,
                name_template: item.name_template,
                body_snippet: item.body_snippet,
            };
            let mut arena = guard(ComptimeTypeArena::new(), alloc);
            let ty = arena.prim(PrimType::U64).map_err(|_| "intern primitive")?;
            let source = arena.register_source_struct(
                "S", TypeKey::of_named("S"), StructRepr::Rust, &[FieldDesc::pub_field("id", ty)],
            ).map_err(|_| "register struct")?;
            let expanded = guard(
                expand_impl_for(&arena, source, block.loop_var, &[template], &[]).map_err(|_| "expand")?,
                alloc,
            );
            // File attributes are outside the extracted template. Hold the expansion
            // constant so only the verification mode can change the impl fingerprint.
            let inferred = guard(
                expand_impl_for_to_slab("S", &expanded, view.edition, view.extensions)
                    .map_err(|_| "lower snippet")?,
                alloc,
            );
            assert!(!inferred.view().verification.is_enabled());
            let slab = guard(
                expand_impl_for_to_slab_with_verification(
                    "S", &expanded, view.edition, view.extensions, view.verification,
                ).map_err(|_| "lower with source settings")?,
                alloc,
            );
            assert_eq!(slab.view().verification, view.verification);
            assert_eq!(slab.view().item_name_text(1), "get_id");
            assert_eq!(slab.view().flags.get(1), Some(&(inst_flags::PUBLIC | inst_flags::ASYNC)));
            assert_ne!(slab.view().item_sig_hash.first(), inferred.view().item_sig_hash.first());
        }
        Ok(())
    }

    #[test]
    fn impl_slab_verification_is_shared_across_templates() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        with alloc = alloc {
            let mut arena = guard(ComptimeTypeArena::new(), alloc);
            let ty = arena.prim(PrimType::U64).map_err(|_| "intern primitive")?;
            let source = arena.register_source_struct(
                "S", TypeKey::of_named("S"), StructRepr::Rust, &[FieldDesc::pub_field("id", ty)],
            ).map_err(|_| "register struct")?;
            for (enabled, body_snippet) in [
                (false, "// #![feature(blaze_verify)]\nunsafe fn set_{f.name}() {}"),
                (true, "#![feature(blaze_verify)]\nunsafe fn set_{f.name}() {}"),
                (true, "#![feature(blaze_verify)]\n//! docs\nunsafe fn set_{f.name}() {}"),
                (true, "/*! docs */ /* note */ #![feature(blaze_verify)] /*! more */ unsafe fn set_{f.name}() {}"),
            ] {
                let templates = [
                    AssocItemTemplate {
                        kind: AssocItemKind::Fn, vis: FieldVis::Private,
                        name_template: "get_{f.name}",
                        body_snippet: "async fn get_{f.name}() { proof {} }",
                    },
                    AssocItemTemplate {
                        kind: AssocItemKind::Fn, vis: FieldVis::Private,
                        name_template: "set_{f.name}", body_snippet,
                    },
                ];
                let expanded = guard(
                    expand_impl_for(&arena, source, "f", &templates, &[]).map_err(|_| "expand templates")?,
                    alloc,
                );
                let slab = guard(
                    expand_impl_for_to_slab("S", &expanded, Edition::Edition2024, ext)
                        .map_err(|_| "lower impl slab")?,
                    alloc,
                );
                let view = slab.view();
                assert_eq!(view.verification.is_enabled(), enabled);
                assert_eq!(view.flags.get(1), Some(&inst_flags::ASYNC));
                assert_eq!(view.flags.get(2), Some(&inst_flags::UNSAFE));
                // The snippets also differ in their expansion digest. Pin the
                // verification byte independently for each expected impl key.
                let mut expected = blaze_blake3::Hasher::new_derive_key(super::SYNTH_IMPL_HASH_DOMAIN);
                expected.update(&[crate::syntax::edition_byte(Edition::Edition2024), ext.bits()]);
                expected.update(&[u8::from(enabled)]);
                expected.update(&1u64.to_le_bytes());
                expected.update(b"S");
                expected.update(&expanded.digest());
                assert_eq!(view.item_sig_hash.first(), Some(&expected.finalize()));
            }
        }
        Ok(())
    }

    #[test]
    fn synthetic_signatures_preserve_modifiers_and_commit_to_the_receiver() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        with alloc = alloc {
            let mut arena = guard(ComptimeTypeArena::new(), alloc);
            let ty = arena.prim(PrimType::U64).map_err(|_| "intern primitive")?;
            let source = arena.register_source_struct(
                "S", TypeKey::of_named("S"), StructRepr::Rust,
                &[FieldDesc::pub_field("id", ty), FieldDesc::pub_field("other", ty)],
            ).map_err(|_| "register struct")?;
            let templates = [
                AssocItemTemplate {
                    kind: AssocItemKind::Fn, vis: FieldVis::PubCrate,
                    name_template: "get_{f.name}",
                    body_snippet: "pub(crate) const /* async */ unsafe fn get_{f.name}() {}",
                },
                AssocItemTemplate {
                    kind: AssocItemKind::Fn, vis: FieldVis::Pub,
                    name_template: "set_{f.name}",
                    body_snippet: "#[attr(unsafe)] pub async fn set_{f.name}() { unsafe {} }",
                },
                AssocItemTemplate {
                    kind: AssocItemKind::Fn, vis: FieldVis::Private,
                    name_template: "read_{f.name}",
                    body_snippet: "fn read_{f.name}() {}",
                },
                AssocItemTemplate {
                    kind: AssocItemKind::Fn, vis: FieldVis::Private,
                    name_template: "stream_{f.name}",
                    body_snippet: "gen fn stream_{f.name}() -> u8 { yield 1; }",
                },
                AssocItemTemplate {
                    kind: AssocItemKind::Fn, vis: FieldVis::Private,
                    name_template: "suffix_{f.name}",
                    body_snippet: "(&self) -> unsafe fn() { callback }",
                },
            ];
            let expanded = guard(expand_impl_for(&arena, source, "f", &templates, &[]).map_err(|_| "expand templates")?, alloc);
            let slab = guard(expand_impl_for_to_slab("A<u8>", &expanded, Edition::Edition2024, ext).map_err(|_| "lower impl slab")?, alloc);
            let view = slab.view();
            assert_eq!(view.flags[1], inst_flags::CONST | inst_flags::UNSAFE);
            assert_eq!(view.flags[2], inst_flags::PUBLIC | inst_flags::ASYNC);
            assert_eq!(view.flags.get(5), Some(&0));
            // A synthetic FnSig has no structural children to rule out body dependencies.
            for item in 1..=templates.len() {
                let repeated = item + templates.len();
                assert_eq!(view.flags.get(item), view.flags.get(repeated));
                assert_eq!(view.item_flags.get(item), view.item_flags.get(repeated));
                assert!(view.item_exports_body(item));
                assert!(view.item_exports_body(repeated));
            }
            for receiver in ["B<u8>", "A<u16>"] {
                let other = guard(expand_impl_for_to_slab(receiver, &expanded, Edition::Edition2024, ext).map_err(|_| "lower alternate impl slab")?, alloc);
                for i in 0..view.item_kind.len() {
                    assert_ne!(view.item_sig_hash[i], other.view().item_sig_hash[i]);
                    assert_ne!(view.item_body_hash[i], other.view().item_body_hash[i]);
                }
            }
            let malformed = AssocItemTemplate {
                kind: AssocItemKind::Fn, vis: FieldVis::Private,
                name_template: "broken_{f.name}", body_snippet: "//! docs\ngen unsafe",
            };
            let invalid = guard(
                expand_impl_for(&arena, source, "f", &[malformed], &[]).map_err(|_| "expand malformed template")?,
                alloc,
            );
            let result = expand_impl_for_to_slab("A<u8>", &invalid, Edition::Edition2024, ext)
                .map(|slab| guard(slab, alloc));
            assert!(matches!(result, Err(crate::ParseError::BadExpansion("invalid function template header"))));
        }
        Ok(())
    }

    #[test]
    fn synthesized_struct_slab_passes_validate_with_zero_tokens() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        with alloc = alloc {
            let mut arena = guard(ComptimeTypeArena::new(), alloc);
            let u64_ty = arena.prim(PrimType::U64).map_err(|_| "intern u64")?;
            let f32_ty = arena.prim(PrimType::F32).map_err(|_| "intern f32")?;
            let user_ty = arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("id", u64_ty),
                        FieldDesc::private_field("score", f32_ty),
                    ],
                )
                .map_err(|_| "register User")?;

            let patch_ty = synthesize_partial(&mut arena, user_ty).map_err(|_| "synthesize partial")?;
            let entry = arena.get_synthesized_by_ty(patch_ty).ok_or("missing partial")?;
            let slab = guard(
                synthesize_struct_slab("UserPatch", entry, &arena, Edition::Edition2024, ext)
                    .map_err(|_| "synthesized struct slab")?,
                alloc,
            );

            // Zero re-lexing / zero token streams, yet valid first-class ZIR!
            assert!(slab.file.raw_tokens.is_empty());
            slab.view().validate().map_err(|_| "valid ZirView")?;
            assert_eq!(slab.file.item_count(), 3);
            assert_eq!(slab.file.item_kind[0], ItemKind::Struct.byte());
            assert_eq!(slab.file.item_name_text(0), "UserPatch");
            assert_eq!(slab.file.item_sig_hash[0], entry.key.0);
            assert_eq!(slab.file.item_metadata(0).blaze & blaze_flags::REFLECT, blaze_flags::REFLECT);
            assert_eq!(slab.file.item_kind[1], ItemKind::Field.byte());
            assert_eq!(slab.file.item_name_text(1), "id");
            assert_eq!(synthesized_item_detail_text(slab.view(), 1), Some("Option<u64>"));
            assert_eq!(slab.file.item_parent[1], 0);
            assert_eq!(slab.file.item_name_text(2), "score");
            assert_eq!(synthesized_item_detail_text(slab.view(), 2), Some("Option<f32>"));
            assert_eq!(slab.file.item_parent[2], 0);

            // SoaColumns(Particle) slab validates identically.
            let soa_ty = synthesize_soa_columns(&mut arena, user_ty).map_err(|_| "synthesize columns")?;
            let soa_entry = arena.get_synthesized_by_ty(soa_ty).ok_or("missing columns")?;
            let soa_slab = guard(
                synthesize_struct_slab("UserSoa", soa_entry, &arena, Edition::Edition2024, ext)
                    .map_err(|_| "soa slab")?,
                alloc,
            );
            soa_slab.view().validate().map_err(|_| "valid SoA ZirView")?;
            assert_eq!(soa_slab.file.item_name_text(0), "UserSoa");
        }
        Ok(())
    }

    #[test]
    fn extracts_comptime_type_aliases_and_impl_for_blocks_from_lowered_zir() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            #[doc = "User patch alias"]
            type UserPatch<Unused = u8> = Partial(User);
            impl<T: Reflect> HasPartial for T {
                type Patch = Partial(T);
            }
            impl User {
                pub fn existing(&self) -> u32 { 0 }
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.[f] }
                    pub fn set_{f.name}(&mut self, val: f.ty) { self.[f] = val; }
                }
            }
        "#;

        with alloc = alloc {
            let file = guard(lower_file(src, Edition::Edition2024, ext).map_err(|_| "lower comptime file")?, alloc);
            let view = file.view();

            // 1. Concrete `type UserPatch = Partial(User);`
            let alias0 = extract_comptime_type_alias(view, ItemIdx(0)).ok_or("UserPatch alias")?;
            assert_eq!(alias0.alias_name, "UserPatch");
            assert_eq!(alias0.fn_name, "Partial");
            assert_eq!(alias0.arg_text, "User");

            // 2. Blanket trait assoc `type Patch = Partial(T);`
            let patch_idx = (0..view.item_kind.len())
                .find(|&i| view.item_name_text(i) == "Patch")
                .ok_or("Patch assoc type")?;
            let alias1 = extract_comptime_type_alias(view, ItemIdx(u32::try_from(patch_idx).map_err(|_| "Patch index overflow")?))
                .ok_or("blanket Patch alias")?;
            assert_eq!(alias1.fn_name, "Partial");
            assert_eq!(alias1.arg_text, "T");

            // 3. `comptime for f in User::FIELDS { ... }` inside `impl User`
            let impl_idx = (0..view.item_kind.len())
                .rev()
                .find(|&i| view.item_kind[i] == ItemKind::Impl.byte())
                .ok_or("impl User")?;
            let implementation = ItemIdx(u32::try_from(impl_idx).map_err(|_| "impl index overflow")?);
            let blocks = guard(extract_comptime_for_blocks(view, implementation), alloc);
            assert_eq!(blocks.len(), 1);
            assert_eq!(blocks.as_slice()[0].loop_var, "f");
            assert_eq!(blocks.as_slice()[0].iter_target, "User::FIELDS");

            let tmpls = guard(extract_comptime_for_template_items(view, blocks.as_slice()[0]), alloc);
            assert_eq!(tmpls.len(), 2);
            assert_eq!(tmpls.as_slice()[0].name_template, "{f.name}");
            assert_eq!(tmpls.as_slice()[1].name_template, "set_{f.name}");

            let explicit = guard(
                extract_explicit_impl_items(view, implementation, blocks.as_slice()),
                alloc,
            );
            assert_eq!(
                explicit.as_slice(),
                &[ExistingAssocItem { kind: AssocItemKind::Fn, name: "existing" }]
            );
            assert_eq!(extract_impl_receiver_name(view, implementation), Some("User"));

            // 4. Expand directly into a validated ZirSlab!
            let mut arena = guard(ComptimeTypeArena::new(), alloc);
            let u64_ty = arena.prim(PrimType::U64).map_err(|_| "intern primitive")?;
            let user_ty = arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("id", u64_ty)],
                )
                .map_err(|_| "register struct")?;
            let templates = [
                AssocItemTemplate {
                    kind: tmpls.as_slice()[0].kind,
                    vis: tmpls.as_slice()[0].vis,
                    name_template: tmpls.as_slice()[0].name_template,
                    body_snippet: tmpls.as_slice()[0].body_snippet,
                },
                AssocItemTemplate {
                    kind: tmpls.as_slice()[1].kind,
                    vis: tmpls.as_slice()[1].vis,
                    name_template: tmpls.as_slice()[1].name_template,
                    body_snippet: tmpls.as_slice()[1].body_snippet,
                },
            ];
            let expanded = guard(
                expand_impl_for(
                    &arena,
                    user_ty,
                    blocks.as_slice()[0].loop_var,
                    &templates,
                    explicit.as_slice(),
                )
                .map_err(|_| "expand impl for")?,
                alloc,
            );
            let slab = guard(
                expand_impl_for_to_slab("User", &expanded, Edition::Edition2024, ext)
                    .map_err(|_| "expanded ZirSlab")?,
                alloc,
            );
            slab.view().validate().map_err(|_| "valid expanded impl slab")?;
            assert_eq!(slab.file.item_count(), 3);
            assert_eq!(slab.file.item_name_text(1), "id");
            assert_eq!(slab.file.item_name_text(2), "set_id");

            // Plain Rust `Extensions::NONE` returns `None` for type alias extraction.
            let plain = guard(
                lower_file(b"type Plain = Fn(u32);", Edition::Edition2024, Extensions::NONE)
                    .map_err(|_| "plain Rust alias")?,
                alloc,
            );
            assert!(extract_comptime_type_alias(plain.view(), ItemIdx(0)).is_none());
        }
        Ok(())
    }
}
