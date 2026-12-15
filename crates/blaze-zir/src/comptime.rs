//! Direct ZIR structural registration and extraction for Blaze's 2040 typed comptime
//! metaprogramming (`Type::struct_from` synthesized structs and `comptime for` `impl` blocks).
//!
//! Zero re-lexing, zero token streams, zero string pasting:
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
use blaze_own::{Alloc, DropWith, LinearGuard};
use parser::{Edition, Extensions, SyntaxKind as K};

use crate::{
    BpTreeBuilder, ItemIdx, ItemKind, ItemMetadata, NONE, ParseError, RangeU32, ReprMetadata,
    ZirFile, ZirInst, ZirSlab, ZirTag, ZirView, blaze_flags, inst_flags, repr_flags,
};

const SYNTH_FIELD_HASH_DOMAIN: &str = "blaze.zir.synth_field.v1";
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
    let mut file = LinearGuard::new(
        ZirFile::empty(edition, extensions),
        move |f: ZirFile| f.drop_with(alloc),
    );
    file.line_starts.push(0);

    let fields = arena.synthesized_fields(entry);
    let field_count = u32::try_from(fields.len()).map_err(|_| ParseError::TooLarge)?;
    let total_insts = 1u32.checked_add(field_count).ok_or(ParseError::TooLarge)?;

    let mut topology = BpTreeBuilder::new();
    topology.open().map_err(|_| ParseError::BadExpansion("synthesized struct topology open"))?;

    // Struct item (item 0, instruction 0).
    let struct_name_ptr = push_zir_name_with_detail(&mut file, struct_name, entry.repr.as_str())?;
    let struct_meta = ItemMetadata {
        repr: struct_repr_to_zir_metadata(entry.repr),
        blaze: blaze_flags::REFLECT,
    };
    let struct_data = (K::STRUCT as u64) | ((total_insts as u64) << 32);
    push_synth_inst(&mut file, ZirTag::AdtSig, inst_flags::PUBLIC, struct_data, 0);
    push_synth_item(
        &mut file,
        ItemKind::Struct,
        struct_meta,
        NONE,
        struct_name_ptr,
        RangeU32 { start: 0, end: total_insts },
        entry.key.0,
    );

    // Child fields (items 1..=field_count, instructions 1..=field_count).
    let mut ty_buf = LinearGuard::new(
        CapVec::<u8>::new(),
        move |v: CapVec<u8>| with alloc = alloc { v.free() },
    );
    for (idx, field) in fields.iter().enumerate() {
        let field_item = u32::try_from(idx + 1).map_err(|_| ParseError::TooLarge)?;
        topology.open().map_err(|_| ParseError::BadExpansion("synthesized field topology open"))?;
        topology.close().map_err(|_| ParseError::BadExpansion("synthesized field topology close"))?;

        ty_buf.clear();
        arena
            .format_type_name(field.ty, &mut ty_buf)
            .map_err(|_| ParseError::TooLarge)?;
        let ty_spelling = core::str::from_utf8(ty_buf.as_slice()).unwrap_or("");
        let fname = arena.str_at(field.name);
        let fname_ptr = push_zir_name_with_detail(&mut file, fname, ty_spelling)?;
        let fflags = if field.vis.is_pub() { inst_flags::PUBLIC } else { 0 };
        let fdata = (K::RECORD_FIELD as u64) | (1u64 << 32);
        push_synth_inst(&mut file, ZirTag::Item, fflags, fdata, field_item);

        let fhash = derive_child_hash(
            SYNTH_FIELD_HASH_DOMAIN,
            &entry.key.0,
            field_item,
            fname,
            &field.ty_key.0,
        );
        push_synth_item(
            &mut file,
            ItemKind::Field,
            ItemMetadata::default(),
            0,
            fname_ptr,
            RangeU32 { start: field_item, end: field_item + 1 },
            fhash,
        );
    }

    topology.close().map_err(|_| ParseError::BadExpansion("synthesized struct topology close"))?;
    let tree = topology.finish().map_err(|_| ParseError::BadExpansion("synthesized struct topology finish"))?;
    file.item_bp_bytes.extend_from_slice(tree.as_bytes());

    file.view()
        .validate()
        .map_err(|_| ParseError::BadExpansion("synthesized struct slab failed ZirView::validate"))?;
    let finished = LinearGuard::dismiss(file);
    Ok(ZirSlab { file: finished })
}

/// Lowers an [`ExpandedAssocList`] from `comptime for f in T::FIELDS { ... }` directly into a
/// first-class [`ZirSlab`] containing an `ItemKind::Impl` root and every validated expanded
/// associated item (`ItemKind::Fn`, `ItemKind::Const`, or `ItemKind::Type`).
pub fn expand_impl_for_to_slab(
    impl_target_name: &str,
    expanded: &ExpandedAssocList,
    edition: Edition,
    extensions: Extensions,
) -> Result<ZirSlab, ParseError> using alloc: Alloc<'_> {
    let mut file = LinearGuard::new(
        ZirFile::empty(edition, extensions),
        move |f: ZirFile| f.drop_with(alloc),
    );
    file.line_starts.push(0);

    let items = expanded.items();
    let count = u32::try_from(items.len()).map_err(|_| ParseError::TooLarge)?;
    let total_insts = 1u32.checked_add(count).ok_or(ParseError::TooLarge)?;

    let mut topology = BpTreeBuilder::new();
    topology.open().map_err(|_| ParseError::BadExpansion("expanded impl topology open"))?;

    let impl_name_ptr = push_zir_name_with_detail(&mut file, impl_target_name, "")?;
    let impl_data = (K::IMPL as u64) | ((total_insts as u64) << 32);
    push_synth_inst(&mut file, ZirTag::ImplHead, 0, impl_data, 0);
    let digest = expanded.digest();
    push_synth_item(
        &mut file,
        ItemKind::Impl,
        ItemMetadata::default(),
        NONE,
        impl_name_ptr,
        RangeU32 { start: 0, end: total_insts },
        digest,
    );

    for (idx, item) in items.iter().enumerate() {
        let child_idx = u32::try_from(idx + 1).map_err(|_| ParseError::TooLarge)?;
        topology.open().map_err(|_| ParseError::BadExpansion("expanded assoc topology open"))?;
        topology.close().map_err(|_| ParseError::BadExpansion("expanded assoc topology close"))?;

        let name = expanded.item_name(item);
        let body_snippet = expanded.str_at(item.body_snippet);
        let name_ptr = push_zir_name_with_detail(&mut file, name, body_snippet)?;
        let (kind, syntax, tag) = match item.kind {
            AssocItemKind::Fn => (ItemKind::Fn, K::FN, ZirTag::FnSig),
            AssocItemKind::Const => (ItemKind::Const, K::CONST, ZirTag::Item),
            AssocItemKind::Type => (ItemKind::Type, K::TYPE_ALIAS, ZirTag::Item),
        };
        let flags = if item.vis.is_pub() { inst_flags::PUBLIC } else { 0 };
        let data = (syntax as u64) | (1u64 << 32);
        push_synth_inst(&mut file, tag, flags, data, child_idx);

        let hash = derive_child_hash(
            SYNTH_ASSOC_HASH_DOMAIN,
            &digest,
            child_idx,
            name,
            &item.source_field_ty_key.0,
        );
        push_synth_item(
            &mut file,
            kind,
            ItemMetadata::default(),
            0,
            name_ptr,
            RangeU32 { start: child_idx, end: child_idx + 1 },
            hash,
        );
    }

    topology.close().map_err(|_| ParseError::BadExpansion("expanded impl topology close"))?;
    let tree = topology.finish().map_err(|_| ParseError::BadExpansion("expanded impl topology finish"))?;
    file.item_bp_bytes.extend_from_slice(tree.as_bytes());

    file.view()
        .validate()
        .map_err(|_| ParseError::BadExpansion("expanded impl slab failed ZirView::validate"))?;
    let finished = LinearGuard::dismiss(file);
    Ok(ZirSlab { file: finished })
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
    let idx = item.0 as usize;
    if *view.item_kind.get(idx)? != ItemKind::Type as u8 {
        return None;
    }
    let toks = *view.item_tokens.get(idx)?;
    let start = toks.start as usize;
    let end = toks.end as usize;
    if end <= start || end > view.raw_tokens.len() {
        return None;
    }

    // Locate top-level `type` keyword first (skipping leading outer attributes like `#[doc = "..."]`),
    // then find the top-level `=` outside `<...>`, `(...)`, `[...]`, `{...}` (never matching a
    // generic parameter default like `type Patch<T = u8> = Partial(T);`).
    let mut type_kw = None;
    let mut attr_depth = 0u32;
    for t in start..end {
        match parser::word_kind(view.raw_tokens[t]) {
            K::L_BRACK | K::L_PAREN | K::L_CURLY => attr_depth += 1,
            K::R_BRACK | K::R_PAREN | K::R_CURLY => attr_depth = attr_depth.saturating_sub(1),
            K::TYPE_KW if attr_depth == 0 => {
                type_kw = Some(t);
                break;
            }
            _ => {}
        }
    }
    let after_type = type_kw? + 1;
    let mut eq_at = None;
    let mut delim_depth = 0u32;
    let mut angle_depth = 0u32;
    for t in after_type..end {
        match parser::word_kind(view.raw_tokens[t]) {
            K::L_BRACK | K::L_PAREN | K::L_CURLY => delim_depth += 1,
            K::R_BRACK | K::R_PAREN | K::R_CURLY => delim_depth = delim_depth.saturating_sub(1),
            K::L_ANGLE if delim_depth == 0 => angle_depth += 1,
            K::R_ANGLE if delim_depth == 0 => angle_depth = angle_depth.saturating_sub(1),
            K::EQ if delim_depth == 0 && angle_depth == 0 => {
                eq_at = Some(t);
                break;
            }
            _ => {}
        }
    }
    let rhs = eq_at? + 1;
    if rhs + 3 >= end {
        return None;
    }
    // Collect path prefix up to `(` (supports `Partial(User)` and `meta::Partial(User)`).
    let mut lparen = None;
    let mut scan = rhs;
    while scan < end {
        let kind = parser::word_kind(view.raw_tokens[scan]);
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
    let mut depth = 1u32;
    let mut rparen = None;
    for t in (lp + 1)..end {
        match parser::word_kind(view.raw_tokens[t]) {
            K::L_PAREN => depth += 1,
            K::R_PAREN => {
                depth -= 1;
                if depth == 0 {
                    rparen = Some(t);
                    break;
                }
            }
            _ => {}
        }
    }
    let rp = rparen?;
    // Ensure nothing follows `)` except `;` (or `where` clause).
    if rp + 1 < end {
        let after = parser::word_kind(view.raw_tokens[rp + 1]);
        if !matches!(after, K::SEMICOLON | K::WHERE_KW) {
            return None;
        }
    }

    let fn_lo = view.token_ranges[rhs].start as usize;
    let fn_hi = view.token_ranges[lp - 1].end as usize;
    let fn_name = core::str::from_utf8(view.strings.get(fn_lo..fn_hi)?).ok()?.trim();

    let arg_text = if lp + 1 < rp {
        let arg_lo = view.token_ranges[lp + 1].start as usize;
        let arg_hi = view.token_ranges[rp - 1].end as usize;
        core::str::from_utf8(view.strings.get(arg_lo..arg_hi)?).ok()?.trim()
    } else {
        ""
    };

    Some(ComptimeTypeCall {
        alias_item: item,
        alias_name: view.item_name_text(idx),
        fn_name,
        arg_text,
        parent_item: view.item_parent[idx],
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
    let mut out = LinearGuard::new(
        CapVec::<ZirComptimeForBlock<'a>>::new(),
        move |v: CapVec<ZirComptimeForBlock<'a>>| v.drop_with(alloc),
    );
    if view.extensions.is_none() {
        return LinearGuard::dismiss(out);
    }
    let idx = impl_item.0 as usize;
    if view.item_kind.get(idx).copied() != Some(ItemKind::Impl as u8) {
        return LinearGuard::dismiss(out);
    }
    let body = view.item_body_range[idx];
    for inst in body.start..body.end {
        let i = inst as usize;
        if view.tags[i] != ZirTag::Loop as u8 {
            continue;
        }
        let syntax = view.data[i] as u16;
        if syntax != K::FOR_EXPR as u16 {
            continue;
        }
        let toks = view.inst_tokens[i];
        let start = toks.start as usize;
        let end = toks.end as usize;
        if start + 4 >= end || end > view.raw_tokens.len() {
            continue;
        }
        // Must start with `comptime` + `for` + `<var>` + `in`.
        let t0 = view.raw_token_text(start);
        let k1 = parser::word_kind(view.raw_tokens[start + 1]);
        if t0 != "comptime" || k1 != K::FOR_KW {
            continue;
        }
        let loop_var = view.raw_token_text(start + 2);
        if parser::word_kind(view.raw_tokens[start + 3]) != K::IN_KW {
            continue;
        }
        let mut lcurly = None;
        for t in (start + 4)..end {
            if parser::word_kind(view.raw_tokens[t]) == K::L_CURLY {
                lcurly = Some(t);
                break;
            }
        }
        let Some(lc) = lcurly else { continue };
        if lc <= start + 4 {
            continue;
        }
        let iter_lo = view.token_ranges[start + 4].start as usize;
        let iter_hi = view.token_ranges[lc - 1].end as usize;
        let Some(iter_target) =
            view.strings.get(iter_lo..iter_hi).and_then(|b| core::str::from_utf8(b).ok())
        else {
            continue;
        };
        out.push(ZirComptimeForBlock {
            impl_item,
            for_inst: ZirInst(inst),
            loop_var,
            iter_target: iter_target.trim(),
            token_range: toks,
        });
    }
    LinearGuard::dismiss(out)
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
    let mut out = LinearGuard::new(
        CapVec::<ZirComptimeForTemplateItem<'a>>::new(),
        move |v: CapVec<ZirComptimeForTemplateItem<'a>>| v.drop_with(alloc),
    );
    for i in 0..view.item_kind.len() {
        if view.item_parent[i] != block.impl_item.0 {
            continue;
        }
        let toks = view.item_tokens[i];
        if toks.start < block.token_range.start || toks.end > block.token_range.end {
            continue;
        }
        let Some(kind) = assoc_kind(view.item_kind[i]) else { continue };
        let root = view.item_sig_range[i].start as usize;
        let vis = if view.flags[root] & inst_flags::PUBLIC != 0 {
            FieldVis::Pub
        } else {
            FieldVis::Private
        };
        let name_template = view.item_name_text(i);
        let body_snippet = view.item_source_text(i).unwrap_or("");
        out.push(ZirComptimeForTemplateItem {
            item: ItemIdx(i as u32),
            kind,
            vis,
            name_template,
            body_snippet,
        });
    }
    LinearGuard::dismiss(out)
}

/// Reads the auxiliary detail string recorded by [`synthesize_struct_slab`] (field type spelling
/// or struct repr) or [`expand_impl_for_to_slab`] (associated item signature/body snippet).
pub fn synthesized_item_detail_text<'a>(view: ZirView<'a>, index: usize) -> Option<&'a str> {
    let p = *view.item_name.get(index)? as usize;
    let pair = view.extra.get(p + 2..p + 4)?;
    let start = pair[0] as usize;
    let end = start.checked_add(pair[1] as usize)?;
    core::str::from_utf8(view.strings.get(start..end)?).ok()
}

/// Extracts the receiver type text of an `ItemKind::Impl` header (`impl Receiver { ... }` or
/// `impl Trait for Receiver { ... }`) directly from `view`'s signature tokens.
pub fn extract_impl_receiver_name<'a>(view: ZirView<'a>, impl_item: ItemIdx) -> Option<&'a str> {
    let idx = impl_item.0 as usize;
    if *view.item_kind.get(idx)? != ItemKind::Impl as u8 {
        return None;
    }
    let sig = *view.item_sig_tokens.get(idx)?;
    let start = sig.start as usize;
    let end = sig.end as usize;
    if end <= start || end > view.raw_tokens.len() {
        return None;
    }

    // Locate top-level `impl` keyword (skipping attributes).
    let mut impl_kw = None;
    let mut depth = 0u32;
    for t in start..end {
        match parser::word_kind(view.raw_tokens[t]) {
            K::L_BRACK | K::L_PAREN | K::L_CURLY => depth += 1,
            K::R_BRACK | K::R_PAREN | K::R_CURLY => depth = depth.saturating_sub(1),
            K::IMPL_KW if depth == 0 => {
                impl_kw = Some(t);
                break;
            }
            _ => {}
        }
    }
    let mut scan = impl_kw? + 1;
    // Skip optional impl generic parameter list `<...>`.
    if scan < end && parser::word_kind(view.raw_tokens[scan]) == K::L_ANGLE {
        let mut angles = 1u32;
        scan += 1;
        while scan < end && angles > 0 {
            match parser::word_kind(view.raw_tokens[scan]) {
                K::L_ANGLE => angles += 1,
                K::R_ANGLE => angles -= 1,
                _ => {}
            }
            scan += 1;
        }
    }
    // Skip optional `const` / `!` qualifiers.
    while scan < end
        && matches!(parser::word_kind(view.raw_tokens[scan]), K::CONST_KW | K::BANG)
    {
        scan += 1;
    }
    // Find top-level `for` (trait impl) and `where` / `{` end boundary.
    let mut for_kw = None;
    let mut header_end = end;
    let mut paren_depth = 0u32;
    let mut angle_depth = 0u32;
    for t in scan..end {
        match parser::word_kind(view.raw_tokens[t]) {
            K::L_BRACK | K::L_PAREN | K::L_CURLY => paren_depth += 1,
            K::R_BRACK | K::R_PAREN | K::R_CURLY => paren_depth = paren_depth.saturating_sub(1),
            K::L_ANGLE if paren_depth == 0 => angle_depth += 1,
            K::R_ANGLE if paren_depth == 0 => angle_depth = angle_depth.saturating_sub(1),
            K::FOR_KW if paren_depth == 0 && angle_depth == 0 => {
                for_kw = Some(t);
            }
            K::WHERE_KW if paren_depth == 0 && angle_depth == 0 => {
                header_end = t;
                break;
            }
            _ => {}
        }
    }
    let ty_start = match for_kw {
        Some(f) => f + 1,
        None => scan,
    };
    if ty_start >= header_end {
        return None;
    }
    let lo = view.token_ranges[ty_start].start as usize;
    let hi = view.token_ranges[header_end - 1].end as usize;
    core::str::from_utf8(view.strings.get(lo..hi)?).ok().map(str::trim)
}

/// Collects explicit (non-`comptime for`) associated items already declared on `impl_item`
/// along with their [`AssocItemKind`] for namespace-aware collision checking.
pub fn extract_explicit_impl_items<'a>(
    view: ZirView<'a>,
    impl_item: ItemIdx,
    for_blocks: &[ZirComptimeForBlock<'_>],
) -> CapVec<ExistingAssocItem<'a>> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(
        CapVec::<ExistingAssocItem<'a>>::new(),
        move |v: CapVec<ExistingAssocItem<'a>>| v.drop_with(alloc),
    );
    // An item belongs to a loop iff a loop starting no later than the item
    // reaches its end. Prefix maxima cover nested and unordered loop ranges.
    let mut ranges = crate::scratch::guard(CapVec::<RangeU32>::with_capacity(for_blocks.len()), alloc);
    for block in for_blocks {
        ranges.push(block.token_range);
    }
    ranges.sort_unstable_by_key(|range| range.start);
    let mut furthest = 0;
    for range in ranges.as_mut_slice() {
        furthest = furthest.max(range.end);
        range.end = furthest;
    }
    for i in 0..view.item_kind.len() {
        if view.item_parent[i] != impl_item.0 {
            continue;
        }
        let toks = view.item_tokens[i];
        let past = ranges.partition_point(|range| range.start <= toks.start);
        if past != 0 && toks.end <= ranges[past - 1].end {
            continue;
        }
        let Some(kind) = assoc_kind(view.item_kind[i]) else { continue };
        let name = view.item_name_text(i);
        if !name.is_empty() {
            out.push(ExistingAssocItem { kind, name });
        }
    }
    LinearGuard::dismiss(out)
}

fn push_zir_name_with_detail(
    file: &mut ZirFile,
    name: &str,
    detail: &str,
) -> Result<u32, ParseError> using alloc: Alloc<'_> {
    let name_start = u32::try_from(file.strings.len()).map_err(|_| ParseError::TooLarge)?;
    let name_len = u32::try_from(name.len()).map_err(|_| ParseError::TooLarge)?;
    file.strings.extend_from_slice(name.as_bytes());

    let detail_start = u32::try_from(file.strings.len()).map_err(|_| ParseError::TooLarge)?;
    let detail_len = u32::try_from(detail.len()).map_err(|_| ParseError::TooLarge)?;
    file.strings.extend_from_slice(detail.as_bytes());

    let ptr = u32::try_from(file.extra.len()).map_err(|_| ParseError::TooLarge)?;
    file.extra.push(name_start);
    file.extra.push(name_len);
    file.extra.push(detail_start);
    file.extra.push(detail_len);
    Ok(ptr)
}

fn push_synth_inst(file: &mut ZirFile, tag: ZirTag, flag: u8, data: u64, item: u32)
using alloc: Alloc<'_>
{
    file.tags.push(tag as u8);
    file.flags.push(flag);
    file.data.push(data);
    file.inst_tokens.push(RangeU32 { start: 0, end: 0 });
    file.inst_item.push(item);
    file.inst_span_delta.push(0);
    file.inst_span_delta.push(0);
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
) using alloc: Alloc<'_> {
    file.item_kind.push(kind as u8);
    file.item_flags.push(0);
    file.item_metadata.push(metadata);
    file.item_parent.push(parent);
    file.item_name.push(name_ptr);
    file.item_disambig.push(0);
    let body = insts.start + 1;
    file.item_sig_range.push(RangeU32 { start: insts.start, end: body });
    file.item_body_range.push(RangeU32 { start: body, end: insts.end });
    file.item_sig_hash.push(hash);
    file.item_body_hash.push(hash);
    file.item_file_starts.push(file.source_len);
    file.item_tokens.push(RangeU32 { start: 0, end: 0 });
    file.item_sig_tokens.push(RangeU32 { start: 0, end: 0 });
}

fn derive_child_hash(
    domain: &str,
    parent_key: &[u8; 32],
    index: u32,
    name: &str,
    ty_key: &[u8; 32],
) -> [u8; 32] {
    let mut h = Hasher::new_derive_key(domain);
    h.update(parent_key);
    h.update(&index.to_le_bytes());
    h.update(&(name.len() as u64).to_le_bytes());
    h.update(name.as_bytes());
    h.update(ty_key);
    h.finalize()
}

#[cfg(test)]
mod tests {
    use blaze_comptime::{
        AssocItemTemplate, ComptimeTypeArena, FieldDesc, PrimType, StructRepr, TypeKey,
        expand_impl_for, synthesize_partial, synthesize_soa_columns,
    };

    use super::*;
    use crate::lower_file;
    use crate::scratch::guard;

    #[test]
    fn synthesized_struct_slab_passes_validate_with_zero_tokens() {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
        with alloc = alloc {
            let mut arena = guard(ComptimeTypeArena::new(), alloc);
            let u64_ty = arena.prim(PrimType::U64).unwrap();
            let f32_ty = arena.prim(PrimType::F32).unwrap();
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
                .unwrap();

            let patch_ty = synthesize_partial(&mut arena, user_ty).unwrap();
            let entry = arena.get_synthesized_by_ty(patch_ty).unwrap();
            let slab = guard(
                synthesize_struct_slab("UserPatch", entry, &arena, Edition::Edition2024, ext)
                    .expect("synthesized struct slab"),
                alloc,
            );

            // Zero re-lexing / zero token streams, yet valid first-class ZIR!
            assert!(slab.file.raw_tokens.is_empty());
            slab.view().validate().expect("valid ZirView");
            assert_eq!(slab.file.item_count(), 3);
            assert_eq!(slab.file.item_kind[0], ItemKind::Struct as u8);
            assert_eq!(slab.file.item_name_text(0), "UserPatch");
            assert_eq!(slab.file.item_sig_hash[0], entry.key.0);
            assert_eq!(slab.file.item_metadata(0).blaze & blaze_flags::REFLECT, blaze_flags::REFLECT);
            assert_eq!(slab.file.item_kind[1], ItemKind::Field as u8);
            assert_eq!(slab.file.item_name_text(1), "id");
            assert_eq!(synthesized_item_detail_text(slab.view(), 1), Some("Option<u64>"));
            assert_eq!(slab.file.item_parent[1], 0);
            assert_eq!(slab.file.item_name_text(2), "score");
            assert_eq!(synthesized_item_detail_text(slab.view(), 2), Some("Option<f32>"));
            assert_eq!(slab.file.item_parent[2], 0);

            // SoaColumns(Particle) slab validates identically.
            let soa_ty = synthesize_soa_columns(&mut arena, user_ty).unwrap();
            let soa_entry = arena.get_synthesized_by_ty(soa_ty).unwrap();
            let soa_slab = guard(
                synthesize_struct_slab("UserSoa", soa_entry, &arena, Edition::Edition2024, ext)
                    .expect("soa slab"),
                alloc,
            );
            soa_slab.view().validate().expect("valid SoA ZirView");
            assert_eq!(soa_slab.file.item_name_text(0), "UserSoa");
        }
    }

    #[test]
    fn extracts_comptime_type_aliases_and_impl_for_blocks_from_lowered_zir() {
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
            let file = guard(lower_file(src, Edition::Edition2024, ext).expect("lower comptime file"), alloc);
            let view = file.view();

            // 1. Concrete `type UserPatch = Partial(User);`
            let alias0 = extract_comptime_type_alias(view, ItemIdx(0)).expect("UserPatch alias");
            assert_eq!(alias0.alias_name, "UserPatch");
            assert_eq!(alias0.fn_name, "Partial");
            assert_eq!(alias0.arg_text, "User");

            // 2. Blanket trait assoc `type Patch = Partial(T);`
            let patch_idx = (0..view.item_kind.len())
                .find(|&i| view.item_name_text(i) == "Patch")
                .expect("Patch assoc type");
            let alias1 = extract_comptime_type_alias(view, ItemIdx(patch_idx as u32))
                .expect("blanket Patch alias");
            assert_eq!(alias1.fn_name, "Partial");
            assert_eq!(alias1.arg_text, "T");

            // 3. `comptime for f in User::FIELDS { ... }` inside `impl User`
            let impl_idx = (0..view.item_kind.len())
                .rev()
                .find(|&i| view.item_kind[i] == ItemKind::Impl as u8)
                .expect("impl User");
            let blocks = guard(extract_comptime_for_blocks(view, ItemIdx(impl_idx as u32)), alloc);
            assert_eq!(blocks.len(), 1);
            assert_eq!(blocks.as_slice()[0].loop_var, "f");
            assert_eq!(blocks.as_slice()[0].iter_target, "User::FIELDS");

            let tmpls = guard(extract_comptime_for_template_items(view, blocks.as_slice()[0]), alloc);
            assert_eq!(tmpls.len(), 2);
            assert_eq!(tmpls.as_slice()[0].name_template, "{f.name}");
            assert_eq!(tmpls.as_slice()[1].name_template, "set_{f.name}");

            let explicit = guard(
                extract_explicit_impl_items(view, ItemIdx(impl_idx as u32), blocks.as_slice()),
                alloc,
            );
            assert_eq!(
                explicit.as_slice(),
                &[ExistingAssocItem { kind: AssocItemKind::Fn, name: "existing" }]
            );
            assert_eq!(extract_impl_receiver_name(view, ItemIdx(impl_idx as u32)), Some("User"));

            // 4. Expand directly into a validated ZirSlab!
            let mut arena = guard(ComptimeTypeArena::new(), alloc);
            let u64_ty = arena.prim(PrimType::U64).unwrap();
            let user_ty = arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("id", u64_ty)],
                )
                .unwrap();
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
                .expect("expand impl for"),
                alloc,
            );
            let slab = guard(
                expand_impl_for_to_slab("User", &expanded, Edition::Edition2024, ext)
                    .expect("expanded ZirSlab"),
                alloc,
            );
            slab.view().validate().expect("valid expanded impl slab");
            assert_eq!(slab.file.item_count(), 3);
            assert_eq!(slab.file.item_name_text(1), "id");
            assert_eq!(slab.file.item_name_text(2), "set_id");

            // Plain Rust `Extensions::NONE` returns `None` for type alias extraction.
            let plain = guard(
                lower_file(b"type Plain = Fn(u32);", Edition::Edition2024, Extensions::NONE)
                    .expect("plain Rust alias"),
                alloc,
            );
            assert!(extract_comptime_type_alias(plain.view(), ItemIdx(0)).is_none());
        }
    }
}
