//! Item/module-level `comptime for T in [...] { <items>* }` extraction and deterministic ZIR
//! expansion (single canonical home shared across `blaze-zir` and `blaze-ladder/front2`; Rule 30).
//!
//! Reuses the exact same `FOR_EXPR` syntax node as `impl`-level `comptime for` (Track U14) and
//! canonical primitive type lists from [`blaze_comptime::prim_lists`] (`UINT_TYPES`, `SINT_TYPES`,
//! `INT_TYPES`, `FLOAT_TYPES`, `NUMERIC_TYPES`, `PRIM_TYPES`).
//!
//! Every expansion:
//! - Is strictly gated on `!extensions.is_none()` (plain Rust editions `2015`..`2024` are 100%
//!   unaffected).
//! - Refuses empty type lists, unknown type-list constants, non-type elements, tuple arity
//!   mismatches, syntax errors in expanded output, and runaway nesting/cardinalities loudly with
//!   typed diagnostics (Rule 3, Rule 18).
//! - Substitutes loop type bindings using parser scopes and exact token spans (never clobbering
//!   substrings like `ToOwned`, field names like `self.T` / `S { T: 1 }`, path continuations like
//!   `foo::T`, item/local binding names, comments, string literals, or shadowed inner bindings),
//!   automatically wrapping compound types before `::` (e.g. `T::default()` -> `<()>::default()`).
//! - Lowers into a first-class validated [`ZirSlab`] with deterministic item-relative BLAKE3 keys
//!   (Rule 21: zero file offsets or machine state).

#![blaze::sans_io]

use core::fmt;

use blaze_blake3::Hasher;
use blaze_comptime::prim_lists::PrimListKind;
use blaze_comptime::{strip_raw_ident, validate_ident};
use blaze_own::cap::{Box as CapBox, BrandedVec, String as CapString, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, LinearGuard, TextHead};
use parser::{
    Edition, Extensions, LexedStr, OutlineStep, Step, SyntaxKind as K, Tokens, TopEntryPoint,
    word_kind,
};

use crate::scratch;
use crate::{
    ItemKind, NONE, ParseError, RangeU32, ZirInst, ZirSlab, ZirTag, ZirView, lower_file,
};

/// Domain separator for deterministic item-level `comptime for` expansion digests (Rule 21).
pub const ITEM_COMPTIME_FOR_DOMAIN: &str = "blaze.zir.item_comptime_for.v1";

/// Maximum nesting depth for nested item-level `comptime for` blocks (Rule 18).
pub const MAX_ITEM_FOR_NESTING: usize = 8;

/// Maximum total expanded iterations/items permitted from one `comptime for` expansion (Rule 18).
pub const MAX_ITEM_FOR_EXPANDED: usize = 4096;

// The row count alone cannot bound repeated copies of a type or outer attribute.
const MAX_ITEM_FOR_BYTES: usize = 64 << 20;

/// Maximum tuple binding arity supported in `comptime for (A, B, ...) in [...]` (Rule 18).
pub const MAX_ITEM_FOR_TUPLE_ARITY: usize = 8;

/// Parsed binding pattern of an item-level `comptime for <binding> in <iterable> { ... }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemForBinding<'a> {
    /// Single type identifier binding (`comptime for T in ...`).
    Single(&'a str),
    /// Wildcard binding (`comptime for _ in ...`).
    Wildcard,
    /// Tuple of type identifier/wildcard bindings (`comptime for (U, S) in [(u8, i8), ...]`).
    Tuple {
        names: [&'a str; MAX_ITEM_FOR_TUPLE_ARITY],
        len: usize,
    },
}

impl<'a> ItemForBinding<'a> {
    /// Expected number of type slots per element in the iterable list.
    #[inline]
    pub const fn arity(&self) -> usize {
        match *self {
            Self::Single(_) | Self::Wildcard => 1,
            Self::Tuple { len, .. } => len,
        }
    }
}

/// Extracted item/module-level `comptime for <binding> in <iter_target> { <body_text> }` block
/// from a lowered [`ZirView`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZirItemComptimeForBlock<'a> {
    /// The generated fragment has no enclosing file attributes.
    pub verification: parser::VerificationEnabled,
    /// Enclosing `ItemKind::Mod` / `ItemKind::ExternBlock` item index, or [`NONE`] at file root.
    pub parent_item: u32,
    /// `ZirTag::Loop` (`FOR_EXPR`) instruction index in the source [`ZirView`].
    pub for_inst: ZirInst,
    /// Raw binding text (e.g. `"T"`, `"_"`, `"(U, S)"`).
    pub binding_text: &'a str,
    /// Raw iterable text (e.g. `"[u8, u16, bool]"`, `"PRIM_TYPES"`, `"[(u8, i8), (u16, i16)]"`).
    pub iter_target: &'a str,
    /// Exact source text strictly inside `{` and `}` of the loop body.
    pub body_text: &'a str,
    /// Optional leading outer attributes (e.g. `#[cfg(test)]`) preceding `comptime for`.
    pub outer_attrs: &'a str,
    /// Byte range covering the full `comptime for` item (including outer attributes and closing `}`).
    pub full_byte_range: RangeU32,
    /// Raw token range of the `FOR_EXPR` node in the source [`ZirView`].
    pub token_range: RangeU32,
}

/// Typed compile-time diagnostic emitted when an item-level `comptime for` block fails validation
/// or deterministic expansion (zero silent drops, zero lossy errors).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ItemComptimeForError {
    /// `comptime for` requires a Blaze edition or `blaze_comptime` syntax extension.
    ExtensionsDisabled,
    /// Malformed loop binding pattern.
    InvalidBinding { binding: TextHead<64> },
    /// Duplicate identifier inside a tuple binding like `(T, T)`.
    DuplicateBinding { name: TextHead<64> },
    /// Iterable type list was empty (`[]`).
    EmptyTypeList,
    /// Named type-list constant was not recognized (e.g. `UNKNOWN_TYPES`).
    UnknownTypeList { name: TextHead<64> },
    /// Iterable expression was neither a bracketed type list `[...]` nor a known type-list constant.
    NotATypeList { expr: TextHead<64> },
    /// An element inside `[...]` was not a valid concrete Rust/Blaze type.
    NonTypeElement { element: TextHead<64> },
    /// Tuple binding arity did not match an element in the type list.
    TupleArityMismatch {
        expected: usize,
        found: usize,
        element: TextHead<64>,
    },
    /// Nested `comptime for` exceeded [`MAX_ITEM_FOR_NESTING`].
    NestingLimitExceeded { max: usize },
    /// Expansion exceeded [`MAX_ITEM_FOR_EXPANDED`] iterations/items.
    TooManyExpandedItems { count: usize, max: usize },
    /// Lowering or validating the expanded source failed.
    ExpandedLoweringFailed { detail: TextHead<96> },
    /// Explicit allocator refused growth.
    AllocFailed,
}

impl From<AllocFailure> for ItemComptimeForError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

impl fmt::Display for ItemComptimeForError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ExtensionsDisabled => f.write_str(
                "item-level `comptime for` requires a Blaze edition or `#![feature(blaze_comptime)]`",
            ),
            Self::InvalidBinding { binding } => {
                write!(f, "invalid item-level `comptime for` binding `{}`", binding.kept())
            }
            Self::DuplicateBinding { name } => write!(
                f,
                "duplicate type binding `{}` in `comptime for` tuple pattern",
                name.kept()
            ),
            Self::EmptyTypeList => {
                f.write_str("item-level `comptime for` type list cannot be empty (`[]`)")
            }
            Self::UnknownTypeList { name } => write!(
                f,
                "unknown compile-time type list `{}` (expected an inline `[Ty1, Ty2, ...]` list or one of `UINT_TYPES`, `SINT_TYPES`, `INT_TYPES`, `FLOAT_TYPES`, `NUMERIC_TYPES`, `PRIM_TYPES`)",
                name.kept()
            ),
            Self::NotATypeList { expr } => write!(
                f,
                "expected a compile-time type list `[Ty1, Ty2, ...]` or standard type-list constant in `comptime for`, found `{}`",
                expr.kept()
            ),
            Self::NonTypeElement { element } => write!(
                f,
                "invalid non-type element `{}` in `comptime for` type list",
                element.kept()
            ),
            Self::TupleArityMismatch { expected, found, element } => write!(
                f,
                "`comptime for` tuple binding expects {expected} type(s), but element `{}` has {found}",
                element.kept()
            ),
            Self::NestingLimitExceeded { max } => write!(
                f,
                "nested item-level `comptime for` exceeded maximum depth of {max}"
            ),
            Self::TooManyExpandedItems { count, max } => write!(
                f,
                "item-level `comptime for` expansion produced {count} items (limit is {max})"
            ),
            Self::ExpandedLoweringFailed { detail } => write!(
                f,
                "expanded item-level `comptime for` items failed ZIR lowering: {}",
                detail.kept()
            ),
            Self::AllocFailed => {
                f.write_str("allocator refused growth during item-level `comptime for` expansion")
            }
        }
    }
}

/// Deterministic ZIR expansion output of one item-level `comptime for` block or a whole file.
///
/// Keep the originating allocator live and use it for both fields through teardown.
#[blaze::linear]
pub struct ExpandedItemForSlab {
    /// Rendered deterministic Rust/Blaze item source for the expanded items.
    pub source: CapString,
    /// Validated first-class [`ZirSlab`] holding every expanded item with item-relative keys.
    pub slab: ZirSlab,
    /// Number of item-level `comptime for` blocks expanded.
    pub expanded_block_count: usize,
    /// Number of top-level items emitted by the expanded `comptime for` block(s).
    pub expanded_item_count: usize,
    /// Deterministic 32-byte BLAKE3 digest over the expanded items' canonical hashes (Rule 21).
    pub digest: [u8; 32],
}

impl DropWith<Alloc<'_>> for ExpandedItemForSlab {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { source, slab, .. } = self;
        // Keep the slab guarded if releasing the source unwinds.
        let _slab = scratch::guard(slab, alloc);
        let _source = scratch::guard(source, alloc);
    }
}

/// Deterministic expansion outcome for a whole source file (compact 1-word enum via `CapBox`).
///
/// The box and its contents must share the allocator passed to `drop_with`.
/// Retain that allocator alongside the result until teardown completes.
#[blaze::linear]
pub enum ExpandedFileItemFors {
    /// File contained zero item-level `comptime for` blocks (fast path: zero copy, zero re-lowering).
    Unchanged,
    /// One or more item-level `comptime for` blocks were expanded into first-class validated ZIR.
    Expanded(CapBox<ExpandedItemForSlab>),
}

impl DropWith<Alloc<'_>> for ExpandedFileItemFors {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::Unchanged => {}
            Self::Expanded(boxed) => {
                // The public box leaves the expansion scope. Its caller must retain
                // the original grant for both the box and the returned slab.
                let payload = with alloc = alloc { boxed.into_inner() };
                let _payload = scratch::guard(payload, alloc);
            }
        }
    }
}

/// Extracts all outermost item/module-level `comptime for <binding> in <iterable> { ... }` blocks
/// from `view` (at file root, inside inline `mod`, and inside `extern` blocks; never inside `impl`
/// or `fn` bodies). Strictly gated on `!view.extensions.is_none()`.
pub fn extract_item_comptime_for_blocks<'a>(
    view: ZirView<'a>,
) -> CapVec<ZirItemComptimeForBlock<'a>> using alloc: Alloc<'_> {
    // The public collector cannot return an error. Never return a partial list.
    try_extract_item_for_blocks(view).unwrap_or_else(|_| CapVec::new())
}

fn try_extract_item_for_blocks<'a>(
    view: ZirView<'a>,
) -> Result<CapVec<ZirItemComptimeForBlock<'a>>, ItemComptimeForError> using alloc: Alloc<'_> {
    if view.extensions.is_none() {
        return Ok(CapVec::new());
    }
    let mut out = LinearGuard::new(
        CapVec::<ZirItemComptimeForBlock<'a>>::new(),
        move |v: CapVec<ZirItemComptimeForBlock<'a>>| v.drop_with(alloc),
    );

    let invalid = ItemComptimeForError::ExpandedLoweringFailed {
        detail: TextHead::of("invalid instruction or token columns in comptime for"),
    };
    for (inst_idx, &tag) in view.tags.iter().enumerate() {
        if ZirTag::from_byte(tag) != Some(ZirTag::Loop) {
            continue;
        }
        let data = *view.data.get(inst_idx).ok_or(invalid)?;
        if data & 0xffff != u64::from(u16::from(K::FOR_EXPR)) {
            continue;
        }
        let parent_item = *view.inst_item.get(inst_idx).ok_or(invalid)?;
        let valid_parent = if parent_item == NONE {
            true
        } else {
            matches!(
                usize::try_from(parent_item)
                    .ok()
                    .and_then(|p| view.item_kind.get(p).copied())
                    .and_then(ItemKind::from_byte),
                Some(ItemKind::Mod | ItemKind::ExternBlock)
            )
        };
        if !valid_parent {
            continue;
        }

        let toks = *view.inst_tokens.get(inst_idx).ok_or(invalid)?;
        // Lowering emits parents before children in source order. Only the last
        // outer block can still contain this instruction.
        if out.last().is_some_and(|b| {
            toks.start >= b.token_range.start && toks.end <= b.token_range.end
        }) {
            continue;
        }

        let (Ok(start), Ok(end)) = (usize::try_from(toks.start), usize::try_from(toks.end)) else {
            continue;
        };
        let words = view.raw_tokens.get(start..end).ok_or(invalid)?;
        let Some(last) = end.checked_sub(1).filter(|&i| i >= start) else { continue };
        let first_range = view.token_ranges.get(start).ok_or(invalid)?;
        let last_range = view.token_ranges.get(last).ok_or(invalid)?;

        // Skip any leading outer attributes (`#[...]`) or outer/inner doc comments attached to `FOR_EXPR`.
        let mut scan = start;
        let raw_kind = |i: usize| {
            view.raw_tokens.get(i).and_then(|&word| parser::token_word(word).ok())
                .map_or(K::EOF, word_kind)
        };
        while scan < end {
            let k = raw_kind(scan);
            if k == K::POUND {
                scan += 1;
                if scan >= end || raw_kind(scan) != K::L_BRACK {
                    break;
                }
                scan = crate::comptime::group_close(scan + 1..end, K::L_BRACK, K::R_BRACK, raw_kind)
                    .map_or(end, |close| close + 1);
            } else if matches!(k, K::OUTER_DOC_COMMENT | K::INNER_DOC_COMMENT | K::COMMENT) {
                scan += 1;
            } else {
                break;
            }
        }

        if end.saturating_sub(scan) <= 4 {
            continue;
        }
        if slice_token_span(view, scan, scan) != Some("comptime") || raw_kind(scan + 1) != K::FOR_KW
        {
            continue;
        }

        // Only walk the entire range for an actual item loop.
        if words.iter().any(|&word| parser::token_word(word).is_err()) {
            return Err(invalid);
        }
        let bind_start = scan + 2;
        let after_bind = if raw_kind(bind_start) == K::L_PAREN {
            let Some(close) = crate::comptime::group_close(
                bind_start + 1..end, K::L_PAREN, K::R_PAREN, raw_kind,
            ) else { continue };
            close + 1
        } else {
            bind_start + 1
        };

        if after_bind >= end || raw_kind(after_bind) != K::IN_KW {
            continue;
        }
        let iter_start = after_bind + 1;

        // Locate the loop body's opening `{` at delimiter depth 0 (outside `[...]` / `(...)`).
        let mut lcurly = None;
        let mut paren_depth = 0u32;
        let mut brack_depth = 0u32;
        for t in iter_start..end {
            let k = raw_kind(t);
            if k == K::L_CURLY && paren_depth == 0 && brack_depth == 0 {
                lcurly = Some(t);
                break;
            }
            update_pair(&mut paren_depth, k, K::L_PAREN, K::R_PAREN);
            update_pair(&mut brack_depth, k, K::L_BRACK, K::R_BRACK);
        }
        let Some(lc) = lcurly else { continue };
        if lc <= iter_start || last <= lc || raw_kind(last) != K::R_CURLY {
            continue;
        }

        let Some(binding_text) = slice_token_span(view, bind_start, after_bind - 1) else {
            return Err(invalid);
        };
        let Some(iter_target) = slice_token_span(view, iter_start, lc - 1) else {
            return Err(invalid);
        };
        let text = |range: RangeU32| {
            core::str::from_utf8(view.strings.get(range.as_range()).ok_or(invalid)?)
                .map_err(|error| parse_error_to_item_for_error(ParseError::Utf8(error)))
        };
        let body_text = text(RangeU32 {
            start: view.token_ranges.get(lc).ok_or(invalid)?.end,
            end: last_range.start,
        })?;

        let outer_attrs = if scan > start {
            text(RangeU32 {
                start: first_range.start,
                end: view.token_ranges.get(scan).ok_or(invalid)?.start,
            })?.trim()
        } else {
            ""
        };

        let Ok(for_inst_u32) = u32::try_from(inst_idx) else {
            return Err(invalid);
        };
        let full_byte_range = RangeU32 {
            start: first_range.start,
            end: last_range.end,
        };

        out.try_push(ZirItemComptimeForBlock {
            verification: view.verification,
            parent_item,
            for_inst: ZirInst(for_inst_u32),
            binding_text: binding_text.trim(),
            iter_target: iter_target.trim(),
            body_text,
            outer_attrs,
            full_byte_range,
            token_range: toks,
        }).map_err(|refused| refused.why)?;
    }
    Ok(LinearGuard::dismiss(out))
}

/// Parses and validates an item-level `comptime for` binding (`T`, `_`, or `(U, S)`).
pub fn parse_item_for_binding(binding_text: &str) -> Result<ItemForBinding<'_>, ItemComptimeForError> {
    let invalid = ItemComptimeForError::InvalidBinding { binding: TextHead::of(binding_text) };
    if u32::try_from(binding_text.len()).is_err() {
        return Err(parse_error_to_item_for_error(ParseError::TooLarge));
    }
    let lexed = LexedStr::new(Edition::Edition2024, binding_text);
    if lexed.errors().next().is_some() {
        return Err(invalid);
    }
    let mut tokens = (0..lexed.len()).filter(|&i| !lexed.kind(i).is_trivia());
    let first = tokens.next().ok_or(invalid)?;
    let parenthesized = lexed.kind(first) == K::L_PAREN;
    let mut next = if parenthesized {
        if tokens.next_back().map(|i| lexed.kind(i)) != Some(K::R_PAREN) {
            return Err(invalid);
        }
        tokens.next()
    } else {
        Some(first)
    };

    let mut names = [""; MAX_ITEM_FOR_TUPLE_ARITY];
    let mut len = 0usize;
    let mut saw_comma = false;
    while let Some(i) = next {
        if len == MAX_ITEM_FOR_TUPLE_ARITY || !matches!(lexed.kind(i), K::IDENT | K::UNDERSCORE) {
            return Err(invalid);
        }
        // Borrow from the original input, independent of the temporary lexer.
        let part = binding_text.get(lexed.text_range(i)).ok_or(invalid)?;
        if part != "_" {
            if validate_ident(part).is_err() {
                return Err(ItemComptimeForError::InvalidBinding { binding: TextHead::of(part) });
            }
            let norm = strip_raw_ident(part);
            if names.iter().take(len).any(|&prev| strip_raw_ident(prev) == norm) {
                return Err(ItemComptimeForError::DuplicateBinding { name: TextHead::of(part) });
            }
        }
        *names.get_mut(len).ok_or(invalid)? = part;
        len += 1;
        let Some(separator) = tokens.next() else { break };
        if !parenthesized || lexed.kind(separator) != K::COMMA {
            return Err(invalid);
        }
        saw_comma = true;
        next = tokens.next();
    }
    if len == 0 {
        return Err(invalid);
    }
    let single = *names.first().ok_or(invalid)?;
    // A comma distinguishes a one-tuple from a parenthesized single binding.
    if saw_comma {
        Ok(ItemForBinding::Tuple { names, len })
    } else if single == "_" {
        Ok(ItemForBinding::Wildcard)
    } else {
        Ok(ItemForBinding::Single(single))
    }
}

/// Expands a single extracted item-level [`ZirItemComptimeForBlock`] into a validated first-class
/// [`ZirSlab`] with deterministic item-relative BLAKE3 keys.
pub fn expand_item_comptime_for_to_slab(
    block: ZirItemComptimeForBlock<'_>,
    edition: Edition,
    extensions: Extensions,
) -> Result<ExpandedItemForSlab, ItemComptimeForError> using alloc: Alloc<'_> {
    if extensions.is_none() {
        return Err(ItemComptimeForError::ExtensionsDisabled);
    }
    let mut rendered = LinearGuard::new(
        CapString::new(),
        move |s: CapString| s.drop_with(alloc),
    );
    let mut iter_count = 0usize;
    BrandedAlloc::scope(alloc, |cx| {
        expand_block_into(cx, block, edition, extensions, 0, &mut iter_count, &mut rendered)
    })?;

    let slab = lower_and_validate_expanded_slab(rendered.as_str(), edition, extensions, block.verification)?;
    let slab = LinearGuard::new(slab, move |s: ZirSlab| s.drop_with(alloc));

    let top_level_count = count_top_level_items(slab.view());
    if top_level_count > MAX_ITEM_FOR_EXPANDED {
        return Err(ItemComptimeForError::TooManyExpandedItems {
            count: top_level_count,
            max: MAX_ITEM_FOR_EXPANDED,
        });
    }
    let digest = compute_slab_expansion_digest(slab.view());

    let finished_source = LinearGuard::dismiss(rendered);
    let finished_slab = LinearGuard::dismiss(slab);
    Ok(ExpandedItemForSlab {
        source: finished_source,
        slab: finished_slab,
        expanded_block_count: 1,
        expanded_item_count: top_level_count,
        digest,
    })
}

/// Expands every item/module-level `comptime for` block in `source` (including inside inline
/// `mod` / `extern` blocks and nested `comptime for` blocks), returning
/// [`ExpandedFileItemFors::Unchanged`] with zero allocations when no item-level `comptime for`
/// blocks exist.
pub fn expand_file_item_comptime_fors(
    source: &str,
    edition: Edition,
    extensions: Extensions,
) -> Result<ExpandedFileItemFors, ItemComptimeForError> using alloc: Alloc<'_> {
    if extensions.is_none() || !source.contains("comptime") {
        return Ok(ExpandedFileItemFors::Unchanged);
    }

    if u32::try_from(source.len()).is_err() {
        return Err(parse_error_to_item_for_error(ParseError::TooLarge));
    }
    let initial = scratch::guard(
        lower_file(source.as_bytes(), edition, extensions).map_err(parse_error_to_item_for_error)?,
        alloc,
    );
    let blocks = scratch::guard(try_extract_item_for_blocks(initial.view())?, alloc);
    if blocks.is_empty() {
        return Ok(ExpandedFileItemFors::Unchanged);
    }

    let mut out = LinearGuard::new(
        CapString::try_with_capacity(source.len().min(MAX_ITEM_FOR_BYTES))?,
        move |s: CapString| s.drop_with(alloc),
    );
    let mut cursor = 0usize;
    let expanded_block_count = blocks.len();
    let mut expanded_item_count = 0usize;
    let mut generated_bytes = 0usize;

    for &block in blocks.as_slice() {
        let (before, hi) = before_block(source, cursor, block.full_byte_range)?;
        out.try_push_str(before)?;

        // Expand and validate each block directly through `expand_item_comptime_for_to_slab` so
        // `expanded_item_count` counts strictly the emitted items and respects `MAX_ITEM_FOR_EXPANDED`.
        let block_expanded = scratch::guard(
            expand_item_comptime_for_to_slab(block, edition, extensions)?,
            alloc,
        );
        expanded_item_count = expanded_item_count.saturating_add(block_expanded.expanded_item_count);
        if expanded_item_count > MAX_ITEM_FOR_EXPANDED {
            return Err(ItemComptimeForError::TooManyExpandedItems {
                count: expanded_item_count,
                max: MAX_ITEM_FOR_EXPANDED,
            });
        }
        generated_bytes = expanded_len(generated_bytes, block_expanded.source.len())?;
        out.try_push_str(block_expanded.source.as_str())?;
        cursor = hi;
    }
    out.try_push_str(source.get(cursor..).ok_or_else(invalid_block_range)?)?;

    let slab = lower_and_validate_expanded_slab(out.as_str(), edition, extensions, initial.verification)?;
    let slab = LinearGuard::new(slab, move |s: ZirSlab| s.drop_with(alloc));

    let digest = compute_slab_expansion_digest(slab.view());
    let payload = ExpandedItemForSlab {
        source: LinearGuard::dismiss(out),
        slab: LinearGuard::dismiss(slab),
        expanded_block_count,
        expanded_item_count,
        digest,
    };
    let boxed = match CapBox::try_new(payload) {
        Ok(b) => b,
        Err(refused) => {
            refused.value.drop_with(alloc);
            return Err(ItemComptimeForError::AllocFailed);
        }
    };

    Ok(ExpandedFileItemFors::Expanded(boxed))
}

fn invalid_block_range() -> ItemComptimeForError {
    ItemComptimeForError::ExpandedLoweringFailed {
        detail: TextHead::of("invalid or overlapping comptime for byte range"),
    }
}

fn expanded_len(current: usize, additional: usize) -> Result<usize, ItemComptimeForError> {
    current.checked_add(additional).filter(|&len| len <= MAX_ITEM_FOR_BYTES)
        .ok_or_else(|| ItemComptimeForError::ExpandedLoweringFailed {
            detail: TextHead::of("comptime for generated source exceeds 64 MiB"),
        })
}

fn append_expansion(out: &mut CapString, text: &str) -> Result<(), ItemComptimeForError>
using alloc: Alloc<'_>
{
    expanded_len(out.len(), text.len())?;
    out.try_push_str(text)?;
    Ok(())
}

fn before_block(source: &str, cursor: usize, range: RangeU32)
    -> Result<(&str, usize), ItemComptimeForError>
{
    let bytes = range.as_range();
    source.get(bytes.clone()).ok_or_else(invalid_block_range)?;
    Ok((source.get(cursor..bytes.start).ok_or_else(invalid_block_range)?, bytes.end))
}

/// Lowers `text` to a [`ZirSlab`], runs [`ZirView::validate`], and refuses any lexer/parser
/// syntax error recorded in the surface `FileItems` outline (never silently accepting broken code).
fn lower_and_validate_expanded_slab(
    text: &str,
    edition: Edition,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
) -> Result<ZirSlab, ItemComptimeForError> using alloc: Alloc<'_> {
    let file = crate::lower::parse(text, edition, extensions, verification, true).map_err(parse_error_to_item_for_error)?;
    let slab = LinearGuard::new(ZirSlab { file }, move |s: ZirSlab| s.drop_with(alloc));
    slab.view().validate().map_err(ParseError::record).map_err(parse_error_to_item_for_error)?;
    if let Some(fi) = slab.view().file_items() {
        if let Some(err) = fi.errors().next() {
            return Err(ItemComptimeForError::ExpandedLoweringFailed {
                detail: TextHead::of(fi.message(&err)),
            });
        }
    }
    Ok(LinearGuard::dismiss(slab))
}

/// Recursively expands `block` (and any nested item-level `comptime for` inside its body) into `out`.
fn expand_block_into(
    cx: &BrandedAlloc<'_, Alloc<'_>>,
    block: ZirItemComptimeForBlock<'_>,
    edition: Edition,
    extensions: Extensions,
    depth: usize,
    total_expanded: &mut usize,
    out: &mut CapString,
) -> Result<(), ItemComptimeForError> using alloc: Alloc<'_> {
    if depth >= MAX_ITEM_FOR_NESTING {
        return Err(ItemComptimeForError::NestingLimitExceeded {
            max: MAX_ITEM_FOR_NESTING,
        });
    }

    let binding = parse_item_for_binding(block.binding_text)?;
    let rows = LinearGuard::new(
        resolve_type_rows(cx, block.iter_target, binding, edition, extensions, block.verification)?,
        |v| v.free(cx),
    );

    let next_total = total_expanded.saturating_add(rows.len());
    if next_total > MAX_ITEM_FOR_EXPANDED {
        return Err(ItemComptimeForError::TooManyExpandedItems {
            count: next_total,
            max: MAX_ITEM_FOR_EXPANDED,
        });
    }
    *total_expanded = next_total;

    let mut substituted = scratch::string(alloc);
    let mut bindings_buf = [("", ""); MAX_ITEM_FOR_TUPLE_ARITY];

    // Binding slots are independent of the concrete row. Parse the template once.
    let Some(first) = rows.as_slice().first() else {
        return Err(ItemComptimeForError::EmptyTypeList);
    };
    let bindings = fill_bindings(binding, *first, &mut bindings_buf)?;
    let sites = LinearGuard::new(
        substitution_sites(
            cx, block.body_text, bindings, edition, extensions, block.verification,
            TopEntryPoint::SourceFile,
        )?,
        |v| v.free(cx),
    );
    for row in rows.as_slice() {
        let bindings = fill_bindings(binding, *row, &mut bindings_buf)?;
        substituted.clear();
        render_substitutions(
            block.body_text, bindings, sites.as_slice(), &mut substituted,
        )?;

        // Recursively expand any nested item-level `comptime for` inside the substituted body.
        if substituted.as_str().contains("comptime") {
            let nested_file = scratch::guard(
                crate::lower::parse(substituted.as_str(), edition, extensions, block.verification, true)
                    .map_err(parse_error_to_item_for_error)?,
                alloc,
            );
            let nested_blocks = scratch::guard(try_extract_item_for_blocks(nested_file.view())?, alloc);
            if !nested_blocks.is_empty() {
                let mut nested_out = scratch::guard(
                    CapString::try_with_capacity(substituted.len().min(MAX_ITEM_FOR_BYTES))?,
                    alloc,
                );
                let src = substituted.as_str();
                let mut cursor = 0usize;
                for &inner in nested_blocks.as_slice() {
                    let (before, hi) = before_block(src, cursor, inner.full_byte_range)?;
                    append_expansion(&mut nested_out, before)?;
                    expand_block_into(
                        cx,
                        inner,
                        edition,
                        extensions,
                        depth + 1,
                        total_expanded,
                        &mut nested_out,
                    )?;
                    cursor = hi;
                }
                append_expansion(&mut nested_out, src.get(cursor..).ok_or_else(invalid_block_range)?)?;
                emit_with_outer_attrs(
                    nested_out.as_str(),
                    block.outer_attrs,
                    edition,
                    extensions,
                    block.verification,
                    out,
                )?;
                continue;
            }
        }

        emit_with_outer_attrs(substituted.as_str(), block.outer_attrs, edition, extensions, block.verification, out)?;
    }

    Ok(())
}

/// Emits expanded item text into `out`, attaching `outer_attrs` before each top-level item when
/// `outer_attrs` is non-empty. Terminate every emission so a trailing line comment cannot
/// absorb the next row or the source spliced after a top-level or nested block.
fn emit_with_outer_attrs(
    text: &str,
    outer_attrs: &str,
    edition: Edition,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
    out: &mut CapString,
) -> Result<(), ItemComptimeForError> using alloc: Alloc<'_> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Ok(());
    }
    if outer_attrs.is_empty() {
        append_expansion(out, trimmed)?;
        append_expansion(out, "\n")?;
        return Ok(());
    }
    let lowered = LinearGuard::new(
        crate::lower::parse(trimmed, edition, extensions, verification, true).map_err(parse_error_to_item_for_error)?,
        move |f: crate::ZirFile| f.drop_with(alloc),
    );
    let view = lowered.view();
    let mut emitted = false;
    for (i, &parent) in view.item_parent.iter().enumerate() {
        if parent != NONE {
            continue;
        }
        let item_src = view.item_source_text(i).ok_or_else(invalid_block_range)?;
        append_expansion(out, outer_attrs)?;
        append_expansion(out, "\n")?;
        append_expansion(out, item_src)?;
        append_expansion(out, "\n")?;
        emitted = true;
    }
    if !emitted {
        append_expansion(out, trimmed)?;
        append_expansion(out, "\n")?;
    }
    Ok(())
}

/// A substitution site refers to the same binding slot in every concrete type row.
#[derive(Clone, Copy)]
struct Substitution {
    start: usize,
    end: usize,
    slot: usize,
    qualifier: bool,
}

/// Scope lifetime follows parser nodes. In particular, a semicolon inside an array
/// type cannot close a generic item, and a closure need not have a braced body.
#[derive(Clone, Copy)]
struct ShadowScope {
    kind: K,
    types: u8,
    values: u8,
    pending: u8,
    type_path: bool,
}

fn substitution_sites<'id>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    body: &str,
    bindings: &[(&str, &str)],
    edition: Edition,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
    entry: TopEntryPoint,
) -> Result<BrandedVec<'id, Substitution>, ItemComptimeForError> using alloc: Alloc<'_> {
    if bindings.is_empty() {
        return Ok(BrandedVec::new());
    }
    if u32::try_from(body.len()).is_err() {
        return Err(parse_error_to_item_for_error(ParseError::TooLarge));
    }
    let lexed = LexedStr::new(edition, body);
    // The public helper also accepts statement fragments. Only the item grammar
    // recognizes nested item loops. Ignore "comptime" in literals and comments.
    let entry = if entry == TopEntryPoint::MacroStmts && (0..lexed.len()).any(|i| {
        lexed.kind(i) == K::IDENT && lexed.text(i) == "comptime"
            && next_non_trivia(&lexed, i + 1).is_some_and(|n| lexed.kind(n) == K::FOR_KW)
    }) {
        TopEntryPoint::SourceFile
    } else {
        entry
    };
    let input = lexed.to_input(edition);
    let output = entry.parse(Tokens::from(&input).with_extensions(extensions).with_verification(verification));
    let mut stack = LinearGuard::new(BrandedVec::<ShadowScope>::new(), |v| v.free(cx));
    let mut sites = LinearGuard::new(BrandedVec::<Substitution>::new(), |v| v.free(cx));
    let invalid = ItemComptimeForError::ExpandedLoweringFailed {
        detail: TextHead::of("inconsistent parser events in comptime for template"),
    };
    let mut at = next_non_trivia(&lexed, 0).unwrap_or(lexed.len());
    for step in output.iter() {
        match step {
            Step::Enter { kind } => {
                let mut scope = ShadowScope { kind, types: 0, values: 0, pending: 0, type_path: false };
                if let Some(parent) = stack.as_mut_slice().last_mut() {
                    if kind == K::GENERIC_PARAM_LIST && at < lexed.len() && lexed.kind(at) == K::L_ANGLE {
                        // Generic names are in scope even for earlier bounds in the same list.
                        parent.types |= scan_generic_param_shadow_mask(&lexed, at, bindings);
                    }
                    scope.types = parent.types;
                    if matches!(kind, K::ITEM_LIST | K::ASSOC_ITEM_LIST) && parent.kind == K::FOR_EXPR {
                        scope.types |= parent.pending;
                    }
                    scope.values = if kind == K::FN { 0 } else { parent.values };
                    if kind == K::BLOCK_EXPR && matches!(parent.kind, K::IF_EXPR | K::WHILE_EXPR) {
                        // Only the consequent sees the condition's bindings, never the else.
                        scope.values |= core::mem::take(&mut parent.pending);
                    }
                    // The innermost path decides. In `[T; T]` the element is a
                    // PATH_TYPE and the length a PATH_EXPR, just like the index in arr[T].
                    scope.type_path = kind == K::PATH_TYPE || (parent.type_path && kind != K::PATH_EXPR);
                }
                stack.try_push(cx, scope).map_err(|refused| refused.why)?;
            }
            Step::Exit => {
                let scope = stack.pop().ok_or(invalid)?;
                if let Some(parent) = stack.as_mut_slice().last_mut() {
                    // A let binding starts after its initializer. Function and closure
                    // parameters apply only to their owner, never to sibling expressions.
                    if scope.kind == K::LET_STMT {
                        parent.values |= scope.pending;
                    } else if scope.kind == K::PARAM_LIST && matches!(parent.kind, K::FN | K::CLOSURE_EXPR) {
                        parent.values |= scope.pending;
                        // Metatype parameters also bind qualified paths and type
                        // annotations throughout the rest of their owner's body.
                        parent.types |= scope.types;
                    }
                    // A let chain exposes earlier patterns to later operands. Carry the
                    // combined mask up to its consequent without changing the else scope.
                    if matches!(scope.kind, K::LET_EXPR | K::BIN_EXPR | K::PAREN_EXPR)
                        && matches!(parent.kind, K::IF_EXPR | K::WHILE_EXPR | K::MATCH_GUARD
                            | K::BIN_EXPR | K::PAREN_EXPR)
                    {
                        parent.pending |= scope.pending;
                        if parent.kind == K::BIN_EXPR {
                            parent.values |= scope.pending;
                        }
                    }
                    if parent.kind == K::MATCH_ARM {
                        // The complete pattern precedes both the guard and the body.
                        parent.values |= parent.pending;
                        if scope.kind == K::MATCH_GUARD {
                            parent.values |= scope.pending;
                        }
                    }
                    // At pattern exit the next token is `in`. At iterable exit it is
                    // the body's opening brace, even when the iterable itself is a block.
                    if parent.kind == K::FOR_EXPR && at < lexed.len() && lexed.kind(at) == K::L_CURLY {
                        parent.values |= parent.pending;
                    }
                }
            }
            Step::FloatSplit { ends_in_dot } => {
                if at == lexed.len() {
                    return Err(invalid);
                }
                at = next_non_trivia(&lexed, at + 1).unwrap_or(lexed.len());
                for _ in 0..if ends_in_dot { 1 } else { 2 } {
                    if stack.pop().ok_or(invalid)?.kind != K::FIELD_EXPR {
                        return Err(invalid);
                    }
                }
            }
            // Templates may be fragments. Syntax diagnostics belong to the expanded file.
            Step::Error { .. } => {}
            Step::Token { n_input_tokens, .. } => {
                for _ in 0..n_input_tokens {
                    let i = at;
                    if i == lexed.len() {
                        return Err(invalid);
                    }
                    at = next_non_trivia(&lexed, i + 1).unwrap_or(lexed.len());
                    if lexed.kind(i) != K::IDENT {
                        continue;
                    }
                    let Some((slot, bit)) = find_binding_slot(bindings, lexed.text(i)) else { continue };
                    let frames = stack.as_mut_slice();
                    let (scope, ancestors) = frames.split_last_mut().ok_or(invalid)?;
                    let scope = *scope;
                    if scope.kind == K::NAME {
                        if ancestors.last().is_some_and(|f| f.kind == K::IDENT_PAT) {
                            if let Some(owner) = ancestors.iter_mut().rev().find(|f| {
                                matches!(f.kind, K::PARAM_LIST | K::LET_STMT | K::LET_EXPR
                                    | K::MATCH_ARM | K::FOR_EXPR | K::CLOSURE_EXPR | K::FN)
                            }) {
                                if !matches!(owner.kind, K::CLOSURE_EXPR | K::FN) {
                                    owner.pending |= bit;
                                }
                                // A plain `T: usize` only binds a value. A `T: type`
                                // also hides the outer loop type in later parameters.
                                if owner.kind == K::PARAM_LIST && at < lexed.len()
                                    && lexed.kind(at) == K::COLON
                                    && next_non_trivia(&lexed, at + 1)
                                        .is_some_and(|ty| lexed.kind(ty) == K::TYPE_KW
                                            && next_non_trivia(&lexed, ty + 1).is_some_and(|end|
                                                matches!(lexed.text(end), "," | ")" | "|")))
                                {
                                    owner.types |= bit;
                                }
                            }
                        } else {
                            // An inner comptime for binds a NAME or a tuple of NAMEs.
                            // Its iterable still refers to the outer type bindings.
                            let mut direct = ancestors.iter_mut().rev();
                            if let Some(owner) = direct.find(|f| f.kind != K::TUPLE_PAT) {
                                if owner.kind == K::FOR_EXPR {
                                    owner.pending |= bit;
                                }
                            }
                        }
                        continue;
                    }
                    if scope.types & bit != 0 {
                        continue;
                    }
                    // Only the label is a direct NAME_REF. Bounds and equality RHSs
                    // have their own paths, even when they repeat the label's spelling.
                    if scope.kind == K::NAME_REF && ancestors.last()
                        .is_some_and(|parent| parent.kind == K::ASSOC_TYPE_ARG)
                    {
                        continue;
                    }
                    let prev = prev_non_trivia(&lexed, i);
                    if scope.kind == K::TOKEN_TREE && prev.is_some_and(|p| token_tree_decl_name(&lexed, p)) {
                        continue;
                    }
                    if prev.is_some_and(|p| lexed.kind(p) == K::DOT
                        || (lexed.kind(p) == K::COLON && p > 0 && lexed.kind(p - 1) == K::COLON))
                    {
                        continue;
                    }
                    let colon = at < lexed.len() && lexed.kind(at) == K::COLON;
                    let qualifier = colon && at + 1 < lexed.len() && lexed.kind(at + 1) == K::COLON;
                    if !scope.type_path && !qualifier && (colon || scope.values & bit != 0) {
                        continue;
                    }
                    let range = lexed.text_range(i);
                    sites.try_push(cx, Substitution { start: range.start, end: range.end, slot, qualifier })
                        .map_err(|refused| refused.why)?;
                }
            }
        }
    }
    if !stack.is_empty() || at != lexed.len() {
        return Err(invalid);
    }
    Ok(LinearGuard::dismiss(sites))
}

/// Hygienically substitutes `(var_name, concrete_type)` pairs across `body`, preserving comments,
/// literals, substrings (`ToOwned`), field accesses (`self.T`), struct field/literal labels
/// (`S { T: 1 }`), qualified path continuations (`foo::T`), item/local binding names, and inner
/// generic, `let`-pattern, or nested `comptime for` shadowed bindings.
///
/// Automatically wraps non-path compound types in `<...>` before `::` (so `T::default()` for
/// `T = ()` renders as `<()>::default()`).
pub fn substitute_type_bindings(
    body: &str,
    bindings: &[(&str, &str)],
    edition: Edition,
    out: &mut CapString,
) -> Result<(), ItemComptimeForError> using alloc: Alloc<'_> {
    if bindings.is_empty() {
        return append_expansion(out, body);
    }
    if bindings.len() > MAX_ITEM_FOR_TUPLE_ARITY {
        return Err(ItemComptimeForError::InvalidBinding {
            binding: TextHead::of("too many type bindings"),
        });
    }

    BrandedAlloc::scope(alloc, |cx| {
        let sites = LinearGuard::new(
            substitution_sites(
                cx, body, bindings, edition, Extensions::ALL_BLAZE,
                parser::VerificationEnabled::Disabled, TopEntryPoint::MacroStmts,
            )?,
            |v| v.free(cx),
        );
        render_substitutions(body, bindings, sites.as_slice(), out)
    })
}

fn render_substitutions(
    body: &str,
    bindings: &[(&str, &str)],
    sites: &[Substitution],
    out: &mut CapString,
) -> Result<(), ItemComptimeForError> using alloc: Alloc<'_> {
    // Preserve the caller's prefix if any append fails.
    let prefix = out.len();
    let mut rollback = LinearGuard::new(out, move |buf: &mut CapString| buf.truncate(prefix));
    let out = &mut **rollback;
    let invalid = ItemComptimeForError::ExpandedLoweringFailed {
        detail: TextHead::of("invalid comptime for substitution span or binding slot"),
    };
    let mut copied = 0;
    for site in sites {
        append_expansion(out, body.get(copied..site.start).ok_or(invalid)?)?;
        body.get(site.start..site.end).ok_or(invalid)?;
        let replacement = bindings.get(site.slot).ok_or(invalid)?.1;
        if site.qualifier && needs_angle_brackets_before_colon2(replacement) {
            append_expansion(out, "<")?;
            append_expansion(out, replacement)?;
            append_expansion(out, ">")?;
        } else {
            append_expansion(out, replacement)?;
        }
        copied = site.end;
    }
    append_expansion(out, body.get(copied..).ok_or(invalid)?)?;
    LinearGuard::dismiss(rollback);
    Ok(())
}

/// One resolved row of concrete type spellings for a single `comptime for` iteration.
#[derive(Clone, Copy)]
struct TypeRow<'a> {
    elems: [&'a str; MAX_ITEM_FOR_TUPLE_ARITY],
    len: usize,
}

impl<'a> TypeRow<'a> {
    fn single(ty: &'a str) -> Self {
        let mut elems = [""; MAX_ITEM_FOR_TUPLE_ARITY];
        let [first, ..] = &mut elems;
        *first = ty;
        Self { elems, len: 1 }
    }
}

fn fill_bindings<'a, 'buf>(
    binding: ItemForBinding<'a>,
    row: TypeRow<'a>,
    out: &'buf mut [(&'a str, &'a str); MAX_ITEM_FOR_TUPLE_ARITY],
) -> Result<&'buf [(&'a str, &'a str)], ItemComptimeForError> {
    let invalid = ItemComptimeForError::TupleArityMismatch {
        expected: binding.arity(),
        found: row.len,
        element: TextHead::of("comptime for row"),
    };
    if binding.arity() != row.len {
        return Err(invalid);
    }
    let elems = row.elems.get(..row.len).ok_or(invalid)?;
    let mut count = 0;
    match binding {
        ItemForBinding::Wildcard => {}
        ItemForBinding::Single(name) => {
            *out.first_mut().ok_or(invalid)? = (name, *elems.first().ok_or(invalid)?);
            count = 1;
        }
        ItemForBinding::Tuple { names, .. } => {
            for (&name, &elem) in names.iter().zip(elems) {
                if name != "_" {
                    *out.get_mut(count).ok_or(invalid)? = (name, elem);
                    count += 1;
                }
            }
        }
    }
    out.get(..count).ok_or(invalid)
}

/// Resolves an inline `[Ty1, Ty2, ...]` type list or standard named primitive list constant into
/// validated concrete type rows matching `binding`'s arity.
fn resolve_type_rows<'id, 'a>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    iter_target: &'a str,
    binding: ItemForBinding<'_>,
    edition: Edition,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
) -> Result<BrandedVec<'id, TypeRow<'a>>, ItemComptimeForError> using alloc: Alloc<'_> {
    let target = iter_target.trim();
    if u32::try_from(target.len()).is_err() {
        return Err(parse_error_to_item_for_error(ParseError::TooLarge));
    }
    if target.is_empty() {
        return Err(ItemComptimeForError::EmptyTypeList);
    }

    let expected_arity = binding.arity();
    let mut rows = LinearGuard::new(BrandedVec::<TypeRow<'a>>::new(), |v| v.free(cx));

    if let Some(rest) = target.strip_prefix('[') {
        let inner = rest.strip_suffix(']')
            .filter(|_| outer_delims_match(target, K::L_BRACK, K::R_BRACK, edition))
            .ok_or_else(|| ItemComptimeForError::NotATypeList { expr: TextHead::of(target) })?
            .trim();
        if inner.is_empty() {
            return Err(ItemComptimeForError::EmptyTypeList);
        }
        let raw_elems = LinearGuard::new(
            split_top_level_commas(cx, inner, edition, None)?,
            |v| v.free(cx),
        );
        if raw_elems.is_empty() {
            return Err(ItemComptimeForError::EmptyTypeList);
        }

        for &elem in raw_elems.as_slice() {
            match binding {
                ItemForBinding::Single(_) | ItemForBinding::Wildcard => {
                    validate_type_element(elem, edition, extensions, verification)?;
                    rows.try_push(cx, TypeRow::single(elem))
                        .map_err(|refused| refused.why)?;
                }
                ItemForBinding::Tuple { .. } => {
                    let tup_inner = elem.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
                        .filter(|_| outer_delims_match(elem, K::L_PAREN, K::R_PAREN, edition))
                        .ok_or_else(|| ItemComptimeForError::TupleArityMismatch {
                            expected: expected_arity,
                            found: 1,
                            element: TextHead::of(elem),
                        })?.trim();
                    if tup_inner.is_empty() {
                        return Err(ItemComptimeForError::TupleArityMismatch {
                            expected: expected_arity,
                            found: 0,
                            element: TextHead::of(elem),
                        });
                    }
                    let parts = LinearGuard::new(
                        split_top_level_commas(cx, tup_inner, edition, Some((expected_arity, elem)))?,
                        |v| v.free(cx),
                    );
                    let mut elems = [""; MAX_ITEM_FOR_TUPLE_ARITY];
                    for (slot, &part) in elems.iter_mut().zip(parts.as_slice()) {
                        validate_type_element(part, edition, extensions, verification)?;
                        *slot = part;
                    }
                    rows.try_push(cx, TypeRow { elems, len: expected_arity })
                        .map_err(|refused| refused.why)?;
                }
            }
        }
        return Ok(LinearGuard::dismiss(rows));
    }

    if let Some(kind) = PrimListKind::from_name(target) {
        if expected_arity != 1 {
            return Err(ItemComptimeForError::TupleArityMismatch {
                expected: expected_arity,
                found: 1,
                element: TextHead::of(kind.canonical_name()),
            });
        }
        for &ty_name in kind.type_names() {
            rows.try_push(cx, TypeRow::single(ty_name))
                .map_err(|refused| refused.why)?;
        }
        return Ok(LinearGuard::dismiss(rows));
    }

    if is_const_path_like(target, edition) {
        return Err(ItemComptimeForError::UnknownTypeList {
            name: TextHead::of(target),
        });
    }

    Err(ItemComptimeForError::NotATypeList {
        expr: TextHead::of(target),
    })
}

/// Checks that the opening delimiter at the start of `text` matches the closing delimiter at the
/// very end of `text` (rejecting expressions like `[u8] + [u16]`).
fn outer_delims_match(text: &str, open: K, close: K, edition: Edition) -> bool {
    let lexed = LexedStr::new(edition, text);
    let Some(start) = next_non_trivia(&lexed, 0) else { return false };
    if lexed.kind(start) != open {
        return false;
    }
    crate::comptime::group_close(start + 1..lexed.len(), open, close, |i| lexed.kind(i))
        .is_some_and(|end| next_non_trivia(&lexed, end + 1).is_none())
}

fn update_pair(depth: &mut u32, k: K, open: K, close: K) {
    if k == open {
        *depth = depth.saturating_add(1);
    } else if k == close {
        *depth = depth.saturating_sub(1);
    }
}

#[derive(Default)]
struct TypeDepth {
    paren: u32,
    brack: u32,
    curly: u32,
    angle: u32,
}

impl TypeDepth {
    fn outside_groups(&self) -> bool {
        self.paren == 0 && self.brack == 0 && self.curly == 0
    }

    fn at(&self, angle: u32) -> bool {
        self.angle == angle && self.outside_groups()
    }

    /// Consume delimiters, leaving other tokens to the list scanner.
    fn delimiter(&mut self, lexed: &LexedStr<'_>, i: usize, k: K) -> bool {
        if k.is_delimiter() {
            update_pair(&mut self.paren, k, K::L_PAREN, K::R_PAREN);
            update_pair(&mut self.brack, k, K::L_BRACK, K::R_BRACK);
            update_pair(&mut self.curly, k, K::L_CURLY, K::R_CURLY);
            return true;
        }
        if matches!(k, K::L_ANGLE | K::R_ANGLE) && self.outside_groups() {
            // Ignore the closing angle of an arrow.
            if k != K::R_ANGLE || i == 0 || !matches!(lexed.kind(i - 1), K::MINUS | K::EQ) {
                update_pair(&mut self.angle, k, K::L_ANGLE, K::R_ANGLE);
            }
            return true;
        }
        false
    }
}

/// Splits `inner` on top-level commas respecting `()`, `[]`, `{}`, `<>` nesting and trivia/literals.
/// Allows a trailing comma; refuses empty middle elements (e.g. `u8, , u16`).
fn split_top_level_commas<'id, 'a>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    inner: &'a str,
    edition: Edition,
    tuple: Option<(usize, &str)>,
) -> Result<BrandedVec<'id, &'a str>, ItemComptimeForError> using alloc: Alloc<'_> {
    let lexed = LexedStr::new(edition, inner);
    if lexed.errors().next().is_some() {
        return Err(ItemComptimeForError::NonTypeElement { element: TextHead::of(inner) });
    }
    let mut out = LinearGuard::new(BrandedVec::<&'a str>::new(), |v| v.free(cx));
    let element = |start: usize, end: usize| inner.get(start..end).ok_or_else(|| {
        ItemComptimeForError::NonTypeElement { element: TextHead::of(inner) }
    });
    let mut depth = TypeDepth::default();
    // Count excess elements for the diagnostic without retaining their spans.
    let limit = tuple.map_or(MAX_ITEM_FOR_EXPANDED, |(n, _)| n.min(MAX_ITEM_FOR_TUPLE_ARITY));
    let mut count = 0usize;
    // Keep internal trivia but never splice a trailing line comment into generated syntax.
    let mut elem_start = None;
    let mut elem_end = 0usize;

    for i in 0..lexed.len() {
        let k = lexed.kind(i);
        if k.is_trivia() {
            continue;
        }
        if !depth.delimiter(&lexed, i, k) && k == K::COMMA && depth.at(0) {
            let start = elem_start.take().ok_or(ItemComptimeForError::NonTypeElement {
                element: TextHead::of(""),
            })?;
            count += 1;
            if count <= limit {
                out.try_push(cx, element(start, elem_end)?)
                    .map_err(|refused| refused.why)?;
            }
            continue;
        }
        let range = lexed.text_range(i);
        elem_start.get_or_insert(range.start);
        elem_end = range.end;
    }

    if let Some(start) = elem_start {
        count += 1;
        if count <= limit {
            out.try_push(cx, element(start, elem_end)?)
                .map_err(|refused| refused.why)?;
        }
    }
    if let Some((expected, elem)) = tuple {
        if count != expected || count > limit {
            return Err(ItemComptimeForError::TupleArityMismatch {
                expected,
                found: count,
                element: TextHead::of(elem),
            });
        }
    } else if count > limit {
        return Err(ItemComptimeForError::TooManyExpandedItems { count, max: limit });
    }

    Ok(LinearGuard::dismiss(out))
}

/// Validates that `elem` is a syntactically valid concrete Rust/Blaze type (supporting Blaze
/// extension types like `&uniq T`, `{ a: u32 }`, and `ErrA | ErrB` while refusing integer,
/// negative integer, float, string, char, and boolean literals, wildcards `_`, and malformed tokens).
fn validate_type_element(
    elem: &str,
    edition: Edition,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
) -> Result<(), ItemComptimeForError> {
    let trimmed = elem.trim();
    if trimmed.is_empty() || trimmed == "_" {
        return Err(ItemComptimeForError::NonTypeElement {
            element: TextHead::of(trimmed),
        });
    }
    let lexed = LexedStr::new(edition, trimmed);
    if lexed.errors().next().is_some() {
        return Err(ItemComptimeForError::NonTypeElement {
            element: TextHead::of(trimmed),
        });
    }
    for i in 0..lexed.len() {
        let k = lexed.kind(i);
        if k.is_trivia() {
            continue;
        }
        if matches!(
            k,
            K::INT_NUMBER
                | K::FLOAT_NUMBER
                | K::STRING
                | K::BYTE_STRING
                | K::C_STRING
                | K::CHAR
                | K::BYTE
                | K::TRUE_KW
                | K::FALSE_KW
                | K::MINUS
        ) {
            return Err(ItemComptimeForError::NonTypeElement {
                element: TextHead::of(trimmed),
            });
        }
        break;
    }
    let input = lexed.to_input(edition);
    let tokens = Tokens::from(&input).with_extensions(extensions).with_verification(verification);
    let output = TopEntryPoint::Type.parse(tokens);
    for step in output.steps() {
        match step {
            OutlineStep::Step(Step::Error { .. } | Step::Enter { kind: K::ERROR }) => {
                return Err(ItemComptimeForError::NonTypeElement {
                    element: TextHead::of(trimmed),
                });
            }
            OutlineStep::Step(
                Step::Enter { .. } | Step::Exit | Step::Token { .. } | Step::FloatSplit { .. },
            )
            | OutlineStep::Lazy { .. } => {}
        }
    }
    Ok(())
}

/// Returns `true` when `target` is a bare or `::`-qualified identifier path (e.g. `UNKNOWN_TYPES`,
/// `foo::MY_TYPES`) so diagnostics distinguish unknown type-list constants from non-list literals.
fn is_const_path_like(target: &str, edition: Edition) -> bool {
    let lexed = LexedStr::new(edition, target);
    if lexed.errors().next().is_some() {
        return false;
    }
    let mut saw_ident = false;
    let mut colon_run = 0u32;
    for i in 0..lexed.len() {
        let k = lexed.kind(i);
        if k.is_trivia() {
            continue;
        }
        if matches!(k, K::IDENT | K::CRATE_KW | K::SELF_KW | K::SUPER_KW) {
            if colon_run == 1 {
                return false;
            }
            colon_run = 0;
            saw_ident |= k == K::IDENT;
        } else if k == K::COLON && colon_run < 2 {
            colon_run += 1;
        } else {
            return false;
        }
    }
    saw_ident && colon_run == 0
}

fn find_binding_slot(bindings: &[(&str, &str)], ident: &str) -> Option<(usize, u8)> {
    let norm_ident = strip_raw_ident(ident);
    for (idx, &(var, _)) in bindings.iter().enumerate() {
        if strip_raw_ident(var) == norm_ident {
            return Some((idx, 1u8.checked_shl(u32::try_from(idx).ok()?)?));
        }
    }
    None
}

/// Returns `true` if `ty` must be wrapped as `<ty>` when placed immediately before `::`
/// (e.g. `()`, `(u8, i8)`, `&str`, `[u8; 4]`, `Option<u8>`). Bare identifiers and simple paths
/// (`u8`, `bool`, `MyType`) return `false` so `u8::BITS` stays idiomatic.
fn needs_angle_brackets_before_colon2(ty: &str) -> bool {
    let trimmed = ty.trim();
    if trimmed.is_empty() {
        return false;
    }
    for b in trimmed.bytes() {
        if !(b.is_ascii_alphanumeric() || b == b'_' || b == b':') {
            return true;
        }
    }
    false
}

/// Macro arguments have no NAME nodes. Inspect only the declaration prefix so
/// subsequent type references in the same token tree remain substitution sites.
fn token_tree_decl_name(lexed: &LexedStr<'_>, prev: usize) -> bool {
    match lexed.text(prev) {
        "fn" | "struct" | "enum" | "union" | "trait" | "type" | "static" | "mod" | "let" => true,
        "const" => !prev_non_trivia(lexed, prev).is_some_and(|p| lexed.kind(p) == K::STAR),
        "mut" | "ref" => {
            let mut prefix = prev_non_trivia(lexed, prev);
            if prefix.is_some_and(|p| lexed.text(p) == "ref") {
                prefix = prefix.and_then(|p| prev_non_trivia(lexed, p));
            }
            prefix.is_some_and(|p| matches!(lexed.text(p), "static" | "let"))
        }
        _ => false,
    }
}

fn prev_non_trivia(lexed: &LexedStr<'_>, mut i: usize) -> Option<usize> {
    while i > 0 {
        i -= 1;
        if !lexed.kind(i).is_trivia() {
            return Some(i);
        }
    }
    None
}

fn next_non_trivia(lexed: &LexedStr<'_>, mut i: usize) -> Option<usize> {
    while i < lexed.len() {
        if !lexed.kind(i).is_trivia() {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Scans a `<...>` generic parameter list starting at `angle_idx` and returns the bitmask of
/// `bindings` shadowed by declared generic type parameters at angle depth 1.
fn scan_generic_param_shadow_mask(
    lexed: &LexedStr<'_>,
    angle_idx: usize,
    bindings: &[(&str, &str)],
) -> u8 {
    let mut mask = 0u8;
    let mut depth = TypeDepth { angle: 1, ..TypeDepth::default() };
    let mut expect_param_name = true;
    let mut i = angle_idx + 1;
    while i < lexed.len() && depth.angle > 0 {
        let k = lexed.kind(i);
        if k.is_trivia() {
            i += 1;
            continue;
        }
        // Skip outer attributes on generic parameters (`fn f<#[attr] T>()`).
        if k == K::POUND && depth.at(1) {
            if let Some(lb) = next_non_trivia(lexed, i + 1).filter(|&lb| lexed.kind(lb) == K::L_BRACK) {
                i = crate::comptime::group_close(lb + 1..lexed.len(), K::L_BRACK, K::R_BRACK, |j| {
                    lexed.kind(j)
                }).map_or(lexed.len(), |close| close + 1);
                continue;
            }
        }
        if !depth.delimiter(lexed, i, k) && depth.at(1) && k != K::CONST_KW {
            if k == K::IDENT && expect_param_name {
                if let Some((_, bit)) = find_binding_slot(bindings, lexed.text(i)) {
                    mask |= bit;
                }
            }
            expect_param_name = k == K::COMMA;
        }
        i += 1;
    }
    mask
}

fn slice_token_span<'a>(view: ZirView<'a>, first: usize, last: usize) -> Option<&'a str> {
    if first > last || last >= view.token_ranges.len() {
        return None;
    }
    let lo = usize::try_from(view.token_ranges.get(first)?.start).ok()?;
    let hi = usize::try_from(view.token_ranges.get(last)?.end).ok()?;
    core::str::from_utf8(view.strings.get(lo..hi)?).ok()
}

fn count_top_level_items(view: ZirView<'_>) -> usize {
    let mut count = 0usize;
    for &parent in view.item_parent {
        if parent == NONE {
            count += 1;
        }
    }
    count
}

fn compute_slab_expansion_digest(view: ZirView<'_>) -> [u8; 32] {
    let mut h = Hasher::new_derive_key(ITEM_COMPTIME_FOR_DOMAIN);
    let len_u64 = u64::try_from(view.item_kind.len()).unwrap_or(u64::MAX);
    h.update(&len_u64.to_le_bytes());
    // validate() has established equal item column lengths.
    for ((&kind, sig), body) in view.item_kind.iter().zip(view.item_sig_hash).zip(view.item_body_hash) {
        h.update(&[kind]);
        h.update(sig);
        h.update(body);
    }
    h.finalize()
}

fn parse_error_to_item_for_error(err: ParseError) -> ItemComptimeForError {
    let msg = match err {
        ParseError::TooLarge => "expanded source exceeds 4 GiB ZIR limit",
        ParseError::Utf8(_) => "expanded source was not valid UTF-8",
        ParseError::Syntax { .. } => "syntax error in expanded items",
        ParseError::Surface(_) => "surface outline build failed on expanded items",
        ParseError::SurfaceRecord(_) => "surface record build failed on expanded items",
        ParseError::NotBody(_) => "unexpected lazy body error on expanded items",
        ParseError::BadExpansion(detail) => detail,
    };
    ItemComptimeForError::ExpandedLoweringFailed {
        detail: TextHead::of(msg),
    }
}

#[cfg(test)]
mod tests {
    use blaze_comptime::prim_lists::PRIM_TYPE_NAMES;
    use parser::BlazeEdition;

    use super::*;
    use crate::scratch::{guard, string};
    use crate::{ItemIdx, extract_impl_receiver_name};

    #[test]
    fn metatype_parameter_shadows_the_loop_type_only_in_its_function() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = "comptime for T in [u8] { comptime fn Id(T: type, x: T) -> type { T } type X = T; }";
        with alloc = alloc {
            let expanded = guard(
                expand_file_item_comptime_fors(src, Edition::Edition2024, ext)
                    .map_err(|_| "expand metatype parameter")?,
                alloc,
            );
            let ExpandedFileItemFors::Expanded(payload) = &*expanded else {
                return Err("missing expanded function");
            };
            let text = payload.source.as_str();
            assert!(text.contains("comptime fn Id(T: type, x: T) -> type { T }"), "{text}");
            assert!(text.contains("type X = u8;"), "{text}");
        }
        Ok(())
    }

    #[test]
    fn item_loop_rejects_one_level_beyond_the_nesting_limit() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        with alloc = alloc {
            let mut src = string(alloc);
            for _ in 0..=MAX_ITEM_FOR_NESTING {
                src.try_push_str("comptime for _ in [u8] { ").map_err(|_| "loop header")?;
            }
            src.try_push_str("type X = u8;").map_err(|_| "loop body")?;
            for _ in 0..=MAX_ITEM_FOR_NESTING {
                src.try_push_str(" }").map_err(|_| "loop close")?;
            }
            let err = expect_expand_err(
                expand_file_item_comptime_fors(src.as_str(), Edition::Edition2024, ext), alloc,
            );
            assert_eq!(err, ItemComptimeForError::NestingLimitExceeded { max: MAX_ITEM_FOR_NESTING });
        }
        Ok(())
    }

    #[test]
    fn associated_type_labels_preserve_their_names_but_not_their_arguments() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut out = string(alloc);
            substitute_type_bindings(
                "fn f(x: impl Trait<T: Copy>, y: impl Trait<T: Bound<T>>, z: impl Trait<T = T>) {}",
                &[("T", "u8")], Edition::Edition2024, &mut out,
            ).map_err(|_| "associated type arguments")?;
            assert_eq!(out.as_str(),
                "fn f(x: impl Trait<T: Copy>, y: impl Trait<T: Bound<u8>>, z: impl Trait<T = u8>) {}");
        }
        Ok(())
    }

    #[test]
    fn pattern_values_shadow_only_their_guard_and_body() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut out = string(alloc);
            substitute_type_bindings(
                "fn f() { match T { Some(T) if check(T) => T, _ => T }; \
                 if let Some(T) = T && check(T) { let _: T = T; } else { call(T); } \
                 while let Some(T) = T { call(T); } for T in { T } { call(T); } call(T); }",
                &[("T", "u8")], Edition::Edition2024, &mut out,
            ).map_err(|_| "pattern value scopes")?;
            assert_eq!(out.as_str(),
                "fn f() { match u8 { Some(T) if check(T) => T, _ => u8 }; \
                 if let Some(T) = u8 && check(T) { let _: u8 = T; } else { call(u8); } \
                 while let Some(T) = u8 { call(T); } for T in { u8 } { call(T); } call(u8); }");
        }
        Ok(())
    }

    #[test]
    fn macro_argument_declarations_keep_names_and_substitute_types() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut out = string(alloc);
            substitute_type_bindings(
                "emit!(fn T() -> T {} struct T(T); enum T {} union T { x: T } trait T {} \
                 type T = *const T; const T: T = (); static mut T: T = (); mod T {} let mut T: T;);",
                &[("T", "()")], Edition::Edition2024, &mut out,
            ).map_err(|_| "macro argument declarations")?;
            assert_eq!(out.as_str(),
                "emit!(fn T() -> () {} struct T(()); enum T {} union T { x: () } trait T {} \
                 type T = *const (); const T: () = (); static mut T: () = (); mod T {} let mut T: (););");
        }
        Ok(())
    }

    #[test]
    fn value_bindings_end_at_their_function_or_closure() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut out = string(alloc);
            substitute_type_bindings(
                "fn f(T: u32) -> u32 { T } fn g((T, _): (T, T)) -> T { T } \
                 fn h() { call(|T: T| T, |(T, _)| { T }, |T: type| T::new(), T); }",
                &[("T", "A")], Edition::Edition2024, &mut out,
            ).map_err(|_| "parameter scopes")?;
            assert_eq!(out.as_str(),
                "fn f(T: u32) -> u32 { T } fn g((T, _): (A, A)) -> A { T } \
                 fn h() { call(|T: A| T, |(T, _)| { T }, |T: type| T::new(), A); }");
        }
        Ok(())
    }

    #[test]
    fn value_shadows_distinguish_types_from_indices_and_array_lengths() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut out = string(alloc);
            substitute_type_bindings(
                "fn f() { let T = 0; type X = (&[T], *const T, T); let _: [T; T] = [T; T]; \
                 core::mem::size_of::<[T; 1]>(); call(&T, (T, T), arr[T], arr[T][T], get()[T]); }",
                &[("T", "A")], Edition::Edition2024, &mut out,
            ).map_err(|_| "type and value paths")?;
            assert_eq!(out.as_str(),
                "fn f() { let T = 0; type X = (&[A], *const A, A); let _: [A; T] = [T; T]; \
                 core::mem::size_of::<[A; 1]>(); call(&T, (T, T), arr[T], arr[T][T], get()[T]); }");
        }
        Ok(())
    }

    #[test]
    fn generic_shadow_lasts_through_array_lengths_and_ends_at_item_boundary() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut out = string(alloc);
            substitute_type_bindings(
                "fn id<T>(a: [T; 1]) -> [T; 1] { a } type Pair<T> = ([T; 2], T); type X = T;",
                &[("T", "u8")], Edition::Edition2024, &mut out,
            ).map_err(|_| "generic scopes")?;
            assert_eq!(out.as_str(),
                "fn id<T>(a: [T; 1]) -> [T; 1] { a } type Pair<T> = ([T; 2], T); type X = u8;");
        }
        Ok(())
    }

    #[test]
    fn item_loop_reuses_scopes_across_concrete_types() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let expanded = guard(expand_file_item_comptime_fors(
                "comptime for T in [u8, u16] { impl Marker for T { \
                    fn f(T: usize) -> usize { T + core::mem::size_of::<[T; 1]>() } \
                    fn id<T>(a: [T; 1]) -> [T; 1] { a } } }",
                Edition::Edition2024, BlazeEdition::Blaze2026_11.default_extensions(),
            ).map_err(|_| "expand item loop")?, alloc);
            let ExpandedFileItemFors::Expanded(payload) = &*expanded else {
                panic!("expected expanded items");
            };
            let text = payload.source.as_str();
            assert!(text.contains("T + core::mem::size_of::<[u8; 1]>()"), "{text}");
            assert!(text.contains("T + core::mem::size_of::<[u16; 1]>()"), "{text}");
            assert_eq!(text.matches("fn id<T>(a: [T; 1]) -> [T; 1] { a }").count(), 2);
        }
        Ok(())
    }

    #[test]
    fn substitution_preserves_the_prefix_on_refused_growth() -> Result<(), &'static str> {
        let base = blaze_own::testing::heap().alloc();
        let events = blaze_own::testing::every_failure(&base, |allocator| -> Result<(), ItemComptimeForError> {
            let erased = blaze_own::Erased::new(allocator);
            let alloc = erased.handle();
            with alloc = alloc {
                let mut out = guard(CapString::try_with_capacity(16)?, alloc);
                out.try_push_str("prefix ")?;
                let result = substitute_type_bindings(
                    "x: T", &[("T", "VeryLongConcreteType")], Edition::Edition2024, &mut out,
                );
                if result.is_err() {
                    assert_eq!(out.as_str(), "prefix ");
                } else {
                    assert_eq!(out.as_str(), "prefix x: VeryLongConcreteType");
                }
                result
            }
        }).map_err(|_| "each allocation failure must roll back without leaks")?;
        assert!(events >= 2);
        Ok(())
    }

    /// Consumes `Ok` linearly via `DropWith` instead of calling unmarked `Result::err`.
    fn expect_expand_err(
        #[blaze::consumes] res: Result<ExpandedFileItemFors, ItemComptimeForError>,
        alloc: Alloc<'_>,
    ) -> ItemComptimeForError {
        match res {
            Ok(expanded) => {
                expanded.drop_with(alloc);
                panic!("expected expansion error, got Ok");
            }
            Err(err) => err,
        }
    }

    #[test]
    fn expands_inline_type_list_into_three_distinct_validated_impls() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = r#"
            trait OwnedMarker {}
            /// Doc comment before `comptime for` must be preserved, never silently dropped.
            comptime for T in [u8, u16, bool] {
                impl OwnedMarker for T {}
            }
        "#;

        with alloc = alloc {
            let file = guard(
                lower_file(src.as_bytes(), Edition::Edition2024, ext).map_err(|_| "lower file")?,
                alloc,
            );
            let blocks = guard(extract_item_comptime_for_blocks(file.view()), alloc);
            assert_eq!(blocks.len(), 1);
            assert_eq!(blocks.as_slice()[0].binding_text, "T");
            assert_eq!(blocks.as_slice()[0].iter_target, "[u8, u16, bool]");

            let expanded = guard(
                expand_item_comptime_for_to_slab(blocks[0], Edition::Edition2024, ext)
                    .map_err(|_| "expand inline list")?,
                alloc,
            );
            let view = expanded.slab.view();
            view.validate().map_err(|_| "valid expanded ZIR")?;
            assert_eq!(expanded.expanded_item_count, 3);
            assert_eq!(view.item_kind.len(), 3);

            let receivers = [
                extract_impl_receiver_name(view, ItemIdx(0)),
                extract_impl_receiver_name(view, ItemIdx(1)),
                extract_impl_receiver_name(view, ItemIdx(2)),
            ];
            assert_eq!(receivers, [Some("u8"), Some("u16"), Some("bool")]);
            assert_ne!(view.item_sig_hash[0], view.item_sig_hash[1]);
            assert_ne!(view.item_sig_hash[1], view.item_sig_hash[2]);

            // Causal Rule-21 check: shifting source lines/comments outside the block keeps the
            // exact same expansion digest and item-relative hashes.
            let mut shifted_src = string(alloc);
            shifted_src.push_str("\n\n// leading comment\n");
            shifted_src.push_str(src);
            let shifted_file = guard(
                lower_file(shifted_src.as_bytes(), Edition::Edition2024, ext).map_err(|_| "lower shifted")?,
                alloc,
            );
            let shifted_blocks = guard(extract_item_comptime_for_blocks(shifted_file.view()), alloc);
            let shifted_expanded = guard(
                expand_item_comptime_for_to_slab(shifted_blocks[0], Edition::Edition2024, ext)
                    .map_err(|_| "expand shifted")?,
                alloc,
            );
            assert_eq!(expanded.digest, shifted_expanded.digest);
            assert_eq!(view.item_sig_hash, shifted_expanded.slab.view().item_sig_hash);
        }
        Ok(())
    }

    #[test]
    fn expands_prim_types_to_all_17_primitive_impls_and_refuses_invalid_lists() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = r#"
            comptime for T in PRIM_TYPES {
                impl OwnedMarker for T {}
            }
        "#;

        with alloc = alloc {
            let file = guard(
                lower_file(src.as_bytes(), Edition::Edition2024, ext).map_err(|_| "lower prims")?,
                alloc,
            );
            let blocks = guard(extract_item_comptime_for_blocks(file.view()), alloc);
            assert_eq!(blocks.len(), 1);
            let expanded = guard(
                expand_item_comptime_for_to_slab(blocks[0], Edition::Edition2024, ext)
                    .map_err(|_| "expand PRIM_TYPES")?,
                alloc,
            );
            let view = expanded.slab.view();
            view.validate().map_err(|_| "valid 17-impl ZIR")?;
            assert_eq!(expanded.expanded_item_count, 17);
            assert_eq!(view.item_kind.len(), 17);

            for (i, &expected_ty) in PRIM_TYPE_NAMES.iter().enumerate() {
                assert_eq!(view.item_kind[i], ItemKind::Impl.byte());
                assert_eq!(
                    extract_impl_receiver_name(view, ItemIdx(u32::try_from(i).map_err(|_| "impl index overflow")?)),
                    Some(expected_ty),
                    "primitive impl #{i}"
                );
            }

            // Unknown named type list emits typed UnknownTypeList error.
            let unknown_src = "comptime for T in UNKNOWN_TYPES { impl OwnedMarker for T {} }";
            let err = expect_expand_err(
                expand_file_item_comptime_fors(unknown_src, Edition::Edition2024, ext),
                alloc,
            );
            assert_eq!(
                err,
                ItemComptimeForError::UnknownTypeList {
                    name: TextHead::of("UNKNOWN_TYPES")
                }
            );

            // Empty type list `[]` emits typed EmptyTypeList error.
            let empty_src = "comptime for T in [] { impl OwnedMarker for T {} }";
            let empty_err = expect_expand_err(
                expand_file_item_comptime_fors(empty_src, Edition::Edition2024, ext),
                alloc,
            );
            assert_eq!(empty_err, ItemComptimeForError::EmptyTypeList);

            // Non-type elements `[1, 2, 3]` and `[-1]` emit typed NonTypeElement error.
            let bad_elem_src = "comptime for T in [1, 2, 3] { impl OwnedMarker for T {} }";
            let bad_elem_err = expect_expand_err(
                expand_file_item_comptime_fors(bad_elem_src, Edition::Edition2024, ext),
                alloc,
            );
            assert_eq!(
                bad_elem_err,
                ItemComptimeForError::NonTypeElement {
                    element: TextHead::of("1")
                }
            );

            let neg_lit_src = "comptime for T in [-1] { impl OwnedMarker for T {} }";
            let neg_lit_err = expect_expand_err(
                expand_file_item_comptime_fors(neg_lit_src, Edition::Edition2024, ext),
                alloc,
            );
            assert_eq!(
                neg_lit_err,
                ItemComptimeForError::NonTypeElement {
                    element: TextHead::of("-1")
                }
            );

            // Non-list expression `42` emits typed NotATypeList error.
            let bad_expr_src = "comptime for T in 42 { impl OwnedMarker for T {} }";
            let bad_expr_err = expect_expand_err(
                expand_file_item_comptime_fors(bad_expr_src, Edition::Edition2024, ext),
                alloc,
            );
            assert_eq!(
                bad_expr_err,
                ItemComptimeForError::NotATypeList {
                    expr: TextHead::of("42")
                }
            );
        }
        Ok(())
    }

    #[test]
    fn trailing_line_comments_cannot_hide_the_item_after_an_expansion() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        with alloc = alloc {
            for src in [
                "comptime for T in [u8] { fn f() {} // comment\n } fn next() {}",
                "#[inline] comptime for T in [u8] { fn f() {} // comment\n } fn next() {}",
                "comptime for U in [u16] { comptime for T in [u8] { fn f() {} // comment\n } fn next() {} }",
                "comptime for U in [u16] { #[inline] comptime for T in [u8] { fn f() {} // comment\n } fn next() {} }",
            ] {
                let expanded = guard(
                    expand_file_item_comptime_fors(src, Edition::Edition2024, ext).map_err(|_| "expand file")?,
                    alloc,
                );
                let ExpandedFileItemFors::Expanded(payload) = &*expanded else {
                    panic!("expected expansion for {src}");
                };
                let view = payload.slab.view();
                assert_eq!(count_top_level_items(view), 2, "{src}");
                assert_eq!(view.item_kind[1], ItemKind::Fn.byte(), "{src}");
                assert_eq!(view.item_name_text(1), "next", "{src}");
            }
        }
        Ok(())
    }

    #[test]
    fn expands_multi_item_nested_tuple_pair_and_associated_consts() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = r#"
            trait Marker {}
            comptime for T in [u8, u16] {
                impl Marker for T {}
                impl IntMeta for T {
                    const BITS: u32 = T::BITS;
                    const MIN_VAL: T = T::MIN;
                    const MAX_VAL: T = T::MAX;
                    fn zero() -> T { 0 }
                }
            }
            comptime for (U, S) in [(u8, i8), (u16, i16)] {
                impl SignedTwin for U {
                    type Twin = S;
                }
            }
            comptime for A in [u8, u16] {
                comptime for B in [i8, i16] {
                    impl Pair<B> for A {}
                }
            }
        "#;

        with alloc = alloc {
            let expanded = guard(
                expand_file_item_comptime_fors(src, Edition::Edition2024, ext).map_err(|_| "expand rich file")?,
                alloc,
            );
            let ExpandedFileItemFors::Expanded(payload) = &*expanded else {
                panic!("expected Expanded outcome");
            };
            payload.slab.view().validate().map_err(|_| "valid rich ZIR")?;
            assert_eq!(payload.expanded_block_count, 3);
            // Counts strictly expanded items: 2*2 (Marker + IntMeta) + 2 (SignedTwin) + 2*2 (Pair) = 10.
            assert_eq!(payload.expanded_item_count, 10);
            assert!(payload.source.as_str().contains("const BITS: u32 = u8::BITS;"));
            assert!(payload.source.as_str().contains("const MAX_VAL: u16 = u16::MAX;"));
            assert!(payload.source.as_str().contains("type Twin = i8;"));
            assert!(payload.source.as_str().contains("type Twin = i16;"));
            assert!(payload.source.as_str().contains("impl Pair<i16> for u16 {}"));
        }
        Ok(())
    }

    #[test]
    fn hygienic_substitution_preserves_substrings_fields_locals_and_nested_shadows() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = r#"
            comptime for T in [(), u8] {
                impl ToOwned for T {
                    type Owned = T;
                    fn to_owned(&self) -> T {
                        let T: u32 = 1;
                        let _use_local = T + 1;
                        let _ = self.T;
                        let _ = Wrapper { T: 2, val: *self };
                        let _ = "T";
                        let _ = crate::T::helper();
                        T::default()
                    }
                    fn shadow<T>(x: T) -> T { x }
                }
            }
            comptime for T in [u8] {
                comptime for T in [i8, i16] {
                    impl InnerOnly for T {}
                }
            }
        "#;

        with alloc = alloc {
            let expanded = guard(
                expand_file_item_comptime_fors(src, Edition::Edition2024, ext).map_err(|_| "expand hygienic impls")?,
                alloc,
            );
            let ExpandedFileItemFors::Expanded(payload) = &*expanded else {
                panic!("expected Expanded");
            };
            payload.slab.view().validate().map_err(|_| "valid hygienic ZIR")?;
            let text = payload.source.as_str();

            // Substring `ToOwned` is NEVER clobbered.
            assert!(text.contains("impl ToOwned for ()"), "{text}");
            assert!(text.contains("impl ToOwned for u8"), "{text}");
            assert!(!text.contains("u8oOwned"), "{text}");
            assert!(!text.contains("()oOwned"), "{text}");

            // Field access `self.T`, struct literal field `T: 2`, local `let T: u32` and its
            // value use `T + 1`, string `"T"`, qualified path tail `crate::T`, shadowed generic
            // `fn shadow<T>(x: T) -> T`, and shadowed inner `comptime for T` are all preserved.
            assert!(text.contains("let T: u32 = 1;"), "{text}");
            assert!(text.contains("let _use_local = T + 1;"), "{text}");
            assert!(text.contains("let _ = self.T;"), "{text}");
            assert!(text.contains("Wrapper { T: 2, val: *self }"), "{text}");
            assert!(text.contains("let _ = \"T\";"), "{text}");
            assert!(text.contains("crate::T::helper()"), "{text}");
            assert!(text.contains("fn shadow<T>(x: T) -> T { x }"), "{text}");
            assert!(text.contains("impl InnerOnly for i8 {}"), "{text}");
            assert!(text.contains("impl InnerOnly for i16 {}"), "{text}");
            assert!(!text.contains("impl InnerOnly for u8"), "{text}");

            // Compound type `()` gets `<()>::default()`, while bare `u8` stays `u8::default()`.
            assert!(text.contains("<()>::default()"), "{text}");
            assert!(text.contains("u8::default()"), "{text}");
        }
        Ok(())
    }

    #[test]
    fn tuple_binding_uses_tokens_even_when_comments_contain_commas() -> Result<(), &'static str> {
        let binding = parse_item_for_binding("(A, /* second, */ B, // ignored,\n _,)").map_err(|_| "parse tuple")?;
        let ItemForBinding::Tuple { names, len } = binding else { panic!("expected tuple") };
        assert_eq!(&names[..len], &["A", "B", "_"]);
        assert_eq!(parse_item_for_binding("(/* only */ T)"), Ok(ItemForBinding::Single("T")));
        assert!(matches!(
            parse_item_for_binding("(A, /* duplicate */ r#A)"),
            Err(ItemComptimeForError::DuplicateBinding { .. })
        ));
        assert!(parse_item_for_binding("(A /* missing comma */ B)").is_err());
        assert!(parse_item_for_binding("(A, /* empty */, B)").is_err());
        Ok(())
    }

    #[test]
    fn element_edges_exclude_comments_without_removing_internal_trivia() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = r#"
            comptime for T in [ /* first */ u8 // element
            ] { type X = T; }
            comptime for (A, /* second */ B) in [
                (u16 // before comma
                , Option</* inner */ u32> /* last */), // trailing
            ] { type Y = (A, B); }
        "#;
        with alloc = alloc {
            let expanded = guard(
                expand_file_item_comptime_fors(src, Edition::Edition2024, ext).map_err(|_| "expand lists")?,
                alloc,
            );
            let ExpandedFileItemFors::Expanded(payload) = &*expanded else {
                panic!("expected expanded items");
            };
            let text = payload.source.as_str();
            assert!(text.contains("type X = u8;"), "{text}");
            assert!(text.contains("type Y = (u16, Option</* inner */ u32>);"), "{text}");
        }
        Ok(())
    }
}
