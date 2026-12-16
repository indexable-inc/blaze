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
//! - Substitutes loop type bindings hygienically at the lexical token level (never clobbering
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
use blaze_own::cap::{Box as CapBox, String as CapString, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, TextHead};
use parser::{
    Edition, Extensions, LexedStr, OutlineStep, Step, SyntaxKind as K, Tokens, TopEntryPoint,
    word_kind,
};

use crate::{
    ItemKind, NONE, ParseError, RangeU32, ZirInst, ZirSlab, ZirTag, ZirView, lower_file,
};

/// Domain separator for deterministic item-level `comptime for` expansion digests (Rule 21).
pub const ITEM_COMPTIME_FOR_DOMAIN: &str = "blaze.zir.item_comptime_for.v1";

/// Maximum nesting depth for nested item-level `comptime for` blocks (Rule 18).
pub const MAX_ITEM_FOR_NESTING: usize = 8;

/// Maximum total expanded iterations/items permitted from one `comptime for` expansion (Rule 18).
pub const MAX_ITEM_FOR_EXPANDED: usize = 4096;

/// Maximum tuple binding arity supported in `comptime for (A, B, ...) in [...]` (Rule 18).
pub const MAX_ITEM_FOR_TUPLE_ARITY: usize = 8;

/// Maximum tracked nested shadow frames during hygienic token substitution (Rule 18).
const MAX_SHADOW_DEPTH: usize = 16;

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
        source.drop_with(alloc);
        slab.drop_with(alloc);
    }
}

/// Deterministic expansion outcome for a whole source file (compact 1-word enum via `CapBox`).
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
            Self::Expanded(boxed) => boxed.drop_with_alloc_inner(alloc),
        }
    }
}

/// Extracts all outermost item/module-level `comptime for <binding> in <iterable> { ... }` blocks
/// from `view` (at file root, inside inline `mod`, and inside `extern` blocks; never inside `impl`
/// or `fn` bodies). Strictly gated on `!view.extensions.is_none()`.
pub fn extract_item_comptime_for_blocks<'a>(
    view: ZirView<'a>,
) -> CapVec<ZirItemComptimeForBlock<'a>> using alloc: Alloc<'_> {
    if view.extensions.is_none() {
        return CapVec::new();
    }
    let mut out = LinearGuard::new(
        CapVec::<ZirItemComptimeForBlock<'a>>::new(),
        move |v: CapVec<ZirItemComptimeForBlock<'a>>| v.drop_with(alloc),
    );

    for inst_idx in 0..view.tags.len() {
        if view.tags[inst_idx] != ZirTag::Loop as u8 {
            continue;
        }
        let syntax_u16 = u16::try_from(view.data[inst_idx] & 0xffff).unwrap_or(u16::MAX);
        if syntax_u16 != K::FOR_EXPR as u16 {
            continue;
        }
        let parent_item = view.inst_item[inst_idx];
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

        let toks = view.inst_tokens[inst_idx];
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
        if end <= start || end > view.raw_tokens.len() {
            continue;
        }

        // Skip any leading outer attributes (`#[...]`) or outer/inner doc comments attached to `FOR_EXPR`.
        let mut scan = start;
        while scan < end {
            match word_kind(view.raw_tokens[scan]) {
                K::POUND => {
                    scan += 1;
                    if scan < end && word_kind(view.raw_tokens[scan]) == K::L_BRACK {
                        let mut depth = 1u32;
                        scan += 1;
                        while scan < end && depth > 0 {
                            match word_kind(view.raw_tokens[scan]) {
                                K::L_BRACK => depth += 1,
                                K::R_BRACK => depth -= 1,
                                _ => {}
                            }
                            scan += 1;
                        }
                    } else {
                        break;
                    }
                }
                K::OUTER_DOC_COMMENT | K::INNER_DOC_COMMENT | K::COMMENT => {
                    scan += 1;
                }
                _ => break,
            }
        }

        if scan + 4 >= end {
            continue;
        }
        if view.raw_token_text(scan) != "comptime" || word_kind(view.raw_tokens[scan + 1]) != K::FOR_KW
        {
            continue;
        }

        let bind_start = scan + 2;
        let after_bind = if word_kind(view.raw_tokens[bind_start]) == K::L_PAREN {
            let mut depth = 1u32;
            let mut cursor = bind_start + 1;
            while cursor < end && depth > 0 {
                match word_kind(view.raw_tokens[cursor]) {
                    K::L_PAREN => depth += 1,
                    K::R_PAREN => depth -= 1,
                    _ => {}
                }
                cursor += 1;
            }
            if depth != 0 {
                continue;
            }
            cursor
        } else {
            bind_start + 1
        };

        if after_bind >= end || word_kind(view.raw_tokens[after_bind]) != K::IN_KW {
            continue;
        }
        let iter_start = after_bind + 1;

        // Locate the loop body's opening `{` at delimiter depth 0 (outside `[...]` / `(...)`).
        let mut lcurly = None;
        let mut paren_depth = 0u32;
        let mut brack_depth = 0u32;
        for t in iter_start..end {
            match word_kind(view.raw_tokens[t]) {
                K::L_PAREN => paren_depth += 1,
                K::R_PAREN => paren_depth = paren_depth.saturating_sub(1),
                K::L_BRACK => brack_depth += 1,
                K::R_BRACK => brack_depth = brack_depth.saturating_sub(1),
                K::L_CURLY if paren_depth == 0 && brack_depth == 0 => {
                    lcurly = Some(t);
                    break;
                }
                _ => {}
            }
        }
        let Some(lc) = lcurly else { continue };
        if lc <= iter_start || end <= lc + 1 || word_kind(view.raw_tokens[end - 1]) != K::R_CURLY {
            continue;
        }

        let Some(binding_text) = slice_token_span(view, bind_start, after_bind - 1) else {
            continue;
        };
        let Some(iter_target) = slice_token_span(view, iter_start, lc - 1) else {
            continue;
        };
        let body_lo = usize::try_from(view.token_ranges[lc].end).unwrap_or(usize::MAX);
        let body_hi = usize::try_from(view.token_ranges[end - 1].start).unwrap_or(0);
        if body_lo > body_hi {
            continue;
        }
        let Some(body_text) = view
            .strings
            .get(body_lo..body_hi)
            .and_then(|b| core::str::from_utf8(b).ok())
        else {
            continue;
        };

        let outer_attrs = if scan > start {
            let attr_lo = usize::try_from(view.token_ranges[start].start).unwrap_or(0);
            let attr_hi = usize::try_from(view.token_ranges[scan].start).unwrap_or(attr_lo);
            view.strings
                .get(attr_lo..attr_hi)
                .and_then(|b| core::str::from_utf8(b).ok())
                .map_or("", str::trim)
        } else {
            ""
        };

        let Ok(for_inst_u32) = u32::try_from(inst_idx) else {
            continue;
        };
        let full_byte_range = RangeU32 {
            start: view.token_ranges[start].start,
            end: view.token_ranges[end - 1].end,
        };

        out.push(ZirItemComptimeForBlock {
            verification: view.verification,
            parent_item,
            for_inst: ZirInst(for_inst_u32),
            binding_text: binding_text.trim(),
            iter_target: iter_target.trim(),
            body_text,
            outer_attrs,
            full_byte_range,
            token_range: toks,
        });
    }
    LinearGuard::dismiss(out)
}

/// Parses and validates an item-level `comptime for` binding (`T`, `_`, or `(U, S)`).
pub fn parse_item_for_binding(binding_text: &str) -> Result<ItemForBinding<'_>, ItemComptimeForError> {
    let trimmed = binding_text.trim();
    if trimmed.is_empty() {
        return Err(ItemComptimeForError::InvalidBinding {
            binding: TextHead::of(binding_text),
        });
    }
    if trimmed == "_" {
        return Ok(ItemForBinding::Wildcard);
    }
    if trimmed.starts_with('(') && trimmed.ends_with(')') {
        let inner = &trimmed[1..trimmed.len() - 1];
        let mut names = [""; MAX_ITEM_FOR_TUPLE_ARITY];
        let mut len = 0usize;
        let mut saw_comma = false;
        let mut parts = inner.split(',').peekable();
        while let Some(raw_part) = parts.next() {
            if parts.peek().is_some() {
                saw_comma = true;
            }
            let part = raw_part.trim();
            if part.is_empty() {
                if parts.peek().is_none() && len > 0 {
                    // Allow trailing comma `(A, B,)` or 1-tuple `(A,)`.
                    break;
                }
                return Err(ItemComptimeForError::InvalidBinding {
                    binding: TextHead::of(trimmed),
                });
            }
            if len >= MAX_ITEM_FOR_TUPLE_ARITY {
                return Err(ItemComptimeForError::InvalidBinding {
                    binding: TextHead::of(trimmed),
                });
            }
            if part != "_" {
                if validate_ident(part).is_err() {
                    return Err(ItemComptimeForError::InvalidBinding {
                        binding: TextHead::of(part),
                    });
                }
                let norm = strip_raw_ident(part);
                for &prev in &names[..len] {
                    if prev != "_" && strip_raw_ident(prev) == norm {
                        return Err(ItemComptimeForError::DuplicateBinding {
                            name: TextHead::of(part),
                        });
                    }
                }
            }
            names[len] = part;
            len += 1;
        }
        if len == 0 {
            return Err(ItemComptimeForError::InvalidBinding {
                binding: TextHead::of(trimmed),
            });
        }
        // `(T)` without a comma is a parenthesized single binding, not a tuple pattern.
        if len == 1 && !saw_comma {
            return if names[0] == "_" {
                Ok(ItemForBinding::Wildcard)
            } else {
                Ok(ItemForBinding::Single(names[0]))
            };
        }
        return Ok(ItemForBinding::Tuple { names, len });
    }
    if validate_ident(trimmed).is_err() {
        return Err(ItemComptimeForError::InvalidBinding {
            binding: TextHead::of(trimmed),
        });
    }
    Ok(ItemForBinding::Single(trimmed))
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
    expand_block_into(block, edition, extensions, 0, &mut iter_count, &mut rendered)?;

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

    let initial = LinearGuard::new(
        lower_file(source.as_bytes(), edition, extensions).map_err(parse_error_to_item_for_error)?,
        move |f: crate::ZirFile| f.drop_with(alloc),
    );
    let blocks = LinearGuard::new(
        extract_item_comptime_for_blocks(initial.view()),
        move |v: CapVec<ZirItemComptimeForBlock<'_>>| with alloc = alloc { v.free() },
    );
    if blocks.is_empty() {
        return Ok(ExpandedFileItemFors::Unchanged);
    }

    let mut out = LinearGuard::new(
        CapString::try_with_capacity(source.len())?,
        move |s: CapString| s.drop_with(alloc),
    );
    let mut cursor = 0usize;
    let mut expanded_block_count = 0usize;
    let mut expanded_item_count = 0usize;

    for &block in blocks.as_slice() {
        let lo = usize::try_from(block.full_byte_range.start).map_err(|_| {
            ItemComptimeForError::ExpandedLoweringFailed {
                detail: TextHead::of("block start offset overflow"),
            }
        })?;
        let hi = usize::try_from(block.full_byte_range.end).map_err(|_| {
            ItemComptimeForError::ExpandedLoweringFailed {
                detail: TextHead::of("block end offset overflow"),
            }
        })?;
        if lo < cursor || hi > source.len() || lo > hi {
            return Err(ItemComptimeForError::ExpandedLoweringFailed {
                detail: TextHead::of("overlapping or out-of-bounds `comptime for` byte range"),
            });
        }
        out.try_push_str(&source[cursor..lo])?;

        // Expand and validate each block directly through `expand_item_comptime_for_to_slab` so
        // `expanded_item_count` counts strictly the emitted items and respects `MAX_ITEM_FOR_EXPANDED`.
        let block_expanded = LinearGuard::new(
            expand_item_comptime_for_to_slab(block, edition, extensions)?,
            move |e: ExpandedItemForSlab| e.drop_with(alloc),
        );
        expanded_item_count = expanded_item_count.saturating_add(block_expanded.expanded_item_count);
        if expanded_item_count > MAX_ITEM_FOR_EXPANDED {
            return Err(ItemComptimeForError::TooManyExpandedItems {
                count: expanded_item_count,
                max: MAX_ITEM_FOR_EXPANDED,
            });
        }
        out.try_push_str(block_expanded.source.as_str())?;
        cursor = hi;
        expanded_block_count += 1;
    }
    out.try_push_str(&source[cursor..])?;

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
    slab.view().validate().map_err(|_| ItemComptimeForError::ExpandedLoweringFailed {
        detail: TextHead::of("expanded slab failed ZirView::validate"),
    })?;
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
        resolve_type_rows(block.iter_target, binding, edition, extensions, block.verification)?,
        move |v: CapVec<TypeRow<'_>>| with alloc = alloc { v.free() },
    );

    let next_total = total_expanded.saturating_add(rows.len());
    if next_total > MAX_ITEM_FOR_EXPANDED {
        return Err(ItemComptimeForError::TooManyExpandedItems {
            count: next_total,
            max: MAX_ITEM_FOR_EXPANDED,
        });
    }
    *total_expanded = next_total;

    let mut substituted = LinearGuard::new(
        CapString::new(),
        move |s: CapString| s.drop_with(alloc),
    );
    let mut bindings_buf = [("", ""); MAX_ITEM_FOR_TUPLE_ARITY];

    for row in rows.as_slice() {
        let bind_len = fill_bindings(binding, *row, &mut bindings_buf);
        substituted.clear();
        substitute_type_bindings(
            block.body_text,
            &bindings_buf[..bind_len],
            edition,
            &mut substituted,
        )?;

        // Recursively expand any nested item-level `comptime for` inside the substituted body.
        if substituted.as_str().contains("comptime") {
            let nested_file = LinearGuard::new(
                crate::lower::parse(substituted.as_str(), edition, extensions, block.verification, true)
                    .map_err(parse_error_to_item_for_error)?,
                move |f: crate::ZirFile| f.drop_with(alloc),
            );
            let nested_blocks = LinearGuard::new(
                extract_item_comptime_for_blocks(nested_file.view()),
                move |v: CapVec<ZirItemComptimeForBlock<'_>>| with alloc = alloc { v.free() },
            );
            if !nested_blocks.is_empty() {
                let mut nested_out = LinearGuard::new(
                    CapString::try_with_capacity(substituted.len())?,
                    move |s: CapString| s.drop_with(alloc),
                );
                let src = substituted.as_str();
                let mut cursor = 0usize;
                for &inner in nested_blocks.as_slice() {
                    let lo = usize::try_from(inner.full_byte_range.start).unwrap_or(0);
                    let hi = usize::try_from(inner.full_byte_range.end).unwrap_or(src.len());
                    if lo < cursor || hi > src.len() || lo > hi {
                        return Err(ItemComptimeForError::ExpandedLoweringFailed {
                            detail: TextHead::of("nested `comptime for` byte range mismatch"),
                        });
                    }
                    nested_out.try_push_str(&src[cursor..lo])?;
                    expand_block_into(
                        inner,
                        edition,
                        extensions,
                        depth + 1,
                        total_expanded,
                        &mut nested_out,
                    )?;
                    cursor = hi;
                }
                nested_out.try_push_str(&src[cursor..])?;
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
        out.try_push_str(trimmed)?;
        out.try_push('\n')?;
        return Ok(());
    }
    let lowered = LinearGuard::new(
        crate::lower::parse(trimmed, edition, extensions, verification, true).map_err(parse_error_to_item_for_error)?,
        move |f: crate::ZirFile| f.drop_with(alloc),
    );
    let view = lowered.view();
    let mut emitted = false;
    for i in 0..view.item_kind.len() {
        if view.item_parent[i] != NONE {
            continue;
        }
        let Some(item_src) = view.item_source_text(i) else {
            continue;
        };
        out.try_push_str(outer_attrs)?;
        out.try_push('\n')?;
        out.try_push_str(item_src)?;
        out.try_push('\n')?;
        emitted = true;
    }
    if !emitted {
        out.try_push_str(trimmed)?;
        out.try_push('\n')?;
    }
    Ok(())
}

/// One active item-level generic parameter shadow frame (`fn foo<T>`, `impl<T>`, `struct S<T>`).
#[derive(Clone, Copy)]
struct ItemShadowFrame {
    base_depth: u32,
    mask: u8,
    entered_body: bool,
    header_angles: u32,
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
        out.try_push_str(body)?;
        return Ok(());
    }
    if bindings.len() > MAX_ITEM_FOR_TUPLE_ARITY {
        return Err(ItemComptimeForError::InvalidBinding {
            binding: TextHead::of("too many type bindings"),
        });
    }

    let lexed = LexedStr::new(edition, body);
    let tok_count = lexed.len();

    // A rejected append must leave the caller's prefix intact, even when
    // growth fails partway through a multi-token replacement.
    let prefix = out.len();
    let mut rollback = LinearGuard::new(out, move |buf: &mut CapString| buf.truncate(prefix));
    let out = &mut **rollback;

    let mut brace_depth = 0u32;
    let mut paren_depth = 0u32;
    let mut brack_depth = 0u32;
    let mut where_state: Option<(u32, u32)> = None; // (brace_depth, angle_depth)

    // Fixed-size lexical shadow stacks (Rule 18, zero heap allocations).
    let mut loop_shadows = [(0u32, 0u8); MAX_SHADOW_DEPTH];
    let mut loop_shadow_len = 0usize;
    let mut pending_loop_shadow: Option<(usize, usize, usize, u8)> = None;

    let mut item_shadows = [ItemShadowFrame {
        base_depth: 0,
        mask: 0,
        entered_body: false,
        header_angles: 0,
    }; MAX_SHADOW_DEPTH];
    let mut item_shadow_len = 0usize;

    // Block-scoped local `let` binding shadows: `(brace_depth, mask)`.
    let mut local_shadows = [(0u32, 0u8); MAX_SHADOW_DEPTH];
    let mut local_shadow_len = 0usize;

    for i in 0..tok_count {
        let kind = lexed.kind(i);
        let text = lexed.text(i);
        if kind.is_trivia() {
            out.try_push_str(text)?;
            continue;
        }

        let prev_i = prev_non_trivia(&lexed, i);
        let prev_kind = prev_i.map(|p| lexed.kind(p));
        let prev_is_thin_arrow = prev_i.is_some_and(|p| {
            lexed.kind(p) == K::R_ANGLE && p > 0 && lexed.kind(p - 1) == K::MINUS
        });

        // Track `()` and `[]` depths so header `{...}` inside const generics / types are never
        // mistaken for an item body `{`.
        if kind == K::L_PAREN {
            paren_depth = paren_depth.saturating_add(1);
            out.try_push_str(text)?;
            continue;
        }
        if kind == K::R_PAREN {
            paren_depth = paren_depth.saturating_sub(1);
            out.try_push_str(text)?;
            continue;
        }
        if kind == K::L_BRACK {
            brack_depth = brack_depth.saturating_add(1);
            out.try_push_str(text)?;
            continue;
        }
        if kind == K::R_BRACK {
            brack_depth = brack_depth.saturating_sub(1);
            out.try_push_str(text)?;
            continue;
        }

        // Track angle-bracket depth for active item headers and `where` clauses (ignoring `->`/`=>`).
        if kind == K::L_ANGLE && paren_depth == 0 && brack_depth == 0 {
            if let Some((wd, ref mut wa)) = where_state {
                if wd == brace_depth {
                    *wa = wa.saturating_add(1);
                }
            }
            if item_shadow_len > 0 {
                let top = &mut item_shadows[item_shadow_len - 1];
                if !top.entered_body && top.base_depth == brace_depth {
                    top.header_angles = top.header_angles.saturating_add(1);
                }
            }
            out.try_push_str(text)?;
            continue;
        }
        if kind == K::R_ANGLE && paren_depth == 0 && brack_depth == 0 {
            let is_arrow = i > 0 && matches!(lexed.kind(i - 1), K::MINUS | K::EQ);
            if !is_arrow {
                if let Some((wd, ref mut wa)) = where_state {
                    if wd == brace_depth {
                        *wa = wa.saturating_sub(1);
                    }
                }
                if item_shadow_len > 0 {
                    let top = &mut item_shadows[item_shadow_len - 1];
                    if !top.entered_body && top.base_depth == brace_depth {
                        top.header_angles = top.header_angles.saturating_sub(1);
                    }
                }
            }
            out.try_push_str(text)?;
            continue;
        }

        // Track brace depth and update/pop shadow frames cleanly.
        if kind == K::L_CURLY {
            if where_state == Some((brace_depth, 0))
                && paren_depth == 0
                && brack_depth == 0
            {
                where_state = None;
            }
            if item_shadow_len > 0 {
                let top = &mut item_shadows[item_shadow_len - 1];
                let is_body_brace = !top.entered_body
                    && top.base_depth == brace_depth
                    && top.header_angles == 0
                    && paren_depth == 0
                    && brack_depth == 0
                    && !prev_is_thin_arrow
                    && !matches!(prev_kind, Some(K::COLON | K::EQ));
                if is_body_brace {
                    top.entered_body = true;
                }
            }
            brace_depth = brace_depth.saturating_add(1);
            if let Some((_, _, _, mask)) = pending_loop_shadow.filter(|s| s.2 == i) {
                if loop_shadow_len < MAX_SHADOW_DEPTH {
                    loop_shadows[loop_shadow_len] = (brace_depth, mask);
                    loop_shadow_len += 1;
                }
                pending_loop_shadow = None;
            }
            out.try_push_str(text)?;
            continue;
        }
        if kind == K::R_CURLY {
            while loop_shadow_len > 0 && loop_shadows[loop_shadow_len - 1].0 == brace_depth {
                loop_shadow_len -= 1;
            }
            while local_shadow_len > 0 && local_shadows[local_shadow_len - 1].0 == brace_depth {
                local_shadow_len -= 1;
            }
            brace_depth = brace_depth.saturating_sub(1);
            while item_shadow_len > 0
                && item_shadows[item_shadow_len - 1].entered_body
                && item_shadows[item_shadow_len - 1].base_depth == brace_depth
            {
                item_shadow_len -= 1;
            }
            out.try_push_str(text)?;
            continue;
        }
        if kind == K::SEMICOLON {
            if where_state.is_some_and(|(wd, _)| wd == brace_depth) {
                where_state = None;
            }
            while item_shadow_len > 0
                && !item_shadows[item_shadow_len - 1].entered_body
                && item_shadows[item_shadow_len - 1].base_depth == brace_depth
            {
                item_shadow_len -= 1;
            }
            out.try_push_str(text)?;
            continue;
        }
        if kind == K::WHERE_KW && where_state.is_none() {
            where_state = Some((brace_depth, 0));
            out.try_push_str(text)?;
            continue;
        }

        // Detect local `let` pattern bindings that shadow a loop variable in the current block
        // (excluding `if let` / `while let`, whose bindings are scoped to the branch body).
        if kind == K::LET_KW
            && brace_depth > 0
            && !matches!(prev_kind, Some(K::IF_KW | K::WHILE_KW))
        {
            let mask = scan_let_pattern_shadow_mask(&lexed, i + 1, bindings);
            if mask != 0 && local_shadow_len < MAX_SHADOW_DEPTH {
                local_shadows[local_shadow_len] = (brace_depth, mask);
                local_shadow_len += 1;
            }
            out.try_push_str(text)?;
            continue;
        }

        // Detect inner `comptime for <binding> in ... {` that shadows one of our bindings.
        if kind == K::IDENT && text == "comptime" && pending_loop_shadow.is_none() {
            pending_loop_shadow = next_non_trivia(&lexed, i + 1)
                .filter(|&n| lexed.kind(n) == K::FOR_KW)
                .and_then(|n| detect_inner_comptime_for_shadow(&lexed, n + 1, bindings))
                .filter(|shadow| shadow.3 != 0);
        }

        // Detect inner item generic parameters (`impl<T>`, `fn foo<T>`, `struct/union/enum/trait/type S<T>`).
        let gen_open = match kind {
            K::IMPL_KW => next_non_trivia(&lexed, i + 1).filter(|&n| lexed.kind(n) == K::L_ANGLE),
            K::FN_KW | K::STRUCT_KW | K::ENUM_KW | K::TRAIT_KW | K::TYPE_KW => {
                next_non_trivia(&lexed, i + 1)
                    .filter(|&n| lexed.kind(n) == K::IDENT)
                    .and_then(|n| next_non_trivia(&lexed, n + 1))
                    .filter(|&a| lexed.kind(a) == K::L_ANGLE)
            }
            K::IDENT if text == "union" => next_non_trivia(&lexed, i + 1)
                .filter(|&n| lexed.kind(n) == K::IDENT)
                .and_then(|n| next_non_trivia(&lexed, n + 1))
                .filter(|&a| lexed.kind(a) == K::L_ANGLE),
            _ => None,
        };
        if let Some(angle_idx) = gen_open {
            let mask = scan_generic_param_shadow_mask(&lexed, angle_idx, bindings);
            if mask != 0 && item_shadow_len < MAX_SHADOW_DEPTH {
                item_shadows[item_shadow_len] = ItemShadowFrame {
                    base_depth: brace_depth,
                    mask,
                    entered_body: false,
                    header_angles: 0,
                };
                item_shadow_len += 1;
            }
        }

        if kind != K::IDENT {
            out.try_push_str(text)?;
            continue;
        }

        let Some(slot) = find_binding_slot(bindings, text) else {
            out.try_push_str(text)?;
            continue;
        };

        // Never substitute inside an inner `comptime for`'s binding pattern (`bind_start..in_idx`).
        if pending_loop_shadow.is_some_and(|(start, end, _, _)| (start..end).contains(&i)) {
            out.try_push_str(text)?;
            continue;
        }

        let mut type_shadow_mask = 0u8;
        for frame in &item_shadows[..item_shadow_len] {
            type_shadow_mask |= frame.mask;
        }
        for &(_, m) in &loop_shadows[..loop_shadow_len] {
            type_shadow_mask |= m;
        }
        if (type_shadow_mask & (1u8 << slot)) != 0 {
            out.try_push_str(text)?;
            continue;
        }

        let prev_prev_kind = prev_i.and_then(|p| prev_non_trivia(&lexed, p)).map(|p| lexed.kind(p));
        let prev_is_colon2 = prev_i.is_some_and(|p| {
            lexed.kind(p) == K::COLON && p > 0 && lexed.kind(p - 1) == K::COLON
        });

        let next_i = next_non_trivia(&lexed, i + 1);
        let next_kind = next_i.map(|n| lexed.kind(n));
        let next_is_colon2 = next_i.is_some_and(|n| {
            lexed.kind(n) == K::COLON && n + 1 < tok_count && lexed.kind(n + 1) == K::COLON
        });
        let next_is_single_colon =
            next_i.is_some_and(|n| lexed.kind(n) == K::COLON) && !next_is_colon2;

        // `let` bindings live in the value namespace: they shadow value uses like `T + 1`,
        // never type-namespace uses like `T::default()`, `: T`, `-> T`, `<T>`, or `as T`.
        let mut local_shadow_mask = 0u8;
        for &(_, m) in &local_shadows[..local_shadow_len] {
            local_shadow_mask |= m;
        }
        if (local_shadow_mask & (1u8 << slot)) != 0
            && !next_is_colon2
            && !matches!(prev_kind, Some(K::COLON | K::L_ANGLE | K::AS_KW))
            && !prev_is_thin_arrow
        {
            out.try_push_str(text)?;
            continue;
        }

        let in_where_at_depth = where_state.is_some_and(|(wd, _)| wd == brace_depth);

        // Hygienic exclusions: never clobber fields, path tails, declarations, loop bindings,
        // or non-where labels.
        let excluded = prev_kind == Some(K::DOT)
            || prev_is_colon2
            || matches!(
                prev_kind,
                Some(
                    K::FN_KW
                        | K::STRUCT_KW
                        | K::ENUM_KW
                        | K::TRAIT_KW
                        | K::MOD_KW
                        | K::STATIC_KW
                        | K::LET_KW
                        | K::TYPE_KW
                )
            )
            || (prev_kind == Some(K::FOR_KW) && next_kind == Some(K::IN_KW))
            || (prev_kind == Some(K::CONST_KW)
                && !matches!(prev_prev_kind, Some(K::STAR | K::IMPL_KW)))
            || (prev_kind == Some(K::MUT_KW) && prev_prev_kind == Some(K::LET_KW))
            || (next_is_single_colon && !in_where_at_depth);

        if excluded {
            out.try_push_str(text)?;
            continue;
        }

        let replacement = bindings[slot].1;
        if next_is_colon2 && needs_angle_brackets_before_colon2(replacement) {
            out.try_push('<')?;
            out.try_push_str(replacement)?;
            out.try_push('>')?;
        } else {
            out.try_push_str(replacement)?;
        }
    }

    LinearGuard::dismiss(rollback);
    Ok(())
}

/// One resolved row of concrete type spellings for a single `comptime for` iteration.
#[derive(Clone, Copy)]
struct TypeRow<'a> {
    elems: [&'a str; MAX_ITEM_FOR_TUPLE_ARITY],
    len: usize,
}

fn fill_bindings<'a>(
    binding: ItemForBinding<'a>,
    row: TypeRow<'a>,
    out: &mut [(&'a str, &'a str); MAX_ITEM_FOR_TUPLE_ARITY],
) -> usize {
    match binding {
        ItemForBinding::Wildcard => 0,
        ItemForBinding::Single(name) => {
            out[0] = (name, row.elems[0]);
            1
        }
        ItemForBinding::Tuple { names, len } => {
            let mut count = 0usize;
            for idx in 0..len {
                if names[idx] != "_" && idx < row.len {
                    out[count] = (names[idx], row.elems[idx]);
                    count += 1;
                }
            }
            count
        }
    }
}

/// Resolves an inline `[Ty1, Ty2, ...]` type list or standard named primitive list constant into
/// validated concrete type rows matching `binding`'s arity.
fn resolve_type_rows<'a>(
    iter_target: &'a str,
    binding: ItemForBinding<'_>,
    edition: Edition,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
) -> Result<CapVec<TypeRow<'a>>, ItemComptimeForError> using alloc: Alloc<'_> {
    let target = iter_target.trim();
    if target.is_empty() {
        return Err(ItemComptimeForError::EmptyTypeList);
    }

    let expected_arity = binding.arity();
    let mut rows = LinearGuard::new(
        CapVec::<TypeRow<'a>>::new(),
        move |v: CapVec<TypeRow<'a>>| with alloc = alloc { v.free() },
    );

    if target.starts_with('[') {
        if !target.ends_with(']') || !outer_delims_match(target, K::L_BRACK, K::R_BRACK, edition) {
            return Err(ItemComptimeForError::NotATypeList {
                expr: TextHead::of(target),
            });
        }
        let inner = target[1..target.len() - 1].trim();
        if inner.is_empty() {
            return Err(ItemComptimeForError::EmptyTypeList);
        }
        let raw_elems = LinearGuard::new(
            split_top_level_commas(inner, edition)?,
            move |v: CapVec<&'a str>| with alloc = alloc { v.free() },
        );
        if raw_elems.is_empty() {
            return Err(ItemComptimeForError::EmptyTypeList);
        }
        if raw_elems.len() > MAX_ITEM_FOR_EXPANDED {
            return Err(ItemComptimeForError::TooManyExpandedItems {
                count: raw_elems.len(),
                max: MAX_ITEM_FOR_EXPANDED,
            });
        }

        for &elem in raw_elems.as_slice() {
            match binding {
                ItemForBinding::Single(_) | ItemForBinding::Wildcard => {
                    validate_type_element(elem, edition, extensions, verification)?;
                    let mut elems = [""; MAX_ITEM_FOR_TUPLE_ARITY];
                    elems[0] = elem;
                    rows.try_push(TypeRow { elems, len: 1 })
                        .map_err(|_| ItemComptimeForError::AllocFailed)?;
                }
                ItemForBinding::Tuple { .. } => {
                    if !elem.starts_with('(')
                        || !elem.ends_with(')')
                        || !outer_delims_match(elem, K::L_PAREN, K::R_PAREN, edition)
                    {
                        return Err(ItemComptimeForError::TupleArityMismatch {
                            expected: expected_arity,
                            found: 1,
                            element: TextHead::of(elem),
                        });
                    }
                    let tup_inner = elem[1..elem.len() - 1].trim();
                    if tup_inner.is_empty() {
                        return Err(ItemComptimeForError::TupleArityMismatch {
                            expected: expected_arity,
                            found: 0,
                            element: TextHead::of(elem),
                        });
                    }
                    let parts = LinearGuard::new(
                        split_top_level_commas(tup_inner, edition)?,
                        move |v: CapVec<&'a str>| with alloc = alloc { v.free() },
                    );
                    if parts.len() != expected_arity {
                        return Err(ItemComptimeForError::TupleArityMismatch {
                            expected: expected_arity,
                            found: parts.len(),
                            element: TextHead::of(elem),
                        });
                    }
                    let mut elems = [""; MAX_ITEM_FOR_TUPLE_ARITY];
                    for (idx, &part) in parts.as_slice().iter().enumerate() {
                        validate_type_element(part, edition, extensions, verification)?;
                        elems[idx] = part;
                    }
                    rows.try_push(TypeRow { elems, len: expected_arity })
                        .map_err(|_| ItemComptimeForError::AllocFailed)?;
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
            let mut elems = [""; MAX_ITEM_FOR_TUPLE_ARITY];
            elems[0] = ty_name;
            rows.try_push(TypeRow { elems, len: 1 })
                .map_err(|_| ItemComptimeForError::AllocFailed)?;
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
    let mut depth = 0u32;
    let mut opened = false;
    let mut closed_at = None;
    let mut last_non_trivia = None;
    for i in 0..lexed.len() {
        let k = lexed.kind(i);
        if k.is_trivia() {
            continue;
        }
        last_non_trivia = Some(i);
        if !opened {
            if k != open {
                return false;
            }
            opened = true;
            depth = 1;
            continue;
        }
        if closed_at.is_some() {
            return false;
        }
        if k == open {
            depth += 1;
        } else if k == close {
            depth -= 1;
            if depth == 0 {
                closed_at = Some(i);
            }
        }
    }
    opened && depth == 0 && closed_at == last_non_trivia
}

/// Splits `inner` on top-level commas respecting `()`, `[]`, `{}`, `<>` nesting and trivia/literals.
/// Allows a trailing comma; refuses empty middle elements (e.g. `u8, , u16`).
fn split_top_level_commas<'a>(
    inner: &'a str,
    edition: Edition,
) -> Result<CapVec<&'a str>, ItemComptimeForError> using alloc: Alloc<'_> {
    let lexed = LexedStr::new(edition, inner);
    let mut out = LinearGuard::new(
        CapVec::<&'a str>::new(),
        move |v: CapVec<&'a str>| with alloc = alloc { v.free() },
    );
    let mut paren = 0u32;
    let mut brack = 0u32;
    let mut curly = 0u32;
    let mut angle = 0u32;
    let mut elem_start = 0usize;

    for i in 0..lexed.len() {
        let k = lexed.kind(i);
        match k {
            K::L_PAREN => paren += 1,
            K::R_PAREN => paren = paren.saturating_sub(1),
            K::L_BRACK => brack += 1,
            K::R_BRACK => brack = brack.saturating_sub(1),
            K::L_CURLY => curly += 1,
            K::R_CURLY => curly = curly.saturating_sub(1),
            K::L_ANGLE if paren == 0 && brack == 0 && curly == 0 => angle += 1,
            K::R_ANGLE if paren == 0 && brack == 0 && curly == 0 => {
                // Ignore `->` and `=>` arrows when tracking generic angle brackets.
                let is_arrow = i > 0 && matches!(lexed.kind(i - 1), K::MINUS | K::EQ);
                if !is_arrow {
                    angle = angle.saturating_sub(1);
                }
            }
            K::COMMA if paren == 0 && brack == 0 && curly == 0 && angle == 0 => {
                let range = lexed.text_range(i);
                let piece = inner[elem_start..range.start].trim();
                if piece.is_empty() {
                    return Err(ItemComptimeForError::NonTypeElement {
                        element: TextHead::of(""),
                    });
                }
                out.try_push(piece)
                    .map_err(|_| ItemComptimeForError::AllocFailed)?;
                elem_start = range.end;
            }
            _ => {}
        }
    }

    let tail = inner[elem_start..].trim();
    if !tail.is_empty() {
        out.try_push(tail)
            .map_err(|_| ItemComptimeForError::AllocFailed)?;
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
            OutlineStep::Step(Step::Error { .. }) => {
                return Err(ItemComptimeForError::NonTypeElement {
                    element: TextHead::of(trimmed),
                });
            }
            OutlineStep::Step(Step::Enter { kind }) if kind == K::ERROR => {
                return Err(ItemComptimeForError::NonTypeElement {
                    element: TextHead::of(trimmed),
                });
            }
            OutlineStep::Step(_) | OutlineStep::Lazy { .. } => {}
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
        match k {
            K::IDENT => {
                if colon_run == 1 {
                    return false;
                }
                colon_run = 0;
                saw_ident = true;
            }
            K::CRATE_KW | K::SELF_KW | K::SUPER_KW => {
                if colon_run == 1 {
                    return false;
                }
                colon_run = 0;
            }
            K::COLON => {
                colon_run += 1;
                if colon_run > 2 {
                    return false;
                }
            }
            _ => return false,
        }
    }
    saw_ident && colon_run == 0
}

fn find_binding_slot(bindings: &[(&str, &str)], ident: &str) -> Option<usize> {
    let norm_ident = strip_raw_ident(ident);
    for (idx, &(var, _)) in bindings.iter().enumerate() {
        if strip_raw_ident(var) == norm_ident {
            return Some(idx);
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

/// Inspects an inner `comptime for <binding> in <iterable> {` starting at `from` and returns
/// `(bind_start, in_idx, body_lcurly_token_idx, shadowed_binding_bitmask)`.
fn detect_inner_comptime_for_shadow(
    lexed: &LexedStr<'_>,
    from: usize,
    bindings: &[(&str, &str)],
) -> Option<(usize, usize, usize, u8)> {
    let bind_i = next_non_trivia(lexed, from)?;
    let mut mask = 0u8;
    let after_bind = if lexed.kind(bind_i) == K::L_PAREN {
        let mut cursor = bind_i + 1;
        let mut depth = 1u32;
        while cursor < lexed.len() && depth > 0 {
            let k = lexed.kind(cursor);
            match k {
                K::L_PAREN => depth += 1,
                K::R_PAREN => depth -= 1,
                K::IDENT if depth == 1 => {
                    if let Some(slot) = find_binding_slot(bindings, lexed.text(cursor)) {
                        mask |= 1u8 << slot;
                    }
                }
                _ => {}
            }
            cursor += 1;
        }
        if depth != 0 {
            return None;
        }
        cursor
    } else if lexed.kind(bind_i) == K::IDENT {
        if let Some(slot) = find_binding_slot(bindings, lexed.text(bind_i)) {
            mask |= 1u8 << slot;
        }
        bind_i + 1
    } else {
        bind_i + 1
    };

    let in_i = next_non_trivia(lexed, after_bind)?;
    if lexed.kind(in_i) != K::IN_KW {
        return None;
    }
    let mut paren = 0u32;
    let mut brack = 0u32;
    for t in (in_i + 1)..lexed.len() {
        match lexed.kind(t) {
            K::L_PAREN => paren += 1,
            K::R_PAREN => paren = paren.saturating_sub(1),
            K::L_BRACK => brack += 1,
            K::R_BRACK => brack = brack.saturating_sub(1),
            K::L_CURLY if paren == 0 && brack == 0 => {
                return Some((bind_i, in_i, t, mask));
            }
            _ => {}
        }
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
    let mut angle = 1u32;
    let mut paren = 0u32;
    let mut brack = 0u32;
    let mut curly = 0u32;
    let mut expect_param_name = true;
    let mut i = angle_idx + 1;
    while i < lexed.len() && angle > 0 {
        let k = lexed.kind(i);
        if k.is_trivia() {
            i += 1;
            continue;
        }
        // Skip outer attributes on generic parameters (`fn f<#[attr] T>()`).
        let attr = if k == K::POUND && angle == 1 && paren == 0 && brack == 0 && curly == 0 {
            next_non_trivia(lexed, i + 1).filter(|&lb| lexed.kind(lb) == K::L_BRACK)
        } else {
            None
        };
        if let Some(lb) = attr {
            let mut attr_d = 1u32;
            let mut cur = lb + 1;
            while cur < lexed.len() && attr_d > 0 {
                match lexed.kind(cur) {
                    K::L_BRACK => attr_d += 1,
                    K::R_BRACK => attr_d -= 1,
                    _ => {}
                }
                cur += 1;
            }
            i = cur;
            continue;
        }
        match k {
            K::L_PAREN => paren += 1,
            K::R_PAREN => paren = paren.saturating_sub(1),
            K::L_BRACK => brack += 1,
            K::R_BRACK => brack = brack.saturating_sub(1),
            K::L_CURLY => curly += 1,
            K::R_CURLY => curly = curly.saturating_sub(1),
            K::L_ANGLE if paren == 0 && brack == 0 && curly == 0 => angle += 1,
            K::R_ANGLE if paren == 0 && brack == 0 && curly == 0 => {
                let is_arrow = i > 0 && matches!(lexed.kind(i - 1), K::MINUS | K::EQ);
                if !is_arrow {
                    angle -= 1;
                }
            }
            K::COMMA if angle == 1 && paren == 0 && brack == 0 && curly == 0 => {
                expect_param_name = true;
            }
            K::CONST_KW if angle == 1 && paren == 0 && brack == 0 && curly == 0 => {}
            K::IDENT if angle == 1 && paren == 0 && brack == 0 && curly == 0 && expect_param_name => {
                if let Some(slot) = find_binding_slot(bindings, lexed.text(i)) {
                    mask |= 1u8 << slot;
                }
                expect_param_name = false;
            }
            _ if angle == 1 && paren == 0 && brack == 0 && curly == 0 => {
                expect_param_name = false;
            }
            _ => {}
        }
        i += 1;
    }
    mask
}

/// Scans a `let <pat> [: Ty] = ...;` pattern starting right after `let` and returns the bitmask of
/// `bindings` bound as local variables in the pattern (never matching type annotations after `:`,
/// struct/enum paths before `{`/`(`/`:`, or field names before `:`).
fn scan_let_pattern_shadow_mask(
    lexed: &LexedStr<'_>,
    from: usize,
    bindings: &[(&str, &str)],
) -> u8 {
    let mut mask = 0u8;
    let mut paren = 0u32;
    let mut brack = 0u32;
    let mut curly = 0u32;
    let mut i = from;
    while i < lexed.len() {
        let k = lexed.kind(i);
        if k.is_trivia() {
            i += 1;
            continue;
        }
        match k {
            K::L_PAREN => paren += 1,
            K::R_PAREN => paren = paren.saturating_sub(1),
            K::L_BRACK => brack += 1,
            K::R_BRACK => brack = brack.saturating_sub(1),
            K::L_CURLY => curly += 1,
            K::R_CURLY => curly = curly.saturating_sub(1),
            K::EQ | K::SEMICOLON if paren == 0 && brack == 0 && curly == 0 => break,
            K::COLON if paren == 0 && brack == 0 && curly == 0 => {
                // Single `:` starts the type annotation; `::` is a path separator inside the pattern.
                let is_colon2 = i + 1 < lexed.len() && lexed.kind(i + 1) == K::COLON;
                if !is_colon2 {
                    break;
                }
                i += 2;
                continue;
            }
            K::IDENT => {
                let prev_colon2 = prev_non_trivia(lexed, i).is_some_and(|p| {
                    lexed.kind(p) == K::COLON && p > 0 && lexed.kind(p - 1) == K::COLON
                });
                let next_i = next_non_trivia(lexed, i + 1);
                let next_is_path_or_ctor_or_field = next_i.is_some_and(|n| {
                    matches!(lexed.kind(n), K::L_PAREN | K::L_CURLY)
                        || (lexed.kind(n) == K::COLON
                            && (n + 1 < lexed.len() && lexed.kind(n + 1) == K::COLON
                                || curly > 0))
                });
                if !prev_colon2 && !next_is_path_or_ctor_or_field {
                    if let Some(slot) = find_binding_slot(bindings, lexed.text(i)) {
                        mask |= 1u8 << slot;
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    mask
}

fn slice_token_span<'a>(view: ZirView<'a>, first: usize, last: usize) -> Option<&'a str> {
    if first > last || last >= view.token_ranges.len() {
        return None;
    }
    let lo = usize::try_from(view.token_ranges[first].start).ok()?;
    let hi = usize::try_from(view.token_ranges[last].end).ok()?;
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
    for i in 0..view.item_kind.len() {
        h.update(&[view.item_kind[i]]);
        h.update(&view.item_sig_hash[i]);
        h.update(&view.item_body_hash[i]);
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
    fn substitution_preserves_the_prefix_on_refused_growth() {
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
        }).expect("each allocation failure must roll back without leaks");
        assert!(events >= 2);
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
    fn expands_inline_type_list_into_three_distinct_validated_impls() {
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
                lower_file(src.as_bytes(), Edition::Edition2024, ext).expect("lower file"),
                alloc,
            );
            let blocks = guard(extract_item_comptime_for_blocks(file.view()), alloc);
            assert_eq!(blocks.len(), 1);
            assert_eq!(blocks.as_slice()[0].binding_text, "T");
            assert_eq!(blocks.as_slice()[0].iter_target, "[u8, u16, bool]");

            let expanded = guard(
                expand_item_comptime_for_to_slab(blocks[0], Edition::Edition2024, ext)
                    .expect("expand inline list"),
                alloc,
            );
            let view = expanded.slab.view();
            view.validate().expect("valid expanded ZIR");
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
                lower_file(shifted_src.as_bytes(), Edition::Edition2024, ext).expect("lower shifted"),
                alloc,
            );
            let shifted_blocks = guard(extract_item_comptime_for_blocks(shifted_file.view()), alloc);
            let shifted_expanded = guard(
                expand_item_comptime_for_to_slab(shifted_blocks[0], Edition::Edition2024, ext)
                    .expect("expand shifted"),
                alloc,
            );
            assert_eq!(expanded.digest, shifted_expanded.digest);
            assert_eq!(view.item_sig_hash, shifted_expanded.slab.view().item_sig_hash);
        }
    }

    #[test]
    fn expands_prim_types_to_all_17_primitive_impls_and_refuses_invalid_lists() {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = r#"
            comptime for T in PRIM_TYPES {
                impl OwnedMarker for T {}
            }
        "#;

        with alloc = alloc {
            let file = guard(
                lower_file(src.as_bytes(), Edition::Edition2024, ext).expect("lower prims"),
                alloc,
            );
            let blocks = guard(extract_item_comptime_for_blocks(file.view()), alloc);
            assert_eq!(blocks.len(), 1);
            let expanded = guard(
                expand_item_comptime_for_to_slab(blocks[0], Edition::Edition2024, ext)
                    .expect("expand PRIM_TYPES"),
                alloc,
            );
            let view = expanded.slab.view();
            view.validate().expect("valid 17-impl ZIR");
            assert_eq!(expanded.expanded_item_count, 17);
            assert_eq!(view.item_kind.len(), 17);

            for (i, &expected_ty) in PRIM_TYPE_NAMES.iter().enumerate() {
                assert_eq!(view.item_kind[i], ItemKind::Impl as u8);
                assert_eq!(
                    extract_impl_receiver_name(view, ItemIdx(u32::try_from(i).unwrap())),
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
    }

    #[test]
    fn trailing_line_comments_cannot_hide_the_item_after_an_expansion() {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        with alloc = alloc {
            for src in [
                "comptime for T in [u8] { fn f() {} // comment\n } fn next() {}",
                "#[inline] comptime for T in [u8] { fn f() {} // comment\n } fn next() {}",
                "comptime for U in [u16] { comptime for T in [u8] { fn f() {} // comment\n } fn next() {} }",
                "comptime for U in [u16] { #[inline] comptime for T in [u8] { fn f() {} // comment\n } fn next() {} }",
            ] {
                let ExpandedFileItemFors::Expanded(boxed) =
                    expand_file_item_comptime_fors(src, Edition::Edition2024, ext).expect("expand file")
                else {
                    panic!("expected expansion for {src}");
                };
                let payload = guard(boxed.into_inner(), alloc);
                let view = payload.slab.view();
                assert_eq!(count_top_level_items(view), 2, "{src}");
                assert_eq!(view.item_kind[1], ItemKind::Fn as u8, "{src}");
                assert_eq!(view.item_name_text(1), "next", "{src}");
            }
        }
    }

    #[test]
    fn expands_multi_item_nested_tuple_pair_and_associated_consts() {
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
            let ExpandedFileItemFors::Expanded(boxed) =
                expand_file_item_comptime_fors(src, Edition::Edition2024, ext)
                    .expect("expand rich file")
            else {
                panic!("expected Expanded outcome");
            };
            let payload = guard(boxed.into_inner(), alloc);
            payload.slab.view().validate().expect("valid rich ZIR");
            assert_eq!(payload.expanded_block_count, 3);
            // Counts strictly expanded items: 2*2 (Marker + IntMeta) + 2 (SignedTwin) + 2*2 (Pair) = 10.
            assert_eq!(payload.expanded_item_count, 10);
            assert!(payload.source.as_str().contains("const BITS: u32 = u8::BITS;"));
            assert!(payload.source.as_str().contains("const MAX_VAL: u16 = u16::MAX;"));
            assert!(payload.source.as_str().contains("type Twin = i8;"));
            assert!(payload.source.as_str().contains("type Twin = i16;"));
            assert!(payload.source.as_str().contains("impl Pair<i16> for u16 {}"));
        }
    }

    #[test]
    fn hygienic_substitution_preserves_substrings_fields_locals_and_nested_shadows() {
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
            let ExpandedFileItemFors::Expanded(boxed) =
                expand_file_item_comptime_fors(src, Edition::Edition2024, ext)
                    .expect("expand hygienic impls")
            else {
                panic!("expected Expanded");
            };
            let payload = guard(boxed.into_inner(), alloc);
            payload.slab.view().validate().expect("valid hygienic ZIR");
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
    }
}
