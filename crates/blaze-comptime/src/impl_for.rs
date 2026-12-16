//! Checked identifier interpolation and `comptime for f in T::FIELDS { ... }` expansion for
//! `impl` blocks (Rule 30: single canonical home shared across `blaze-zir`, `blaze-typeck`,
//! and `bstd::reflect`).
//!
//! Validates every interpolated identifier (`{f.name}`, `set_{f.name}`, `with_{f.name}_opt`,
//! `get_{f.snake}`, ...) against Rust's identifier rules via [`crate::types::validate_ident`] and
//! rejects any colliding generated or pre-existing associated item name with a typed diagnostic
//! naming both the field and the colliding item.

#![blaze::sans_io]

use core::fmt;

use blaze_blake3::Hasher;
use blaze_own::cap::{BTreeMap, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, TextHead};

use crate::types::{
    ComptimeType, ComptimeTypeArena, FieldVis, IdentError, TextSpan, TypeKey, strip_raw_ident,
    validate_ident,
};

/// Domain separator for [`ExpandedAssocList::digest`].
pub const IMPL_FOR_EXPANSION_DOMAIN: &str = "blaze.comptime.impl_for_expansion.v2";

/// Maximum number of associated items produced by a single `comptime for` expansion (Rule 18).
pub const MAX_EXPANDED_ITEMS: usize = 4096;

/// Maximum number of interpolation segments in one identifier template (Rule 18).
pub const MAX_TEMPLATE_SEGMENTS: usize = 16;

/// Which field metadata property an interpolation placeholder `{f.<prop>}` reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum FieldInterpProp {
    /// Exact declared field name (`{f.name}`).
    Name = 0,
    /// ASCII-lowercased field name (`{f.lower}`).
    Lower = 1,
    /// `snake_case` field name (`{f.snake}`).
    Snake = 2,
    /// `SCREAMING_SNAKE_CASE` field name (`{f.upper}`).
    Upper = 3,
    /// Decimal field declaration index (`{f.index}`).
    Index = 4,
}

impl FieldInterpProp {
    /// Parses a property name after `<var>.` inside `{...}`.
    pub fn from_prop_str(prop: &str) -> Option<Self> {
        match prop {
            "name" => Some(Self::Name),
            "lower" => Some(Self::Lower),
            "snake" => Some(Self::Snake),
            "upper" | "screaming" => Some(Self::Upper),
            "index" => Some(Self::Index),
            _ => None,
        }
    }
}

/// One segment of a parsed identifier template (`set_{f.name}_opt` -> `[Literal("set_"),
/// FieldProp(Name), Literal("_opt")]`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IdentSegment<'a> {
    Literal(&'a str),
    FieldProp(FieldInterpProp),
}

/// Associated item kind generated inside `comptime for f in T::FIELDS { ... }`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum AssocItemKind {
    Fn = 0,
    Const = 1,
    Type = 2,
}

impl AssocItemKind {
    /// Returns `true` when both kinds share the same Rust item namespace (value namespace:
    /// `Fn` and `Const`; type namespace: `Type`).
    #[inline]
    pub const fn shares_namespace(self, other: Self) -> bool {
        matches!(
            (self, other),
            (Self::Fn | Self::Const, Self::Fn | Self::Const) | (Self::Type, Self::Type)
        )
    }
}

/// One pre-existing explicit associated item in the enclosing `impl` block, checked for
/// namespace-aware collisions against generated `comptime for` items.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ExistingAssocItem<'a> {
    pub kind: AssocItemKind,
    pub name: &'a str,
}

/// Signature template of one associated item inside a `comptime for` block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AssocItemTemplate<'a> {
    pub kind: AssocItemKind,
    pub vis: FieldVis,
    /// Raw name template (e.g. `"{f.name}"`, `"set_{f.name}"`, `"with_{f.name}"`).
    pub name_template: &'a str,
    /// Optional raw body/signature snippet preserved item-relatively for downstream lowering.
    pub body_snippet: &'a str,
}

/// Typed diagnostic emitted when a `comptime for` `impl` block fails identifier validation or
/// expansion.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ImplForError {
    /// Identifier template was empty.
    EmptyTemplate,
    /// Opening `{` had no matching closing `}`.
    UnclosedInterpolation { byte_offset: usize },
    /// Stray closing `}` outside an interpolation placeholder.
    UnmatchedCloseBrace { byte_offset: usize },
    /// Placeholder did not match `<loop_var>.<name|lower|snake|upper|index>`.
    UnsupportedInterpolation { expr: TextHead<64> },
    /// Template exceeded [`MAX_TEMPLATE_SEGMENTS`].
    TooManyTemplateSegments { max: usize },
    /// Target type has no reflected fields (`T::FIELDS`).
    TargetNotAStruct { ty: ComptimeType },
    /// Interpolated identifier failed Rust identifier rules.
    InvalidGeneratedIdent {
        field_name: TextHead<64>,
        field_index: usize,
        generated: TextHead<64>,
        reason: IdentError,
    },
    /// Two expanded associated items produced the exact same identifier.
    CollidingMethodName {
        method_name: TextHead<64>,
        first_field: TextHead<64>,
        second_field: TextHead<64>,
    },
    /// An expanded associated item collided with an explicit item already on the `impl` block.
    CollidingExistingMethod {
        method_name: TextHead<64>,
        field_name: TextHead<64>,
    },
    /// Expansion exceeded [`MAX_EXPANDED_ITEMS`].
    TooManyExpandedItems { count: usize, max: usize },
    /// Explicit allocator refused growth.
    AllocFailed,
}

impl From<AllocFailure> for ImplForError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

impl fmt::Display for ImplForError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyTemplate => f.write_str("interpolated identifier template cannot be empty"),
            Self::UnclosedInterpolation { byte_offset } => {
                write!(f, "unclosed `{{` in identifier template at byte {byte_offset}")
            }
            Self::UnmatchedCloseBrace { byte_offset } => {
                write!(f, "unmatched `}}` in identifier template at byte {byte_offset}")
            }
            Self::UnsupportedInterpolation { expr } => {
                write!(f, "unsupported identifier interpolation `{{{}}}`", expr.kept())
            }
            Self::TooManyTemplateSegments { max } => {
                write!(f, "identifier template exceeds maximum of {max} segments")
            }
            Self::TargetNotAStruct { ty } => {
                write!(f, "comptime `for` target type handle {} has no reflected fields", ty.0)
            }
            Self::InvalidGeneratedIdent { field_name, field_index, generated, reason } => write!(
                f,
                "invalid identifier `{}` generated for field `{}` (index {field_index}): {reason}",
                generated.kept(),
                field_name.kept()
            ),
            Self::CollidingMethodName { method_name, first_field, second_field } => write!(
                f,
                "colliding generated associated item `{}` from fields `{}` and `{}`",
                method_name.kept(),
                first_field.kept(),
                second_field.kept()
            ),
            Self::CollidingExistingMethod { method_name, field_name } => write!(
                f,
                "generated associated item `{}` for field `{}` collides with an existing item in the same `impl` block",
                method_name.kept(),
                field_name.kept()
            ),
            Self::TooManyExpandedItems { count, max } => {
                write!(f, "`comptime for` expansion produced {count} items (limit is {max})")
            }
            Self::AllocFailed => {
                f.write_str("allocator refused growth during `comptime for` expansion")
            }
        }
    }
}

/// Parses an identifier template (e.g. `"{f.name}"`, `"set_{f.name}"`, `"with_{f.name}_opt"`)
/// into a bounded inline segment array without allocating.
pub fn parse_ident_template<'a>(
    template: &'a str,
    loop_var: &str,
) -> Result<([IdentSegment<'a>; MAX_TEMPLATE_SEGMENTS], usize), ImplForError> {
    if template.is_empty() {
        return Err(ImplForError::EmptyTemplate);
    }
    let mut out = [IdentSegment::Literal(""); MAX_TEMPLATE_SEGMENTS];
    let mut count = 0usize;
    let bytes = template.as_bytes();
    let mut i = 0usize;
    let mut lit_start = 0usize;

    while i < bytes.len() {
        match bytes[i] {
            b'{' => {
                if i > lit_start {
                    if count >= MAX_TEMPLATE_SEGMENTS {
                        return Err(ImplForError::TooManyTemplateSegments {
                            max: MAX_TEMPLATE_SEGMENTS,
                        });
                    }
                    out[count] = IdentSegment::Literal(&template[lit_start..i]);
                    count += 1;
                }
                let open_at = i;
                i += 1;
                let expr_start = i;
                while i < bytes.len() && bytes[i] != b'}' {
                    if bytes[i] == b'{' {
                        return Err(ImplForError::UnclosedInterpolation { byte_offset: open_at });
                    }
                    i += 1;
                }
                if i >= bytes.len() {
                    return Err(ImplForError::UnclosedInterpolation { byte_offset: open_at });
                }
                let raw_expr = template[expr_start..i].trim();
                let Some((var, prop)) = raw_expr.split_once('.') else {
                    return Err(ImplForError::UnsupportedInterpolation {
                        expr: TextHead::of(raw_expr),
                    });
                };
                if var.trim() != loop_var {
                    return Err(ImplForError::UnsupportedInterpolation {
                        expr: TextHead::of(raw_expr),
                    });
                }
                let Some(field_prop) = FieldInterpProp::from_prop_str(prop.trim()) else {
                    return Err(ImplForError::UnsupportedInterpolation {
                        expr: TextHead::of(raw_expr),
                    });
                };
                if count >= MAX_TEMPLATE_SEGMENTS {
                    return Err(ImplForError::TooManyTemplateSegments {
                        max: MAX_TEMPLATE_SEGMENTS,
                    });
                }
                out[count] = IdentSegment::FieldProp(field_prop);
                count += 1;
                i += 1;
                lit_start = i;
            }
            b'}' => {
                return Err(ImplForError::UnmatchedCloseBrace { byte_offset: i });
            }
            _ => {
                i += 1;
            }
        }
    }

    if lit_start < bytes.len() {
        if count >= MAX_TEMPLATE_SEGMENTS {
            return Err(ImplForError::TooManyTemplateSegments { max: MAX_TEMPLATE_SEGMENTS });
        }
        out[count] = IdentSegment::Literal(&template[lit_start..]);
        count += 1;
    }

    Ok((out, count))
}

/// Evaluates a parsed identifier template for one concrete field `(field_name, field_index)` into
/// `out_bytes` and validates the resulting identifier with [`validate_ident`].
pub fn interpolate_and_validate_ident(
    segments: &[IdentSegment<'_>],
    field_name: &str,
    field_index: usize,
    out_bytes: &mut CapVec<u8>,
) -> Result<TextSpan, ImplForError> using alloc: Alloc<'_> {
    let start = out_bytes.len();
    let result = append_ident(segments, field_name, field_index, out_bytes);
    if result.is_err() {
        out_bytes.truncate(start);
    }
    result
}

fn append_ident(
    segments: &[IdentSegment<'_>],
    field_name: &str,
    field_index: usize,
    out_bytes: &mut CapVec<u8>,
) -> Result<TextSpan, ImplForError> using alloc: Alloc<'_> {
    if segments.len() > MAX_TEMPLATE_SEGMENTS {
        return Err(ImplForError::TooManyTemplateSegments { max: MAX_TEMPLATE_SEGMENTS });
    }
    let start = out_bytes.len();
    let raw_name = strip_raw_ident(field_name);
    for &seg in segments {
        match seg {
            IdentSegment::Literal(lit) => {
                out_bytes.try_extend_from_slice(lit.as_bytes())?;
            }
            IdentSegment::FieldProp(FieldInterpProp::Name) => {
                out_bytes.try_extend_from_slice(raw_name.as_bytes())?;
            }
            IdentSegment::FieldProp(FieldInterpProp::Lower) => {
                push_ascii_lower(raw_name, out_bytes)?;
            }
            IdentSegment::FieldProp(FieldInterpProp::Snake) => {
                push_separated_case(raw_name, b'_', false, out_bytes)?;
            }
            IdentSegment::FieldProp(FieldInterpProp::Upper) => {
                push_separated_case(raw_name, b'_', true, out_bytes)?;
            }
            IdentSegment::FieldProp(FieldInterpProp::Index) => {
                push_usize_decimal(field_index, out_bytes)?;
            }
        }
    }
    let end = out_bytes.len();
    let generated = core::str::from_utf8(&out_bytes.as_slice()[start..end])
        .expect("identifier interpolation preserves UTF-8");
    if let Err(reason) = validate_ident(generated) {
        let bad = TextHead::of(generated);
        return Err(ImplForError::InvalidGeneratedIdent {
            field_name: TextHead::of(field_name),
            field_index,
            generated: bad,
            reason,
        });
    }
    let start_u32 = u32::try_from(start).map_err(|_| ImplForError::AllocFailed)?;
    let len_u32 = u32::try_from(end - start).map_err(|_| ImplForError::AllocFailed)?;
    Ok(TextSpan { start: start_u32, len: len_u32 })
}

/// One typed associated item emitted by `comptime for f in T::FIELDS { ... }`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ExpandedAssocItem {
    pub kind: AssocItemKind,
    pub vis: FieldVis,
    /// Validated generated identifier in [`ExpandedAssocList::text`].
    pub name: TextSpan,
    /// Source field name that generated this item.
    pub source_field_name: TextSpan,
    /// Zero-based index of the source field in `T::FIELDS`.
    pub source_field_index: u32,
    /// Type handle of the source field (`f.ty`).
    pub source_field_ty: ComptimeType,
    /// Deterministic content key of the source field type (`f.ty`).
    pub source_field_ty_key: TypeKey,
    /// Preserved body/signature template snippet in [`ExpandedAssocList::text`].
    pub body_snippet: TextSpan,
}

type NameSlot = (bool, [u8; 32], usize);

/// Deterministic flat expansion output of a `comptime for` block inside an `impl` block
/// (zero stored allocators; Rule 11).
///
/// Keep the allocation region alive through the last access. Use the same allocator
/// for every append and for `drop_with`, including after a failed append.
#[blaze::linear]
pub struct ExpandedAssocList {
    items: CapVec<ExpandedAssocItem>,
    body_keys: CapVec<[u8; 32]>,
    text: CapVec<u8>,
    names: BTreeMap<NameSlot, usize>,
    digest: [u8; 32],
}

impl ExpandedAssocList {
    /// Creates an empty list with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            items: CapVec::new(),
            body_keys: CapVec::new(),
            text: CapVec::new(),
            names: BTreeMap::new(),
            digest: [0u8; 32],
        }
    }

    // Probe only on an actual BLAKE3 collision. Reverse-order rollback keeps slots dense.
    fn name_slot(&self, kind: AssocItemKind, name: &str) -> (NameSlot, Option<usize>) {
        let mut slot = (kind == AssocItemKind::Type, blaze_blake3::hash(name.as_bytes()), 0);
        while let Some(&index) = self.names.get(&slot) {
            if strip_raw_ident(self.item_name(&self.items()[index])) == name {
                return (slot, Some(index));
            }
            slot.2 += 1;
        }
        (slot, None)
    }

    /// Expanded associated items in deterministic source-field × template order.
    #[inline]
    pub fn items(&self) -> &[ExpandedAssocItem] {
        self.items.as_slice()
    }

    /// Number of expanded associated items.
    #[inline]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// Returns `true` when zero items were expanded.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Deterministic 32-byte BLAKE3 digest over all expanded items (names, kinds, visibilities,
    /// and field type keys).
    #[inline]
    pub const fn digest(&self) -> [u8; 32] {
        self.digest
    }

    /// Borrows a UTF-8 string stored at `span`.
    #[inline]
    pub fn str_at(&self, span: TextSpan) -> &str {
        let lo = span.start as usize;
        let hi = lo.saturating_add(span.len as usize);
        match self.text.as_slice().get(lo..hi) {
            Some(bytes) => core::str::from_utf8(bytes).unwrap_or(""),
            None => "",
        }
    }

    /// Borrows the validated identifier of expanded item `item`.
    #[inline]
    pub fn item_name(&self, item: &ExpandedAssocItem) -> &str {
        self.str_at(item.name)
    }

    /// Borrows the source field name that produced `item`.
    #[inline]
    pub fn source_field_name(&self, item: &ExpandedAssocItem) -> &str {
        self.str_at(item.source_field_name)
    }
}

impl Default for ExpandedAssocList {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for ExpandedAssocList {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExpandedAssocList")
            .field("len", &self.items.len())
            .field("digest_prefix", &&self.digest[..4])
            .finish()
    }
}

impl DropWith<Alloc<'_>> for ExpandedAssocList {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { names, body_keys, items, text, .. } = self;
        ((names, body_keys), (items, text)).drop_with(alloc);
    }
}

/// Expands `comptime for <loop_var> in <target>::FIELDS { <templates> }`, validating every
/// generated identifier and rejecting namespace-colliding names both among generated items and
/// against `existing_items` already declared in the enclosing `impl` block.
pub fn expand_impl_for(
    arena: &ComptimeTypeArena,
    target: ComptimeType,
    loop_var: &str,
    templates: &[AssocItemTemplate<'_>],
    existing_items: &[ExistingAssocItem<'_>],
) -> Result<ExpandedAssocList, ImplForError> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(
        ExpandedAssocList::new(),
        move |list: ExpandedAssocList| list.drop_with(alloc),
    );
    expand_impl_for_into(arena, target, loop_var, templates, existing_items, &mut out)?;
    Ok(LinearGuard::dismiss(out))
}

/// Appends the expansion of one `comptime for <loop_var> in <target>::FIELDS { <templates> }`
/// block into `out`, checking collisions against `existing_items` AND all items already
/// accumulated in `out` (enabling multi-loop `impl` expansion with cross-loop collision checks).
pub fn expand_impl_for_into(
    arena: &ComptimeTypeArena,
    target: ComptimeType,
    loop_var: &str,
    templates: &[AssocItemTemplate<'_>],
    existing_items: &[ExistingAssocItem<'_>],
    out: &mut ExpandedAssocList,
) -> Result<(), ImplForError> using alloc: Alloc<'_> {
    let start = out.len();
    let text_start = out.text.len();
    if let Err(err) = append_block(arena, target, loop_var, templates, existing_items, out) {
        for i in (start..out.len()).rev() {
            let item = &out.items()[i];
            let (slot, _) = out.name_slot(item.kind, strip_raw_ident(out.item_name(item)));
            let removed = out.names.remove(&slot);
            debug_assert_eq!(removed, Some(i));
        }
        out.items.truncate(start);
        out.body_keys.truncate(start);
        out.text.truncate(text_start);
        return Err(err);
    }
    out.extend_digest(start);
    Ok(())
}

fn append_block(
    arena: &ComptimeTypeArena,
    target: ComptimeType,
    loop_var: &str,
    templates: &[AssocItemTemplate<'_>],
    existing_items: &[ExistingAssocItem<'_>],
    out: &mut ExpandedAssocList,
) -> Result<(), ImplForError> using alloc: Alloc<'_> {
    let Some(fields) = arena.fields_of(target) else {
        return Err(ImplForError::TargetNotAStruct { ty: target });
    };

    let added = fields.len().saturating_mul(templates.len());
    let total = out.items.len().saturating_add(added);
    if total > MAX_EXPANDED_ITEMS {
        return Err(ImplForError::TooManyExpandedItems { count: total, max: MAX_EXPANDED_ITEMS });
    }

    if added == 0 {
        for tmpl in templates {
            parse_ident_template(tmpl.name_template, loop_var)?;
        }
        return Ok(());
    }
    let mut explicit = LinearGuard::new(
        CapVec::<(bool, &str)>::new(),
        move |v: CapVec<(bool, &str)>| with alloc = alloc { v.free() },
    );
    for item in existing_items {
        explicit.try_push((item.kind == AssocItemKind::Type, strip_raw_ident(item.name)))
            .map_err(|_| ImplForError::AllocFailed)?;
    }
    explicit.as_mut_slice().sort_unstable();
    out.items.try_reserve(added)?;
    out.body_keys.try_reserve(added)?;
    // Store each template body once, even when thousands of fields share it.
    type Parsed<'a> = ([IdentSegment<'a>; MAX_TEMPLATE_SEGMENTS], usize, TextSpan, [u8; 32]);
    let mut parsed_templates = LinearGuard::new(
        CapVec::<Parsed<'_>>::new(),
        move |v: CapVec<Parsed<'_>>| {
            with alloc = alloc { v.free() }
        },
    );
    for tmpl in templates {
        let (segments, len) = parse_ident_template(tmpl.name_template, loop_var)?;
        let body = TextSpan {
            start: u32::try_from(out.text.len()).map_err(|_| ImplForError::AllocFailed)?,
            len: u32::try_from(tmpl.body_snippet.len()).map_err(|_| ImplForError::AllocFailed)?,
        };
        out.text.try_extend_from_slice(tmpl.body_snippet.as_bytes())?;
        let body_key = blaze_blake3::hash(tmpl.body_snippet.as_bytes());
        parsed_templates.try_push((segments, len, body, body_key))
            .map_err(|_| ImplForError::AllocFailed)?;
    }

    for (field_idx, field) in fields.iter().enumerate() {
        let field_name = arena.str_at(field.name);
        let field_name_start =
            u32::try_from(out.text.len()).map_err(|_| ImplForError::AllocFailed)?;
        let field_name_len =
            u32::try_from(field_name.len()).map_err(|_| ImplForError::AllocFailed)?;
        out.text.try_extend_from_slice(field_name.as_bytes())?;
        let source_field_name = TextSpan { start: field_name_start, len: field_name_len };

        for (tmpl_idx, tmpl) in templates.iter().enumerate() {
            let (segs, seg_len, body, body_key) = &parsed_templates.as_slice()[tmpl_idx];
            let name_span = interpolate_and_validate_ident(
                &segs[..*seg_len],
                field_name,
                field_idx,
                &mut out.text,
            )?;
            let generated_name = out.str_at(name_span);
            let norm_gen = strip_raw_ident(generated_name);

            let key = (tmpl.kind == AssocItemKind::Type, norm_gen);
            if explicit.as_slice().binary_search(&key).is_ok() {
                return Err(ImplForError::CollidingExistingMethod {
                    method_name: TextHead::of(generated_name),
                    field_name: TextHead::of(field_name),
                });
            }
            let (slot, previous) = out.name_slot(tmpl.kind, norm_gen);
            if let Some(index) = previous {
                return Err(ImplForError::CollidingMethodName {
                    method_name: TextHead::of(generated_name),
                    first_field: TextHead::of(out.source_field_name(&out.items()[index])),
                    second_field: TextHead::of(field_name),
                });
            }

            let item = ExpandedAssocItem {
                kind: tmpl.kind,
                vis: tmpl.vis,
                name: name_span,
                source_field_name,
                source_field_index: u32::try_from(field_idx).map_err(|_| ImplForError::AllocFailed)?,
                source_field_ty: field.ty,
                source_field_ty_key: field.ty_key,
                body_snippet: *body,
            };
            let index = out.len();
            let old = out.names.try_insert(slot, index).map_err(|_| ImplForError::AllocFailed)?;
            debug_assert_eq!(old, None);
            // All slots were reserved before the first insertion.
            out.items.push(item);
            out.body_keys.push(*body_key);
        }
    }

    Ok(())
}

impl ExpandedAssocList {
    // Chain self-delimiting item records so appending a block never rehashes earlier blocks.
    fn extend_digest(&mut self, start: usize) {
        let mut digest = self.digest;
        for index in start..self.len() {
            let item = &self.items()[index];
            let mut hasher = Hasher::new_derive_key(IMPL_FOR_EXPANSION_DOMAIN);
            hasher.update(&digest);
            hasher.update(&[item.kind as u8, item.vis as u8]);
            hasher.update(&item.source_field_index.to_le_bytes());
            hasher.update(&item.source_field_ty_key.0);
            hasher.update(&self.body_keys.as_slice()[index]);
            for span in [item.name, item.source_field_name] {
                hasher.update(&span.len.to_le_bytes());
                hasher.update(self.str_at(span).as_bytes());
            }
            digest = hasher.finalize();
        }
        self.digest = digest;
    }
}

/// Rebuilds the same digest maintained incrementally by each successful append.
pub fn recompute_expansion_digest(out: &mut ExpandedAssocList) {
    out.digest = [0u8; 32];
    out.extend_digest(0);
}

fn push_ascii_lower(s: &str, out: &mut CapVec<u8>) -> Result<(), AllocFailure>
using alloc: Alloc<'_>
{
    for &b in s.as_bytes() {
        let lower = if b.is_ascii_uppercase() { b + 32 } else { b };
        out.try_push(lower).map_err(|r| r.why)?;
    }
    Ok(())
}

fn push_separated_case(
    s: &str,
    sep: u8,
    upper: bool,
    out: &mut CapVec<u8>,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    let bytes = s.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b.is_ascii_uppercase() {
            if i > 0 {
                let prev = bytes[i - 1];
                let next = bytes.get(i + 1).copied().unwrap_or(0);
                let boundary = prev != b'_'
                    && prev != b'-'
                    && (prev.is_ascii_lowercase()
                        || prev.is_ascii_digit()
                        || prev >= 0x80
                        || (prev.is_ascii_uppercase() && next.is_ascii_lowercase()));
                if boundary {
                    out.try_push(sep).map_err(|r| r.why)?;
                }
            }
            let ch = if upper { b } else { b + 32 };
            out.try_push(ch).map_err(|r| r.why)?;
        } else if b == b'_' {
            out.try_push(sep).map_err(|r| r.why)?;
        } else {
            let ch = if upper && b.is_ascii_lowercase() { b - 32 } else { b };
            out.try_push(ch).map_err(|r| r.why)?;
        }
    }
    Ok(())
}

fn push_usize_decimal(mut n: usize, out: &mut CapVec<u8>) -> Result<(), AllocFailure>
using alloc: Alloc<'_>
{
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    if n == 0 {
        return out.try_extend_from_slice(b"0");
    }
    while n > 0 {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    out.try_extend_from_slice(&buf[i..])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{FieldDesc, PrimType, StructRepr};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn direct_interpolation_enforces_segment_bound_and_rolls_back_invalid_names() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut bytes = CapVec::new();
            bytes.try_extend_from_slice(b"before").unwrap();
            let too_many = [IdentSegment::Literal("a"); MAX_TEMPLATE_SEGMENTS + 1];
            assert!(matches!(
                interpolate_and_validate_ident(&too_many, "x", 0, &mut bytes),
                Err(ImplForError::TooManyTemplateSegments { .. })
            ));
            assert!(interpolate_and_validate_ident(
                &[IdentSegment::Literal("0")], "x", 0, &mut bytes,
            ).is_err());
            assert_eq!(bytes.as_slice(), b"before");
            bytes.free();
        }
    }

    #[test]
    fn append_is_atomic_and_digest_tracks_source_even_for_index_names() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let ty = arena.prim(PrimType::U32).unwrap();
            let a = arena.register_source_struct(
                "A", TypeKey::of_named("A"), StructRepr::Rust,
                &[FieldDesc::pub_field("x", ty), FieldDesc::pub_field("y", ty)],
            ).unwrap();
            let b = arena.register_source_struct(
                "B", TypeKey::of_named("B"), StructRepr::Rust,
                &[FieldDesc::pub_field("y", ty), FieldDesc::pub_field("x", ty)],
            ).unwrap();
            let get = AssocItemTemplate {
                kind: AssocItemKind::Fn,
                vis: FieldVis::Pub,
                name_template: "get_{f.index}",
                body_snippet: "(&self) -> u32 { self.[f] }",
            };
            let mut out = ExpandedAssocList::new();
            expand_impl_for_into(&arena, a, "f", &[get], &[], &mut out).unwrap();
            let original = out.digest();
            assert_ne!(original, [0; 32]);
            assert_eq!(out.items()[0].body_snippet, out.items()[1].body_snippet);
            let reordered = expand_impl_for(&arena, b, "f", &[get], &[]).unwrap();
            assert_ne!(original, reordered.digest());
            let len = out.text.len();
            let set = AssocItemTemplate { name_template: "set_{f.name}", ..get };
            let conflict = AssocItemTemplate {
                kind: AssocItemKind::Const, name_template: "r#get_0", ..get
            };
            assert!(matches!(
                expand_impl_for_into(&arena, b, "f", &[set, conflict], &[], &mut out),
                Err(ImplForError::CollidingMethodName { .. })
            ));
            assert_eq!(out.len(), 2);
            assert_eq!(out.text.len(), len);
            assert_eq!(out.digest(), original);
            expand_impl_for_into(&arena, b, "f", &[set], &[], &mut out).unwrap();
            let appended = out.digest();
            assert_ne!(appended, original);
            recompute_expansion_digest(&mut out);
            assert_eq!(out.digest(), appended);
            reordered.drop_with(alloc);
            out.drop_with(alloc);
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn expands_getters_and_setters_with_checked_ident_interpolation() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let u64_ty = arena.prim(PrimType::U64).unwrap();
            let f32_ty = arena.prim(PrimType::F32).unwrap();
            let user_ty = arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("id", u64_ty),
                        FieldDesc::pub_field("score", f32_ty),
                    ],
                )
                .unwrap();

            let templates = [
                AssocItemTemplate {
                    kind: AssocItemKind::Fn,
                    vis: FieldVis::Pub,
                    name_template: "{f.name}",
                    body_snippet: "(&self) -> &f.ty { &self.[f] }",
                },
                AssocItemTemplate {
                    kind: AssocItemKind::Fn,
                    vis: FieldVis::Pub,
                    name_template: "set_{f.name}",
                    body_snippet: "(&mut self, value: f.ty) { self.[f] = value; }",
                },
            ];

            let existing = [
                ExistingAssocItem { kind: AssocItemKind::Fn, name: "new" },
                // Type namespace item with same name as field `id` must NOT falsely collide with `fn id`.
                ExistingAssocItem { kind: AssocItemKind::Type, name: "id" },
            ];
            let expanded =
                expand_impl_for(&arena, user_ty, "f", &templates, &existing).unwrap();
            assert_eq!(expanded.len(), 4);
            let names: [&str; 4] = [
                expanded.item_name(&expanded.items()[0]),
                expanded.item_name(&expanded.items()[1]),
                expanded.item_name(&expanded.items()[2]),
                expanded.item_name(&expanded.items()[3]),
            ];
            assert_eq!(names, ["id", "set_id", "score", "set_score"]);
            assert_eq!(expanded.items()[0].source_field_ty, u64_ty);
            assert_eq!(expanded.items()[2].source_field_ty, f32_ty);

            // Deterministic digest across repeated identical expansions; editing body changes digest.
            let expanded2 =
                expand_impl_for(&arena, user_ty, "f", &templates, &existing).unwrap();
            assert_eq!(expanded.digest(), expanded2.digest());

            let edited_templates = [
                AssocItemTemplate {
                    kind: AssocItemKind::Fn,
                    vis: FieldVis::Pub,
                    name_template: "{f.name}",
                    body_snippet: "(&self) -> &f.ty { /* edited */ &self.[f] }",
                },
                templates[1],
            ];
            let expanded_edited =
                expand_impl_for(&arena, user_ty, "f", &edited_templates, &existing).unwrap();
            assert_ne!(expanded.digest(), expanded_edited.digest());

            expanded_edited.drop_with(alloc);
            expanded.drop_with(alloc);
            expanded2.drop_with(alloc);
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn rejects_invalid_and_colliding_generated_method_names() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let u32_ty = arena.prim(PrimType::U32).unwrap();
            let s_ty = arena
                .register_source_struct(
                    "Weird",
                    TypeKey::of_named("app::Weird"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("fooBar", u32_ty),
                        FieldDesc::pub_field("foo_bar", u32_ty),
                    ],
                )
                .unwrap();

            // `get_{f.snake}` collides across `fooBar` and `foo_bar`.
            let err = expand_impl_for(
                &arena,
                s_ty,
                "f",
                &[AssocItemTemplate {
                    kind: AssocItemKind::Fn,
                    vis: FieldVis::Pub,
                    name_template: "get_{f.snake}",
                    body_snippet: "(&self) -> u32 { 0 }",
                }],
                &[],
            )
            .unwrap_err();
            assert!(matches!(
                err,
                ImplForError::CollidingMethodName { method_name, first_field, second_field }
                if method_name.kept() == "get_foo_bar"
                    && first_field.kept() == "fooBar"
                    && second_field.kept() == "foo_bar"
            ));

            // Colliding with an existing explicit method `r#fooBar` on the `impl` block.
            let err_existing = expand_impl_for(
                &arena,
                s_ty,
                "f",
                &[AssocItemTemplate {
                    kind: AssocItemKind::Fn,
                    vis: FieldVis::Pub,
                    name_template: "{f.name}",
                    body_snippet: "(&self) -> u32 { 0 }",
                }],
                &[ExistingAssocItem { kind: AssocItemKind::Fn, name: "r#fooBar" }],
            )
            .unwrap_err();
            assert!(matches!(
                err_existing,
                ImplForError::CollidingExistingMethod { method_name, field_name }
                if method_name.kept() == "fooBar" && field_name.kept() == "fooBar"
            ));

            // Starting an identifier with `{f.index}` produces `"0"` -> invalid start char.
            let err_digit = expand_impl_for(
                &arena,
                s_ty,
                "f",
                &[AssocItemTemplate {
                    kind: AssocItemKind::Fn,
                    vis: FieldVis::Pub,
                    name_template: "{f.index}_get",
                    body_snippet: "(&self) -> u32 { 0 }",
                }],
                &[],
            )
            .unwrap_err();
            assert!(matches!(
                err_digit,
                ImplForError::InvalidGeneratedIdent {
                    reason: IdentError::InvalidStart { ch: '0' },
                    ..
                }
            ));

            // Generating a reserved keyword `fn match` from field `r#match` via `{f.name}` is refused.
            let kw_ty = arena
                .register_source_struct(
                    "Kw",
                    TypeKey::of_named("app::Kw"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("r#match", u32_ty)],
                )
                .unwrap();
            let err_kw = expand_impl_for(
                &arena,
                kw_ty,
                "f",
                &[AssocItemTemplate {
                    kind: AssocItemKind::Fn,
                    vis: FieldVis::Pub,
                    name_template: "{f.name}",
                    body_snippet: "(&self) -> u32 { 0 }",
                }],
                &[],
            )
            .unwrap_err();
            assert!(matches!(
                err_kw,
                ImplForError::InvalidGeneratedIdent { reason: IdentError::ReservedKeyword, .. }
            ));

            arena.drop_with(alloc);
        }
    }
}
