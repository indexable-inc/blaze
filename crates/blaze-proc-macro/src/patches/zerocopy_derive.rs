//! Built-in zerocopy 0.8 derives.

use core::fmt::Write as _;

use blaze_expand::{Delim, Raw, TokenKind, TokenStream};

use crate::comptime_patch::{
    AdtKind, Declined, ParsedAdt, RawAttr, bytemuck_repr, find_top_level, is_ident, is_punct,
    parse_adt,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Derive {
    FromBytes,
    IntoBytes,
    Immutable,
    KnownLayout,
    Unaligned,
}

pub(crate) struct ZerocopyPlan<'a> {
    adt: ParsedAdt<'a>,
    derive: Derive,
    patch: u32,
    packed_one: bool,
    needs_padding_check: bool,
    known_layout_repr_c: bool,
}

// A repr(C) tail can be an alias or associated type for a DST, even when it
// looks like a primitive name. The sized implementation needs a syntactic
// proof here because upstream can emit a different, unsized implementation.
fn sized_tail(stream: &TokenStream<'_>, start: usize, end: usize, ty: &str) -> bool {
    let tokens = stream.tokens();
    let Some(token) = tokens.get(start) else { return false };
    match token.kind {
        TokenKind::Punct { char: '&' | '*', .. } => true,
        TokenKind::Ident { raw: Raw::No, .. } => {
            matches!(stream.text_at(start), "fn" | "unsafe" | "extern")
        }
        TokenKind::Open(Delim::Bracket) => stream.close_of(start).map_or(false, |close| {
            close + 1 == end && find_top_level(stream, start + 1, close, &[';']) < close
        }),
        TokenKind::Open(Delim::Paren) => stream.close_of(start) == Some(start + 1) && end == start + 2,
        TokenKind::Punct { char: ':', .. } => ty.strip_prefix("::core::primitive::").map_or(false, |primitive| {
            matches!(primitive, "bool" | "char" | "f32" | "f64" | "i8" | "i16" | "i32"
                | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize")
        }),
        TokenKind::Punct { .. } | TokenKind::Ident { raw: Raw::Yes, .. }
        | TokenKind::Open(Delim::Brace | Delim::Invisible) | TokenKind::Close(_)
        | TokenKind::Literal { .. } => false,
    }
}

pub(crate) fn plan_zerocopy<'a>(
    stream: &TokenStream<'a>,
    macro_name: &str,
    version: Option<&str>,
) -> Result<ZerocopyPlan<'a>, Declined> {
    let derive = match macro_name {
        "FromBytes" => Derive::FromBytes,
        "IntoBytes" => Derive::IntoBytes,
        "Immutable" => Derive::Immutable,
        "KnownLayout" => Derive::KnownLayout,
        "Unaligned" => Derive::Unaligned,
        _ => return Err(Declined::NotPatched),
    };
    // The derive crate and library are pinned to each other. These are hidden trait APIs
    // and zerocopy reserves the right to change even their safety requirements.
    let Some((0, 8, patch @ 0..=66)) = super::parse_version(version.unwrap_or("0.8.66")) else {
        return Err(Declined::NotPatched);
    };
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    adt.check_attributes()?;
    let unsupported = |attrs: &[RawAttr]| attrs.iter().any(|attr| attr.path == "zerocopy");
    if unsupported(&adt.attrs)
        || adt.variants.iter().any(|variant| {
            unsupported(&variant.attrs) || variant.fields.iter().any(|field| unsupported(&field.attrs))
        })
    {
        return Err(Declined::Attribute);
    }
    if adt.variants.iter().flat_map(|variant| variant.fields.iter()).any(|field| {
        (field.ty_range.0..field.ty_range.1).any(|at| {
            is_ident(stream, at, "Self") || is_punct(stream, at, '!') || is_punct(stream, at, '#')
        })
    }) {
        return Err(Declined::FieldType);
    }
    if derive != Derive::Immutable && adt.kind != AdtKind::Struct {
        return Err(Declined::Shape);
    }
    let generic = !adt.generics.is_empty();
    let mut packed_one = false;
    let mut needs_padding_check = false;
    let known_layout_repr_c = if derive == Derive::KnownLayout {
        let repr = bytemuck_repr(&adt.attrs).ok_or(Declined::Attribute)?;
        if let Some(field) = adt.variants.first().ok_or(Declined::Shape)?.fields.last().filter(|_| repr.c) {
            let (start, end) = field.ty_range;
            if !sized_tail(stream, start, end, &field.ty) {
                return Err(Declined::Shape);
            }
        }
        repr.c
    } else {
        false
    };
    if matches!(derive, Derive::IntoBytes | Derive::Unaligned) {
        let repr = bytemuck_repr(&adt.attrs).ok_or(Declined::Attribute)?;
        packed_one = repr.packed == Some(1);
        if !(repr.c || repr.transparent || packed_one) || repr.packed.map_or(false, |n| n > 1)
            || (derive == Derive::Unaligned && repr.align.map_or(false, |n| n > 1))
        {
            return Err(Declined::Attribute);
        }
        needs_padding_check = derive == Derive::IntoBytes && !repr.transparent && !packed_one
            && (adt.variants.first().ok_or(Declined::Shape)?.fields.len() > 1 || repr.align.map_or(false, |n| n > 1));
    }
    if matches!(derive, Derive::KnownLayout | Derive::IntoBytes | Derive::FromBytes) && generic {
        // IntoBytes needs an unconditional padding assertion. Generic FromBytes
        // also needs per-field validators for its broader TryFromBytes impl.
        return Err(Declined::Generics);
    }
    if let Some(field) = adt.variants.first().and_then(|variant| variant.fields.last())
        .filter(|_| derive == Derive::KnownLayout || needs_padding_check)
    {
        let (start, end) = field.ty_range;
        let slice = matches!(stream.tokens().get(start).map(|token| token.kind), Some(TokenKind::Open(Delim::Bracket)))
            && stream.close_of(start).map_or(false, |close| {
                close + 1 == end && find_top_level(stream, start + 1, close, &[';']) == close
            });
        if slice || is_ident(stream, start, "dyn") || (start + 1 == end && is_ident(stream, start, "str")) {
            return Err(Declined::Shape);
        }
    }
    Ok(ZerocopyPlan { adt, derive, patch, packed_one, needs_padding_check, known_layout_repr_c })
}

pub(crate) fn emit_zerocopy(plan: &ZerocopyPlan<'_>) -> String {
    let ZerocopyPlan { adt, derive, patch, packed_one, needs_padding_check, known_layout_repr_c } = plan;
    let name = &adt.name;
    let impl_generics = adt.impl_generics(None);
    let type_generics = adt.ty_generics();
    let field_trait = match derive {
        Derive::FromBytes => Some("FromBytes"),
        Derive::IntoBytes => Some("IntoBytes"),
        Derive::Immutable => Some("Immutable"),
        Derive::KnownLayout => None,
        Derive::Unaligned => (!*packed_one).then_some("Unaligned"),
    };
    let fields = || adt.variants.iter().flat_map(|variant| variant.fields.iter());
    let mut bounds = adt.where_predicates.clone();
    if let Some(field_trait) = field_trait {
        for field in fields() {
            bounds.push(format!("{}: ::zerocopy::{field_trait}", field.ty));
        }
    } else if *derive == Derive::KnownLayout {
        bounds.push("Self: ::core::marker::Sized".to_owned());
        if let Some(field) = adt.variants.first().and_then(|v| v.fields.last()).filter(|_| *known_layout_repr_c) {
            bounds.push(format!("{}: ::zerocopy::KnownLayout", field.ty));
        }
    }
    let where_clause = if bounds.is_empty() { String::new() } else { format!(" where {}", bounds.join(", ")) };

    let mut output = String::new();
    if *needs_padding_check {
        let _ = write!(output, "const _: () = ::core::assert!(::core::mem::size_of::<{name}>() == (0usize");
        for field in fields() {
            let _ = write!(output, " + ::core::mem::size_of::<{}>()", field.ty);
        }
        output.push_str("), \"zerocopy: struct has padding\");\n");
    }
    // SAFETY: For the generated unsafe impls the field bounds and layout
    // assertions above establish the invariants required by the zerocopy traits.
    let mut emit_impl = |trait_name: &str, body: &str| {
        let _ = writeln!(
            output,
            "#[automatically_derived] unsafe impl{impl_generics} ::zerocopy::{trait_name} for {name}{type_generics}{where_clause} {{\
                 fn only_derive_is_allowed_to_implement_this_trait() {{}}\
                 {body}\
             }}"
        );
    };
    match derive {
        Derive::FromBytes => {
            let (signature, bounds) = match patch {
                0..=20 => (
                    "fn is_bit_valid<A>(_: ::zerocopy::Maybe<'_, Self, A>)",
                    "where A: ::zerocopy::invariant::Aliasing + ::zerocopy::invariant::AtLeast<::zerocopy::invariant::Shared>",
                ),
                21..=34 => (
                    "fn is_bit_valid<A>(_: ::zerocopy::Maybe<'_, Self, A>)",
                    "where A: ::zerocopy::invariant::Reference",
                ),
                35..=38 => ("fn is_bit_valid(_: ::zerocopy::Maybe<'_, Self>)", ""),
                39..=57 => (
                    "fn is_bit_valid<A>(_: ::zerocopy::Maybe<'_, Self, A>)",
                    "where A: ::zerocopy::invariant::Alignment",
                ),
                _ => (
                    "fn is_safe<A>(_: ::zerocopy::Maybe<'_, Self, A>)",
                    "where A: ::zerocopy::invariant::Alignment",
                ),
            };
            emit_impl(
                "TryFromBytes",
                &format!("#[inline(always)]
                 {signature} -> ::core::primitive::bool {bounds} {{
                     if false {{
                         fn assert_from_bytes<T: ?::core::marker::Sized + ::zerocopy::FromBytes>() {{}}
                         assert_from_bytes::<Self>();
                     }}
                     true
                 }}"),
            );
            emit_impl("FromZeros", "");
            emit_impl("FromBytes", "");
        }
        Derive::KnownLayout => {
            let uninit = if *patch >= 11 {
                "type MaybeUninit = ::core::mem::MaybeUninit<Self>;"
            } else {
                ""
            };
            let ptr = if *patch >= 3 { "*mut Self" } else { "::core::ptr::NonNull<Self>" };
            emit_impl(
                "KnownLayout",
                &format!("type PointerMetadata = ();
                 {uninit}
                 const LAYOUT: ::zerocopy::DstLayout = ::zerocopy::DstLayout::for_type::<Self>();
                 fn raw_from_ptr_len(bytes: ::core::ptr::NonNull<::core::primitive::u8>, _: ()) -> ::core::ptr::NonNull<Self> {{
                     bytes.cast::<Self>()
                 }}
                 fn pointer_to_metadata(_: {ptr}) {{}}"),
            );
        }
        Derive::IntoBytes => emit_impl("IntoBytes", ""),
        Derive::Immutable => emit_impl("Immutable", ""),
        Derive::Unaligned => emit_impl("Unaligned", ""),
    }
    output
}
