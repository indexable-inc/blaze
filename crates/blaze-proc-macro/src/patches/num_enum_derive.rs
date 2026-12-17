//! Built-in num_enum 0.7 derives for primitive-repr enums.

use core::fmt::Write as _;

use blaze_expand::TokenStream;

use crate::comptime_patch::{AdtKind, Declined, FieldsShape, ParsedAdt, bytemuck_repr, parse_adt};

enum Derive {
    Into,
    TryFrom,
    From { default: Option<String> },
}

pub(crate) struct NumEnumPlan<'a> {
    adt: ParsedAdt<'a>,
    repr: &'static str,
    derive: Derive,
}

pub(crate) fn plan_num_enum<'a>(stream: &TokenStream<'a>, macro_name: &str) -> Result<NumEnumPlan<'a>, Declined> {
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    adt.check_attributes()?;
    if adt.kind != AdtKind::Enum || adt.variants.is_empty() {
        return Err(Declined::Shape);
    }
    if !adt.generics.is_empty() {
        return Err(Declined::Generics);
    }
    if adt.attrs.iter().any(|attr| matches!(attr.path.as_str(), "num_enum" | "catch_all" | "default")) {
        return Err(Declined::Attribute);
    }

    let repr = bytemuck_repr(&adt.attrs).and_then(|repr| repr.integer).ok_or(Declined::Attribute)?;
    let mut repr_attrs = adt.attrs.iter().filter(|attr| attr.path == "repr");
    if !repr_attrs.next().map_or(false, |attr| attr.meta_items().map_or(false, |items| items.eq([repr])))
        || repr_attrs.next().is_some()
    {
        return Err(Declined::Attribute);
    }

    let mut default = None;
    for variant in adt.variants.iter() {
        for attr in variant.attrs.iter() {
            let is_default = match attr.path.as_str() {
                "num_enum" if attr.meta_items().map_or(false, |items| items.eq(["default"])) => true,
                "default" if attr.args.is_none() => true,
                "num_enum" | "catch_all" | "default" => return Err(Declined::Attribute),
                _ => false,
            };
            if is_default && default.replace(variant.name.clone()).is_some() {
                return Err(Declined::Attribute);
            }
        }
        if variant.fields.iter().flat_map(|field| field.attrs.iter())
            .any(|attr| matches!(attr.path.as_str(), "num_enum" | "catch_all" | "default"))
        {
            return Err(Declined::Attribute);
        }
    }
    if adt.variants.iter().any(|variant| variant.shape != FieldsShape::Unit) {
        return Err(Declined::Shape);
    }
    let derive = match macro_name {
        "IntoPrimitive" => Derive::Into,
        "TryFromPrimitive" => Derive::TryFrom,
        "FromPrimitive" if default.is_some() || exhaustive(repr, adt.variants.len()) => {
            Derive::From { default }
        }
        "FromPrimitive" => return Err(Declined::Attribute),
        _ => return Err(Declined::NotPatched),
    };
    Ok(NumEnumPlan { adt, repr, derive })
}

fn exhaustive(repr: &str, variants: usize) -> bool {
    match repr {
        "u8" | "i8" => variants == 1 << 8,
        "u16" | "i16" => variants == 1 << 16,
        _ => false,
    }
}

pub(crate) fn emit_num_enum(plan: &NumEnumPlan<'_>) -> String {
    let NumEnumPlan { adt, repr, derive } = plan;
    let name = &adt.name;
    let primitive = format!("::core::primitive::{repr}");
    if matches!(derive, Derive::Into) {
        return format!(
            "#[automatically_derived] impl ::core::convert::From<{name}> for {primitive} {{
                 #[inline] fn from(value: {name}) -> Self {{ value as Self }}
             }}"
        );
    }

    // Rust computes the actual discriminants, including implicit and const-expression values.
    let mut body = String::new();
    for (index, variant) in adt.variants.iter().enumerate() {
        let variant = &variant.name;
        let _ = writeln!(body, "const __V{index}: {primitive} = {name}::{variant} as {primitive};");
    }
    body.push_str("match number {");
    for (index, variant) in adt.variants.iter().enumerate() {
        let variant = &variant.name;
        match derive {
            Derive::TryFrom => {
                let _ = writeln!(body, "__V{index} => ::core::result::Result::Ok(Self::{variant}),");
            }
            Derive::From { .. } | Derive::Into => {
                let _ = writeln!(body, "__V{index} => Self::{variant},");
            }
        }
    }
    // Rust rejects duplicate discriminants, so a full repr needs no wildcard.
    if !exhaustive(repr, adt.variants.len()) {
        match derive {
            Derive::TryFrom => body.push_str(
                "_ => ::core::result::Result::Err(::num_enum::TryFromPrimitiveError::<Self>::new(number)),",
            ),
            Derive::From { default: Some(default) } => {
                let _ = writeln!(body, "_ => Self::{default},");
            }
            Derive::From { default: None } | Derive::Into => {}
        }
    }
    body.push('}');

    let mut output = match derive {
        Derive::TryFrom => format!(
            "#[automatically_derived] impl ::num_enum::TryFromPrimitive for {name} {{
                 type Primitive = {primitive};
                 type Error = ::num_enum::TryFromPrimitiveError<Self>;
                 const NAME: &'static ::core::primitive::str = ::core::stringify!({name});
                 fn try_from_primitive(number: {primitive}) -> ::core::result::Result<Self, <Self as ::num_enum::TryFromPrimitive>::Error> {{
                     {body}
                 }}
             }}
             #[automatically_derived] impl ::core::convert::TryFrom<{primitive}> for {name} {{
                 type Error = ::num_enum::TryFromPrimitiveError<Self>;
                 #[inline] fn try_from(number: {primitive}) -> ::core::result::Result<Self, ::num_enum::TryFromPrimitiveError<Self>> {{
                     <Self as ::num_enum::TryFromPrimitive>::try_from_primitive(number)
                 }}
             }}"
        ),
        Derive::From { .. } | Derive::Into => format!(
            "#[automatically_derived] impl ::num_enum::FromPrimitive for {name} {{
                 type Primitive = {primitive};
                 fn from_primitive(number: {primitive}) -> Self {{ {body} }}
             }}
             #[automatically_derived] impl ::core::convert::From<{primitive}> for {name} {{
                 #[inline] fn from(number: {primitive}) -> Self {{
                     <Self as ::num_enum::FromPrimitive>::from_primitive(number)
                 }}
             }}"
        ),
    };
    let _ = writeln!(output, "#[doc(hidden)] impl ::num_enum::CannotDeriveBothFromPrimitiveAndTryFromPrimitive for {name} {{}}");
    output
}
