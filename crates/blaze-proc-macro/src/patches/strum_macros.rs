//! Built-in Strum derives for enum shapes and attributes checked before emission.

use core::fmt::Write as _;

use blaze_expand::TokenStream;

use crate::comptime_patch::{
    AdtKind, Declined, FieldsShape, MAX_PATCH_BYTES, ParsedAdt, ParsedVariant, RawAttr, RenameRule, parse_adt,
    quote_str, unquote_str,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum StrumMacro {
    AsRefStr,
    IntoStaticStr,
    EnumCount,
    Display,
    EnumString,
    EnumIter,
    VariantNames,
    FromRepr,
}

struct VariantNames<'a> {
    preferred: String,
    serializations: blaze_expand::GuardedVec<'a, String>,
    ascii_case_insensitive: bool,
}

pub(crate) struct StrumPlan<'a> {
    adt: ParsedAdt<'a>,
    which: StrumMacro,
    names: blaze_expand::GuardedVec<'a, VariantNames<'a>>,
    repr: &'static str,
}

fn container_options(attrs: &[RawAttr]) -> Option<(RenameRule, bool)> {
    let mut rule = None;
    let mut ascii_case_insensitive = false;
    for attr in attrs.iter().filter(|attr| attr.path == "strum") {
        for item in attr.meta_items()? {
            if item == "ascii_case_insensitive" && !ascii_case_insensitive {
                ascii_case_insensitive = true;
            } else {
                let (key, value) = item.split_once('=')?;
                if key.trim() != "serialize_all" || rule.is_some() {
                    return None;
                }
                rule = Some(RenameRule::parse(&unquote_str(value)?)?);
            }
        }
    }
    Some((rule.unwrap_or(RenameRule::None), ascii_case_insensitive))
}

fn default_name(name: &str, rule: RenameRule) -> Option<String> {
    if rule == RenameRule::None {
        return Some(name.to_owned());
    }
    if !name.is_ascii() || name.starts_with("r#") {
        return None;
    }
    if matches!(rule, RenameRule::Lower | RenameRule::Upper) {
        return Some(rule.apply(name));
    }
    // Strum's word-based cases use heck. The shared converter agrees on ASCII letters
    // with single interior underscores. Digits and repeated or edge underscores decline.
    if name.starts_with('_')
        || name.ends_with('_')
        || name.contains("__")
        || name.bytes().any(|byte| byte.is_ascii_digit())
    {
        return None;
    }
    if matches!(rule, RenameRule::Camel | RenameRule::Pascal) {
        return Some(rule.apply(&RenameRule::Snake.apply(name)));
    }
    Some(rule.apply(name))
}

fn variant_names<'a>(
    alloc: blaze_own::Alloc<'a>,
    variant: &ParsedVariant<'_>, rule: RenameRule, container_case_insensitive: bool,
) -> Option<VariantNames<'a>> {
    let mut serializations = with alloc = alloc { blaze_expand::GuardedVec::empty() };
    let mut preferred = None;
    let mut ascii_case_insensitive = None;
    for attr in variant.attrs.iter().filter(|attr| attr.path == "strum") {
        for item in attr.meta_items()? {
            let (key, value) = item.split_once('=').map_or((item, None), |(key, value)| {
                (key.trim(), Some(value.trim()))
            });
            match key {
                "serialize" => serializations.push(unquote_str(value?)?),
                "to_string" if preferred.is_none() => preferred = Some(unquote_str(value?)?),
                "ascii_case_insensitive" if ascii_case_insensitive.is_none() => {
                    ascii_case_insensitive = Some(match value {
                        None | Some("true") => true,
                        Some("false") => false,
                        Some(_) => return None,
                    });
                }
                _ => return None,
            }
        }
    }
    if let Some(preferred) = &preferred {
        serializations.push(preferred.clone());
    } else if serializations.is_empty() {
        serializations.push(default_name(&variant.name, rule)?);
    }
    let preferred = preferred.or_else(|| {
        // Strum uses the last string of maximum length when no to_string was supplied.
        serializations.iter().max_by_key(|name| name.len()).cloned()
    })?;
    if serializations.iter().any(|name| name.contains('\0')) {
        return None;
    }
    Some(VariantNames {
        preferred,
        serializations,
        ascii_case_insensitive: ascii_case_insensitive.unwrap_or(container_case_insensitive),
    })
}

fn discriminant_type(attrs: &[RawAttr]) -> Option<&'static str> {
    let mut reprs = attrs.iter().filter(|attr| attr.path == "repr");
    let Some(attr) = reprs.next() else { return Some("usize") };
    if !attr.is_list || reprs.next().is_some() {
        return None;
    }
    // Upstream recognizes a single primitive repr and otherwise defaults to usize.
    const TYPES: &[&str] = &["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize"];
    let arg = attr.args.as_deref()?.trim();
    if arg.strip_suffix(',').map_or(false, |ty| TYPES.contains(&ty.trim())) {
        return Some("usize");
    }
    if matches!(arg, "C" | "Rust") {
        return Some("usize");
    }
    TYPES.iter().copied().find(|ty| *ty == arg)
}

pub(crate) fn plan_strum<'a>(stream: &TokenStream<'a>, macro_name: &str) -> Result<StrumPlan<'a>, Declined> {
    let which = match macro_name {
        "AsRefStr" => StrumMacro::AsRefStr,
        "IntoStaticStr" => StrumMacro::IntoStaticStr,
        "EnumCount" => StrumMacro::EnumCount,
        "Display" => StrumMacro::Display,
        "EnumString" => StrumMacro::EnumString,
        "EnumIter" => StrumMacro::EnumIter,
        "VariantNames" => StrumMacro::VariantNames,
        "FromRepr" => StrumMacro::FromRepr,
        _ => return Err(Declined::NotPatched),
    };
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    if adt.kind != AdtKind::Enum {
        return Err(Declined::Shape);
    }
    adt.check_attributes()?;
    if adt.attrs.iter().any(|attr| attr.path == "cfg_attr") {
        return Err(Declined::CfgOnMembers);
    }
    // The shared ADT parser tracks angle brackets when finding the next variant.
    // A comparison or shift in a discriminant can look like an opening generic.
    if adt.variants.iter().any(|variant| {
        variant.discriminant.as_deref().map_or(false, |value| value.contains('<'))
    }) {
        return Err(Declined::Shape);
    }
    if matches!(which, StrumMacro::EnumIter | StrumMacro::FromRepr) && !adt.generics.is_empty() {
        return Err(Declined::Generics);
    }
    if matches!(which, StrumMacro::EnumString | StrumMacro::EnumIter | StrumMacro::FromRepr)
        && adt.variants.iter().any(|variant| variant.shape != FieldsShape::Unit)
    {
        return Err(Declined::Shape);
    }
    if which == StrumMacro::EnumIter && adt.name.starts_with("r#") {
        return Err(Declined::Shape);
    }
    if adt.attrs.iter().any(|attr| attr.path == "strum_discriminants") {
        return Err(Declined::Attribute);
    }
    let (rule, ascii_case_insensitive) = container_options(&adt.attrs).ok_or(Declined::Attribute)?;
    let variant_rule = if matches!(which, StrumMacro::EnumCount | StrumMacro::EnumIter | StrumMacro::FromRepr) {
        RenameRule::None
    } else {
        rule
    };
    let mut names = with alloc = stream.allocator() { blaze_expand::GuardedVec::empty() };
    for variant in adt.variants.iter() {
        if variant.fields.iter().any(|field| field.attrs.iter().any(|attr| attr.path == "strum")) {
            return Err(Declined::Attribute);
        }
        let names_for_variant = variant_names(stream.allocator(), variant, variant_rule, ascii_case_insensitive)
            .ok_or(Declined::Attribute)?;
        if which == StrumMacro::Display && names_for_variant.preferred.contains(['{', '}']) {
            return Err(Declined::Format);
        }
        names.push(names_for_variant);
    }
    if which == StrumMacro::EnumString {
        // Each alias emits a separate arm, even on a single long-named variant.
        // Allow two bytes per quoted byte and 128 for the guard and arm syntax.
        let mut remaining = MAX_PATCH_BYTES;
        let mut exact = std::collections::BTreeSet::new();
        for (variant, aliases) in adt.variants.iter().zip(names.iter()) {
            for serialization in aliases.serializations.iter() {
                remaining = remaining.checked_sub(variant.name.len())
                    .and_then(|n| n.checked_sub(128))
                    .and_then(|n| n.checked_sub(serialization.len().checked_mul(2)?))
                    .ok_or(Declined::Shape)?;
                if !aliases.ascii_case_insensitive && !exact.insert(serialization) {
                    return Err(Declined::Attribute);
                }
            }
        }
    }
    let repr = if which == StrumMacro::FromRepr {
        if adt.variants.iter().any(|variant| {
            variant.discriminant.as_deref().map_or(false, |value| {
                value.contains('!') || value.contains("_DISCRIMINANT")
            })
        }) {
            return Err(Declined::Shape);
        }
        discriminant_type(&adt.attrs).ok_or(Declined::Attribute)?
    } else {
        "usize"
    };
    Ok(StrumPlan { adt, which, names, repr })
}

pub(crate) fn emit_strum(plan: &StrumPlan<'_>) -> String {
    let adt = &plan.adt;
    let name = &adt.name;
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let where_c = adt.where_clause_with_bounds(&[]);
    let target = format!("{name}{ty_g}{where_c}");
    match plan.which {
        StrumMacro::AsRefStr => {
            let arms = name_arms(plan);
            format!("#[automatically_derived] impl{impl_g} ::core::convert::AsRef<str> for {target} {{ fn as_ref(&self) -> &str {{ match *self {{ {arms} }} }} }}")
        }
        StrumMacro::IntoStaticStr => {
            let arms = name_arms(plan);
            format!("#[automatically_derived] impl{impl_g} ::core::convert::From<{name}{ty_g}> for &'static str{where_c} {{ fn from(__v: {name}{ty_g}) -> &'static str {{ match __v {{ {arms} }} }} }}
                     #[automatically_derived] impl{impl_g} ::core::convert::From<&{name}{ty_g}> for &'static str{where_c} {{ fn from(__v: &{name}{ty_g}) -> &'static str {{ match *__v {{ {arms} }} }} }}")
        }
        StrumMacro::Display => {
            let arms = name_arms(plan);
            format!("#[automatically_derived] impl{impl_g} ::core::fmt::Display for {target} {{ fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ match *self {{ {arms} }} }} }}")
        }
        StrumMacro::EnumCount => {
            let count = adt.variants.len();
            format!("#[automatically_derived] impl{impl_g} ::strum::EnumCount for {target} {{ const COUNT: usize = {count}usize; }}")
        }
        StrumMacro::VariantNames => {
            let names = crate::comptime_patch::join_source(plan.names.iter().map(|names| quote_str(&names.preferred)), ", ");
            format!("#[automatically_derived] impl{impl_g} ::strum::VariantNames for {target} {{ const VARIANTS: &'static [&'static str] = &[{names}]; }}")
        }
        StrumMacro::EnumString => emit_enum_string(plan, &impl_g, &target),
        StrumMacro::EnumIter => emit_enum_iter(adt),
        StrumMacro::FromRepr => emit_from_repr(adt, plan.repr),
    }
}

fn name_arms(plan: &StrumPlan<'_>) -> String {
    let name = &plan.adt.name;
    let mut arms = String::new();
    for (variant, names) in plan.adt.variants.iter().zip(plan.names.iter()) {
        let shape = match variant.shape {
            FieldsShape::Unit => "",
            FieldsShape::Tuple => "(..)",
            FieldsShape::Named => " { .. }",
        };
        let serialized = quote_str(&names.preferred);
        let value = if plan.which == StrumMacro::Display {
            format!("::core::fmt::Display::fmt({serialized}, __f)")
        } else {
            serialized
        };
        let _ = writeln!(arms, "{name}::{}{shape} => {value},", variant.name);
    }
    arms
}

fn emit_enum_string(plan: &StrumPlan<'_>, impl_g: &str, target: &str) -> String {
    let mut arms = String::new();
    for (variant, names) in plan.adt.variants.iter().zip(plan.names.iter()) {
        for serialization in names.serializations.iter() {
            let literal = quote_str(serialization);
            let pattern = if names.ascii_case_insensitive {
                format!("__input if __input.eq_ignore_ascii_case({literal})")
            } else {
                literal
            };
            let _ = writeln!(arms, "{pattern} => ::core::result::Result::Ok(Self::{}),", variant.name);
        }
    }
    format!(
        "#[automatically_derived] impl{impl_g} ::core::str::FromStr for {target} {{
            type Err = ::strum::ParseError;
            #[inline]
            fn from_str(__input: &str) -> ::core::result::Result<Self, ::strum::ParseError> {{
                <Self as ::core::convert::TryFrom<&str>>::try_from(__input)
            }}
        }}
        #[automatically_derived] impl{impl_g} ::core::convert::TryFrom<&str> for {target} {{
            type Error = ::strum::ParseError;
            #[inline]
            fn try_from(__input: &str) -> ::core::result::Result<Self, ::strum::ParseError> {{
                match __input {{
                    {arms}
                    _ => ::core::result::Result::Err(::strum::ParseError::VariantNotFound),
                }}
            }}
        }}"
    )
}

fn emit_enum_iter(adt: &ParsedAdt<'_>) -> String {
    let name = &adt.name;
    let iter = format!("{name}Iter");
    let vis = &adt.vis;
    let count = adt.variants.len();
    let doc = quote_str(&format!("An iterator over the variants of [{name}]"));
    let mut arms = String::new();
    for (index, variant) in adt.variants.iter().enumerate() {
        let _ = writeln!(arms, "{index} => ::core::option::Option::Some({name}::{}),", variant.name);
    }
    format!(
        "#[doc = {doc}]
        {vis} struct {iter} {{
            idx: usize,
            back_idx: usize,
            marker: ::core::marker::PhantomData<fn() -> ()>,
        }}
        impl {iter} {{
            fn get(&self, index: usize) -> ::core::option::Option<{name}> {{
                match index {{ {arms} _ => ::core::option::Option::None }}
            }}
        }}
        #[automatically_derived]
        impl ::strum::IntoEnumIterator for {name} {{
            type Iterator = {iter};
            #[inline]
            fn iter() -> Self::Iterator {{
                {iter} {{ idx: 0, back_idx: 0, marker: ::core::marker::PhantomData }}
            }}
        }}
        #[automatically_derived]
        impl ::core::iter::Iterator for {iter} {{
            type Item = {name};
            #[inline]
            fn next(&mut self) -> ::core::option::Option<Self::Item> {{
                ::core::iter::Iterator::nth(self, 0)
            }}
            #[inline]
            fn nth(&mut self, n: usize) -> ::core::option::Option<Self::Item> {{
                if n >= ::core::iter::ExactSizeIterator::len(self) {{
                    self.idx = {count};
                    return ::core::option::Option::None;
                }}
                let index = self.idx + n;
                self.idx = index + 1;
                self.get(index)
            }}
            #[inline]
            fn size_hint(&self) -> (usize, ::core::option::Option<usize>) {{
                let len = ::core::iter::ExactSizeIterator::len(self);
                (len, ::core::option::Option::Some(len))
            }}
        }}
        #[automatically_derived]
        impl ::core::iter::DoubleEndedIterator for {iter} {{
            #[inline]
            fn next_back(&mut self) -> ::core::option::Option<Self::Item> {{
                if ::core::iter::ExactSizeIterator::len(self) == 0 {{
                    self.back_idx = {count};
                    return ::core::option::Option::None;
                }}
                self.back_idx += 1;
                self.get({count} - self.back_idx)
            }}
        }}
        #[automatically_derived]
        impl ::core::iter::ExactSizeIterator for {iter} {{
            #[inline]
            fn len(&self) -> usize {{
                {count}usize.saturating_sub(self.idx).saturating_sub(self.back_idx)
            }}
        }}
        #[automatically_derived]
        impl ::core::iter::FusedIterator for {iter} {{}}
        #[automatically_derived]
        impl ::core::clone::Clone for {iter} {{
            #[inline]
            fn clone(&self) -> Self {{
                Self {{ idx: self.idx, back_idx: self.back_idx, marker: self.marker }}
            }}
        }}
        #[automatically_derived]
        impl ::core::fmt::Debug for {iter} {{
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{
                f.debug_struct(\"{iter}\").field(\"len\", &::core::iter::ExactSizeIterator::len(self)).finish()
            }}
        }}"
    )
}

fn emit_from_repr(adt: &ParsedAdt<'_>, repr: &str) -> String {
    let name = &adt.name;
    let vis = &adt.vis;
    let mut constants = String::new();
    let mut arms = String::new();
    let mut previous = None;
    for (index, variant) in adt.variants.iter().enumerate() {
        let constant = format!("__STRUM_DISCRIMINANT_{index}");
        let value = variant.discriminant.clone().unwrap_or_else(|| {
            previous.as_ref().map_or_else(|| "0".to_owned(), |prev| format!("{prev} + 1"))
        });
        let _ = writeln!(constants, "const {constant}: {repr} = {value};");
        let _ = writeln!(arms, "__strum_value if __strum_value == {constant} => ::core::option::Option::Some(Self::{}),", variant.name);
        previous = Some(constant);
    }
    format!(
        "#[automatically_derived]
        impl {name} {{
            #[doc = \"Try to create [Self] from the raw representation\"]
            #[inline]
            {vis} const fn from_repr(discriminant: {repr}) -> ::core::option::Option<Self> {{
                {constants}
                match discriminant {{ {arms} _ => ::core::option::Option::None }}
            }}
        }}"
    )
}
