//! Built-in derive_more expansions.

use core::fmt::Write as _;
use blaze_expand::TokenStream;

use crate::comptime_patch::{
    AdtKind, Declined, FieldsShape, GenericParamKind, ParsedAdt, RawAttr, parse_adt, quote_str,
    to_snake_case,
};

fn has_derive_more_attr(attrs: &[RawAttr]) -> bool {
    attrs.iter().any(|a| {
        matches!(
            a.path.as_str(),
            "from" | "into" | "deref" | "deref_mut" | "as_ref" | "as_mut" | "display" | "fmt" | "deprecated"
                | "is_variant" | "constructor" | "add" | "sub"
        )
    })
}

/// The derive_more derives the patch covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DeriveMoreMacro {
    From,
    Into,
    Deref,
    DerefMut,
    AsRef,
    AsMut,
    Constructor,
    Display,
    IsVariant,
    Add,
    Sub,
}

/// derive_more's predicate (module docs' table): no derive_more attribute anywhere, no
/// `#[cfg]` on members, and the shape each derive's emitter writes.
pub(crate) fn plan_derive_more(stream: &TokenStream<'_>, macro_name: &str) -> Result<(ParsedAdt, DeriveMoreMacro), Declined> {
    let which = match macro_name {
        "From" => DeriveMoreMacro::From,
        "Into" => DeriveMoreMacro::Into,
        "Deref" => DeriveMoreMacro::Deref,
        "DerefMut" => DeriveMoreMacro::DerefMut,
        "AsRef" => DeriveMoreMacro::AsRef,
        "AsMut" => DeriveMoreMacro::AsMut,
        "Constructor" => DeriveMoreMacro::Constructor,
        "Display" => DeriveMoreMacro::Display,
        "IsVariant" => DeriveMoreMacro::IsVariant,
        "Add" => DeriveMoreMacro::Add,
        "Sub" => DeriveMoreMacro::Sub,
        _ => return Err(Declined::NotPatched),
    };
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    adt.check_attributes()?;
    if has_derive_more_attr(&adt.attrs) || adt.variants.iter().any(|v| has_derive_more_attr(&v.attrs) || v.fields.iter().any(|f| has_derive_more_attr(&f.attrs))) {
        return Err(Declined::Attribute);
    }
    let one_field_struct = adt.kind == AdtKind::Struct && adt.variants[0].fields.len() == 1;
    let fits = match which {
        // A one-field struct, or an enum whose variants each hold one field of a type no other
        // variant holds.
        DeriveMoreMacro::From => match adt.kind {
            AdtKind::Struct => one_field_struct,
            AdtKind::Enum => {
                let mut seen: Vec<&str> = Vec::new();
                adt.variants.iter().all(|v| {
                    let fresh = v.fields.len() == 1 && !seen.contains(&v.fields[0].ty.as_str());
                    if fresh {
                        seen.push(v.fields[0].ty.as_str());
                    }
                    fresh
                })
            }
        },
        DeriveMoreMacro::Into | DeriveMoreMacro::Deref | DeriveMoreMacro::DerefMut | DeriveMoreMacro::AsRef | DeriveMoreMacro::AsMut => one_field_struct,
        DeriveMoreMacro::Constructor => adt.kind == AdtKind::Struct,
        // A one-field struct, or an enum of unit variants only.
        DeriveMoreMacro::Display => one_field_struct || (adt.kind == AdtKind::Enum && adt.variants.iter().all(|v| v.shape == FieldsShape::Unit)),
        DeriveMoreMacro::IsVariant => {
            // Both upstream casing implementations agree with ours on ASCII letters with
            // single interior underscores. In particular, convert_case splits at digits.
            adt.kind == AdtKind::Enum && adt.variants.iter().all(|variant| {
                let name = &variant.name;
                !name.starts_with('_') && !name.ends_with('_') && !name.contains("__")
                    && name.bytes().all(|byte| byte.is_ascii_alphabetic() || byte == b'_')
            })
        }
        DeriveMoreMacro::Add | DeriveMoreMacro::Sub => {
            if !adt.generics.is_empty() {
                return Err(Declined::Generics);
            }
            adt.kind == AdtKind::Struct && !adt.variants[0].fields.is_empty()
        }
    };
    if !fits {
        return Err(Declined::Shape);
    }
    Ok((adt, which))
}

/// derive_more's emitter over an accepted plan; `None` only for a bug.
pub(crate) fn emit_derive_more(adt: &ParsedAdt, which: DeriveMoreMacro) -> Option<String> {
    let name = &adt.name;
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let where_c = adt.where_clause_with_bounds(&[]);

    match which {
        DeriveMoreMacro::From => match adt.kind {
            AdtKind::Struct => {
                let v = &adt.variants[0];
                let f = &v.fields[0];
                let body = match v.shape {
                    FieldsShape::Tuple => format!("{name}(__v)"),
                    FieldsShape::Named => format!("{name} {{ {}: __v }}", f.name.as_deref()?),
                    FieldsShape::Unit => return None,
                };
                Some(format!(
                    "#[automatically_derived] impl{impl_g} ::core::convert::From<{}> for {name}{ty_g}{where_c} {{ #[inline] fn from(__v: {}) -> Self {{ {body} }} }}",
                    f.ty, f.ty
                ))
            }
            AdtKind::Enum => {
                // `plan_derive_more`: every variant holds one field of a type no other holds.
                let mut out = String::new();
                for v in &adt.variants {
                    let ty = v.fields.first()?.ty.as_str();
                    let vname = &v.name;
                    let body = match v.shape {
                        FieldsShape::Tuple => format!("{name}::{vname}(__v)"),
                        FieldsShape::Named => {
                            format!("{name}::{vname} {{ {}: __v }}", v.fields[0].name.as_deref()?)
                        }
                        FieldsShape::Unit => return None,
                    };
                    let _ = writeln!(
                        out,
                        "#[automatically_derived] impl{impl_g} ::core::convert::From<{ty}> for {name}{ty_g}{where_c} {{ #[inline] fn from(__v: {ty}) -> Self {{ {body} }} }}"
                    );
                }
                Some(out)
            }
        },
        DeriveMoreMacro::Into => {
            let v = &adt.variants[0];
            let f = &v.fields[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "__v.0".to_owned(),
                FieldsShape::Named => format!("__v.{}", f.name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::convert::From<{name}{ty_g}> for {}{where_c} {{ #[inline] fn from(__v: {name}{ty_g}) -> Self {{ {acc} }} }}",
                f.ty
            ))
        }
        DeriveMoreMacro::Deref => {
            let v = &adt.variants[0];
            let f = &v.fields[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "&self.0".to_owned(),
                FieldsShape::Named => format!("&self.{}", f.name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::ops::Deref for {name}{ty_g}{where_c} {{ type Target = {}; #[inline] fn deref(&self) -> &Self::Target {{ {acc} }} }}",
                f.ty
            ))
        }
        DeriveMoreMacro::DerefMut => {
            let v = &adt.variants[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "&mut self.0".to_owned(),
                FieldsShape::Named => format!("&mut self.{}", v.fields[0].name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::ops::DerefMut for {name}{ty_g}{where_c} {{ #[inline] fn deref_mut(&mut self) -> &mut Self::Target {{ {acc} }} }}"
            ))
        }
        DeriveMoreMacro::AsRef => {
            let v = &adt.variants[0];
            let f = &v.fields[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "&self.0".to_owned(),
                FieldsShape::Named => format!("&self.{}", f.name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::convert::AsRef<{}> for {name}{ty_g}{where_c} {{ #[inline] fn as_ref(&self) -> &{} {{ {acc} }} }}",
                f.ty, f.ty
            ))
        }
        DeriveMoreMacro::AsMut => {
            let v = &adt.variants[0];
            let f = &v.fields[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "&mut self.0".to_owned(),
                FieldsShape::Named => format!("&mut self.{}", f.name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::convert::AsMut<{}> for {name}{ty_g}{where_c} {{ #[inline] fn as_mut(&mut self) -> &mut {} {{ {acc} }} }}",
                f.ty, f.ty
            ))
        }
        DeriveMoreMacro::Constructor => {
            let v = &adt.variants[0];
            let params: Vec<String> = v
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| match f.name.as_deref() {
                    Some(pname) => format!("{pname}: {}", f.ty),
                    None => format!("__f{i}: {}", f.ty),
                })
                .collect();
            let body = match v.shape {
                FieldsShape::Unit => "Self".to_owned(),
                FieldsShape::Tuple => {
                    let mut body = format!("{name}(");
                    for i in 0..v.fields.len() {
                        if i > 0 {
                            body.push_str(", ");
                        }
                        let _ = write!(body, "__f{i}");
                    }
                    body.push(')');
                    body
                }
                FieldsShape::Named => {
                    let mut body = format!("{name} {{ ");
                    for (i, f) in v.fields.iter().enumerate() {
                        if i > 0 {
                            body.push_str(", ");
                        }
                        body.push_str(f.name.as_deref()?);
                    }
                    body.push_str(" }");
                    body
                }
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} {name}{ty_g}{where_c} {{ #[doc = \"Constructs this value from its fields.\"] #[inline] pub const fn new({}) -> Self {{ {body} }} }}",
                params.join(", ")
            ))
        }
        DeriveMoreMacro::Display => {
            match adt.kind {
                AdtKind::Struct if adt.variants[0].fields.len() == 1 => {
                    let v = &adt.variants[0];
                    let acc = match v.shape {
                        FieldsShape::Tuple => "&self.0".to_owned(),
                        FieldsShape::Named => format!("&self.{}", v.fields[0].name.as_deref()?),
                        FieldsShape::Unit => return None,
                    };
                    let mut disp_where = where_c;
                    if adt.generics.iter().any(|param| param.kind == GenericParamKind::Type) {
                        disp_where.push_str(if disp_where.is_empty() { " where " } else { ", " });
                        let _ = write!(disp_where, "{}: ::core::fmt::Display", v.fields[0].ty);
                    }
                    Some(format!(
                        "#[automatically_derived] impl{impl_g} ::core::fmt::Display for {name}{ty_g}{disp_where} {{ fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Display::fmt({acc}, __f) }} }}"
                    ))
                }
                AdtKind::Enum if adt.variants.iter().all(|v| v.shape == FieldsShape::Unit) => {
                    let mut arms = String::new();
                    for v in &adt.variants {
                        let _ = writeln!(
                            arms,
                            "            {name}::{} => ::core::fmt::Formatter::write_str(__f, {}),",
                            v.name,
                            quote_str(v.name.strip_prefix("r#").unwrap_or(&v.name))
                        );
                    }
                    Some(format!(
                        "#[automatically_derived] impl{impl_g} ::core::fmt::Display for {name}{ty_g}{where_c} {{ fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ match *self {{\n{arms}        }} }} }}"
                    ))
                }
                _ => None,
            }
        }
        DeriveMoreMacro::IsVariant => {
            let mut methods = String::new();
            for v in &adt.variants {
                let fn_name = format!("is_{}", to_snake_case(&v.name));
                let pat = match v.shape {
                    FieldsShape::Unit => format!("{name}::{}", v.name),
                    FieldsShape::Tuple => format!("{name}::{}(..)", v.name),
                    FieldsShape::Named => format!("{name}::{} {{ .. }}", v.name),
                };
                let _ = writeln!(
                    methods,
                    "    #[doc = \"Returns whether this value is the {} variant.\"] #[inline] #[must_use] pub const fn {fn_name}(&self) -> bool {{ ::core::matches!(self, {pat}) }}",
                    v.name
                );
            }
            Some(format!(
                "#[automatically_derived] impl{impl_g} {name}{ty_g}{where_c} {{\n{methods}}}"
            ))
        }
        DeriveMoreMacro::Add | DeriveMoreMacro::Sub => {
            let (trait_name, method) = if which == DeriveMoreMacro::Add { ("Add", "add") } else { ("Sub", "sub") };
            let variant = &adt.variants[0];
            let mut fields = Vec::with_capacity(variant.fields.len());
            for (index, field) in variant.fields.iter().enumerate() {
                let member = field.name.clone().unwrap_or_else(|| index.to_string());
                let value = format!("::core::ops::{trait_name}::{method}(self.{member}, __rhs.{member})");
                fields.push(if variant.shape == FieldsShape::Named { format!("{member}: {value}") } else { value });
            }
            let fields = fields.join(", ");
            let body = match variant.shape {
                FieldsShape::Named => format!("Self {{ {fields} }}"),
                FieldsShape::Tuple => format!("Self({fields})"),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl ::core::ops::{trait_name} for {name}{where_c} {{ type Output = Self; #[inline] #[track_caller] fn {method}(self, __rhs: Self) -> Self {{ {body} }} }}"
            ))
        }
    }
}
