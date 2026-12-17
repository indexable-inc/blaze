//! Structural pin projections for pin-project's argument-free struct attribute.

use core::fmt::Write as _;

use blaze_expand::{Delim, TokenKind, TokenStream};

use crate::comptime_patch::{
    AdtKind, Declined, FieldsShape, GenericParamKind, ParsedAdt, RawAttr, find_top_level, is_ident, is_punct,
    parse_adt, parse_attrs, parse_generics, parse_visibility, parse_where_clause, render_tokens,
};

struct Field {
    name: String,
    vis: String,
    ty: String,
    parenthesize_borrow: bool,
    pinned: bool,
}

pub(crate) struct PinProjectPlan<'a> {
    item: String,
    adt: ParsedAdt<'a>,
    fields: blaze_expand::GuardedVec<'a, Field>,
    shape: FieldsShape,
    lifetime: String,
    receiver: String,
    project: String,
    project_ref: String,
    unpin_fields: String,
    drop_guard: String,
    uses_pinned_fields_of: bool,
}

fn container_attr(attr: &RawAttr) -> bool {
    match attr.path.as_str() {
        "derive" => attr.is_list,
        "repr" => attr.meta_items().map_or(false, |items| {
            let mut items = items.peekable();
            items.peek().is_some() && items.all(|item| {
                matches!(item, "C" | "Rust" | "transparent")
                    || item.strip_prefix("align(").and_then(|n| n.strip_suffix(')'))
                        .map_or(false, |n| n.parse::<u32>().map_or(false, |n| n.is_power_of_two() && n <= 1 << 29))
            })
        }),
        "doc" | "deprecated" | "must_use" | "non_exhaustive" => true,
        _ => false,
    }
}

// These types are re-emitted in new item scopes, where Self could name a different type.
// A macro invocation could also introduce Self or depend on the input's source position.
fn changes_scope(stream: &TokenStream<'_>, start: usize, end: usize) -> bool {
    (start..end).any(|at| {
        is_ident(stream, at, "Self") || is_punct(stream, at, '!') || is_punct(stream, at, '#')
    })
}

fn fresh_ident(stream: &TokenStream<'_>, base: &str) -> String {
    let mut name = base.to_owned();
    for (at, token) in stream.tokens().iter().enumerate() {
        if matches!(token.kind, TokenKind::Ident { .. }) {
            let ident = stream.text_at(at);
            if ident.len() >= name.len()
                && ident.strip_prefix(base).map_or(false, |tail| tail.bytes().all(|byte| byte == b'_'))
            {
                name.clear();
                name.push_str(ident);
                name.push('_');
            }
        }
    }
    name
}

pub(crate) fn plan_pin_project<'a>(
    stream: &TokenStream<'a>,
    args: Option<&TokenStream<'_>>,
    version: Option<&str>,
) -> Result<PinProjectPlan<'a>, Declined> {
    if args.map_or(false, |args| !args.tokens().is_empty()) {
        return Err(Declined::Attribute);
    }

    let Some((1, 1, patch @ 0..=13)) = super::parse_version(version.unwrap_or("1.1.13")) else {
        return Err(Declined::NotPatched);
    };
    let end = stream.tokens().len();
    let mut at = 0;
    let attrs = parse_attrs(stream, &mut at, end).ok_or(Declined::Attribute)?;
    if !attrs.iter().all(container_attr) || (0..at).any(|token| is_punct(stream, token, '!')) {
        return Err(Declined::Attribute);
    }
    parse_visibility(stream, &mut at, end);
    if !is_ident(stream, at, "struct") {
        return Err(Declined::Shape);
    }
    at += 2;
    let header = at;
    parse_generics(stream, &mut at, end).ok_or(Declined::Generics)?;
    let tuple = matches!(stream.tokens().get(at).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren)));
    if !tuple {
        parse_where_clause(stream, &mut at, end).ok_or(Declined::Generics)?;
        if !matches!(stream.tokens().get(at).map(|token| token.kind), Some(TokenKind::Open(Delim::Brace))) {
            return Err(Declined::Shape);
        }
    }
    let close = stream.close_of(at).ok_or(Declined::Shape)?;
    if changes_scope(stream, header, at) {
        return Err(Declined::Generics);
    }
    let mut tail = close + 1;
    if tuple {
        parse_where_clause(stream, &mut tail, end).ok_or(Declined::Generics)?;
        if changes_scope(stream, close + 1, tail) {
            return Err(Declined::Generics);
        }
        if !is_punct(stream, tail, ';') {
            return Err(Declined::Shape);
        }
        tail += 1;
    }
    if tail != end {
        return Err(Declined::Shape);
    }

    let adt = parse_adt(stream).ok_or(Declined::Shape)?;
    let variant = adt.variants.first().ok_or(Declined::Shape)?;
    if adt.kind != AdtKind::Struct || variant.fields.is_empty() || variant.shape == FieldsShape::Unit {
        return Err(Declined::Shape);
    }
    adt.check_attributes()?;

    let mut fields = with alloc = stream.allocator() { blaze_expand::GuardedVec::empty() };
    let mut item = String::new();
    let mut copy_from = 0;
    at += 1;
    for (index, field) in variant.fields.iter().enumerate() {
        let mut pinned = false;
        for attr in field.attrs.iter() {
            let attr_end = stream.close_of(at + 1).ok_or(Declined::Attribute)? + 1;
            match attr.path.as_str() {
                "pin" if !pinned && attr.args.is_none() => {
                    item.push_str(&render_tokens(stream, copy_from, at));
                    item.push(' ');
                    copy_from = attr_end;
                    pinned = true;
                }
                "doc" if !(at..attr_end).any(|token| is_punct(stream, token, '!')) => {}
                _ => return Err(Declined::Attribute),
            }
            at = attr_end;
        }
        let vis = parse_visibility(stream, &mut at, close);
        let name = if tuple { index.to_string() } else { render_tokens(stream, at, at + 1) };
        let (ty_start, ty_end) = field.ty_range;
        if changes_scope(stream, ty_start, ty_end) {
            return Err(Declined::FieldType);
        }
        if ty_end != close && !is_punct(stream, ty_end, ',') {
            return Err(Declined::Shape);
        }
        // A multi-bound trait object needs parentheses after the borrowed type's lifetime.
        let parenthesize_borrow = is_ident(stream, ty_start, "dyn")
            && find_top_level(stream, ty_start, ty_end, &['+']) < ty_end;
        fields.push(Field { name, vis, ty: field.ty.clone(), parenthesize_borrow, pinned });
        at = ty_end + usize::from(ty_end < close);
    }
    if at != close {
        return Err(Declined::Shape);
    }
    item.push_str(&render_tokens(stream, copy_from, end));

    let shape = variant.shape;
    let lifetime = format!("'{}", fresh_ident(stream, "pin"));
    let receiver = fresh_ident(stream, "__blaze_pin_this");
    let base = adt.name.trim_start_matches("r#");
    let project = fresh_ident(stream, &format!("__{base}Projection"));
    let project_ref = fresh_ident(stream, &format!("__{base}ProjectionRef"));
    let unpin_fields = fresh_ident(stream, "__BlazePinFields");
    let drop_guard = fresh_ident(stream, "__MustNotImplDrop");
    Ok(PinProjectPlan {
        item, adt, fields, shape, lifetime, receiver, project, project_ref, unpin_fields, drop_guard,
        uses_pinned_fields_of: patch >= 7,
    })
}

fn emit_projection(
    out: &mut String,
    plan: &PinProjectPlan<'_>,
    name: &str,
    vis: &str,
    generics: &str,
    where_clause: &str,
    qualifier: &str,
) {
    let PinProjectPlan { lifetime, fields, .. } = plan;
    let _ = write!(out, "#[doc(hidden)] {vis} struct {name}{generics}");
    match plan.shape {
        FieldsShape::Named => { let _ = write!(out, "{where_clause} {{"); }
        FieldsShape::Tuple | FieldsShape::Unit => out.push('('),
    }
    for field in fields.iter() {
        let _ = write!(out, "{} ", field.vis);
        if plan.shape == FieldsShape::Named {
            let _ = write!(out, "{}: ", field.name);
        }
        let borrow = if field.parenthesize_borrow {
            format!("&{lifetime} {qualifier}({})", field.ty)
        } else {
            format!("&{lifetime} {qualifier}{}", field.ty)
        };
        if field.pinned {
            let _ = write!(out, "::core::pin::Pin<{borrow}>,");
        } else {
            let _ = write!(out, "{borrow},");
        }
    }
    match plan.shape {
        FieldsShape::Named => out.push('}'),
        FieldsShape::Tuple | FieldsShape::Unit => { let _ = write!(out, "){where_clause};"); }
    }
}

pub(crate) fn emit_pin_project(plan: &PinProjectPlan<'_>) -> String {
    let PinProjectPlan { adt, lifetime, receiver, project, project_ref, unpin_fields, drop_guard, .. } = plan;
    let name = &adt.name;
    let vis = if adt.vis == "pub" { "pub(crate)" } else { &adt.vis };
    let impl_generics = adt.impl_generics(None);
    let original_ty = format!("{name}{}", adt.ty_generics());
    let projection_decl = adt.impl_generics(Some(lifetime));
    let projection_args = crate::comptime_patch::join_source(
        core::iter::once(lifetime.as_str()).chain(adt.generics.iter().map(|param| param.arg.as_str())),
        ", ",
    );
    let projection_args = format!("<{projection_args}>");
    let original_where = adt.where_clause_with_bounds(&[]);
    let mut projection_predicates = adt.where_predicates.clone();
    projection_predicates.push(format!("{original_ty}: {lifetime}"));
    let projection_where = format!(" where {}", projection_predicates.join(", "));
    let mut out = plan.item.clone();
    out.push_str("\nconst _: () = {");
    emit_projection(&mut out, plan, project, vis, &projection_decl, &projection_where, "mut ");
    emit_projection(&mut out, plan, project_ref, vis, &projection_decl, &projection_where, "");
    let _ = write!(out, "impl{impl_generics} {original_ty}{original_where} {{");
    for (method, projection, qualifier, access) in [
        ("project", project, "mut ", "get_unchecked_mut"),
        ("project_ref", project_ref, "", "get_ref"),
    ] {
        let _ = write!(out,
            "#[inline] {vis} fn {method}<{lifetime}>(self: ::core::pin::Pin<&{lifetime} {qualifier}Self>)
                -> {projection}{projection_args} {{ let {receiver} = "
        );
        if qualifier.is_empty() {
            let _ = write!(out, "::core::pin::Pin::{access}(self)");
        } else {
            // SAFETY: The emitted exclusive reference only borrows
            // disjoint fields, and the generated coherence guards protect pinned fields.
            let _ = write!(out, "unsafe {{ ::core::pin::Pin::{access}(self) }}");
        }
        let _ = write!(out, "; {projection}");
        let (open, close) = if plan.shape == FieldsShape::Named { ('{', '}') } else { ('(', ')') };
        out.push(open);
        for field in plan.fields.iter() {
            if plan.shape == FieldsShape::Named {
                let _ = write!(out, "{}: ", field.name);
            }
            let borrow = format!("&{qualifier}{receiver}.{}", field.name);
            if field.pinned {
                // SAFETY: Each projected field is aligned and structurally
                // pinned by the guarded Drop and Unpin implementations below.
                let _ = write!(out, "unsafe {{ ::core::pin::Pin::new_unchecked({borrow}) }},");
            } else {
                let _ = write!(out, "{borrow},");
            }
        }
        out.push(close);
        out.push('}');
    }
    out.push('}');

    // The helper gives concrete !Unpin fields the same conditional impl as generic pinned
    // fields. Its marker mentions all parameters without letting unpinned fields affect Unpin.
    let _ = write!(out,
        "#[doc(hidden)] {} struct {unpin_fields}{projection_decl}{original_where} {{
            __marker: ::pin_project::__private::AlwaysUnpin<{lifetime}, (",
        adt.vis,
    );
    for param in adt.generics.iter() {
        match param.kind {
            GenericParamKind::Lifetime => { let _ = write!(out, "&{} (),", param.arg); }
            GenericParamKind::Type => { let _ = write!(out, "::core::marker::PhantomData<{}>,", param.arg); }
            GenericParamKind::Const => {}
        }
    }
    out.push_str(")>,");
    for (index, field) in plan.fields.iter().enumerate().filter(|(_, field)| field.pinned) {
        let _ = write!(out, "__field{index}: {},", field.ty);
    }
    out.push('}');
    let mut unpin_predicates = adt.where_predicates.clone();
    let fields = if plan.uses_pinned_fields_of {
        format!("::pin_project::__private::PinnedFieldsOf<{unpin_fields}{projection_args}>")
    } else {
        format!("{unpin_fields}{projection_args}")
    };
    unpin_predicates.push(format!("{fields}: ::core::marker::Unpin"));
    let unpin_where = unpin_predicates.join(", ");
    // SAFETY: The emitted UnsafeUnpin requires every pinned field to be Unpin.
    // The Drop guard prevents competing destructors and PinnedDrop moves nothing.
    let _ = write!(out,
        "impl{projection_decl} ::core::marker::Unpin for {original_ty} where {unpin_where} {{}}
         unsafe impl{projection_decl} ::pin_project::UnsafeUnpin for {original_ty} where {unpin_where} {{}}
         trait {drop_guard} {{}}
         #[expect(drop_bounds)]
         impl<T: ?::core::marker::Sized + ::core::ops::Drop> {drop_guard} for T {{}}
         impl{impl_generics} {drop_guard} for {original_ty}{original_where} {{}}
         impl{impl_generics} ::pin_project::__private::PinnedDrop for {original_ty}{original_where} {{
             unsafe fn drop(self: ::core::pin::Pin<&mut Self>) {{}}
         }}
         }};"
    );
    out
}
