use super::{
    Alloc, Bodies, Edition, Extensions, HeaderError, ItemIdx, ItemKind, ItemMetadata, NONE,
    OutlineScratch, ParseError, RangeU32, RenderedItems, ReprMetadata, SyntaxKind,
    VerificationEnabled, ZirFile, ZirFlatView, ZirInst, ZirRecord, ZirRecordError, ZirSlab,
    ZirTag, ZirView, blaze_flags, body, body_paths, detect_verification_enabled, file_items,
    fingerprint, impl_header, inst_flags, item_flags, lower, lower_file, nested, outline, record,
    repr_flags, word_kind,
};
use crate::scratch::guard;

fn check_replayed_signature(
    src: &str,
    check: impl Fn(body::ZirBodyView<'_>) -> Result<(), std::string::String>,
) -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let ext = Extensions::BLAZE_2027;
    let direct = body::lower_signature_with_extensions(
        src, body::Edition::E2024, ext, &mut TestCfg, alloc,
    ).map_err(test_error)?;
    let file = guard(with alloc = alloc {
        lower_file(src.as_bytes(), Edition::CURRENT, ext)
    }.map_err(test_error)?, alloc);
    assert_eq!(file.view().outline().errors().count(), 0, "{src}");
    let replay = file.lower_item_signature(0, &mut TestCfg, alloc).map_err(test_error)?;
    for view in [direct.view(), replay.view()] {
        assert!(view.diags.is_empty(), "{src}: {:?}", view.diags);
        check(view)?;
    }
    Ok(())
}

#[test]
fn typed_receiver_survives_skipped_body_parameter_type() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let lowered = body::lower_body(
        "fn f(self: &Self) {}", body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc,
    ).map_err(test_error)?;
    let view = lowered.view();
    assert!(view.diags.is_empty());
    let params = view.fn_param_rows().ok_or("missing body parameter rows")?;
    let &[row] = view.rows(params).map_err(test_error)? else { return Err("expected one receiver".into()) };
    let receiver = body::Param::decode(row).map_err(test_error)?;
    assert!(receiver.ty.is_none());
    assert_eq!(receiver.self_kind, body::SelfKind::Typed);
    Ok(())
}

#[test]
fn receiver_views_replay_independent_field_permissions() -> Result<(), std::string::String> {
    use body::{Mutbl, SelfKind, ViewFieldKind};

    let bare = ViewFieldKind::Default;
    let excluded = ViewFieldKind::Exclude;
    let exclusive = ViewFieldKind::Mut;
    for (src, outer, lifetime, complement, fields) in [
        ("fn f(&mut self.{cache, names}) {}", Mutbl::Mut, None, false,
            [("cache", bare), ("names", bare)]),
        ("fn f(&self.{a, b}) {}", Mutbl::Not, None, false, [("a", bare), ("b", bare)]),
        ("fn f<'a>(&'a mut self.{cache, names}) {}", Mutbl::Mut, Some("'a"), false,
            [("cache", bare), ("names", bare)]),
        ("fn f(&self.{.. - a, - b}) {}", Mutbl::Not, None, true,
            [("a", excluded), ("b", excluded)]),
        ("fn f(&self.{cache.entries, mut names.first}) {}", Mutbl::Not, None, false,
            [("cache.entries", bare), ("names.first", exclusive)]),
    ] {
        check_replayed_signature(src, |view| {
            let &[row] = view.rows(view.list(body::head::PARAMS)).map_err(test_error)?
                else { return Err("expected one receiver".into()) };
            let receiver = body::Param::decode(row).map_err(test_error)?;
            assert_eq!(receiver.self_kind, SelfKind::Ref(outer), "{src}");
            let written = receiver.lifetime.map(|id| view.name_text(id)).transpose().map_err(test_error)?;
            assert_eq!(written, lifetime, "{src}");
            let clause = view.view_clause(receiver.view.ok_or("missing receiver view")?).map_err(test_error)?;
            assert_eq!(clause.exclude, complement, "{src}");
            let entries = view.rows(clause.fields).map_err(test_error)?;
            assert_eq!(entries.len(), fields.len(), "{src}");
            for (&entry, (name, kind)) in entries.iter().zip(fields) {
                let field = view.view_field(entry).map_err(test_error)?;
                assert_eq!(view.name_text(field.name).map_err(test_error)?, name, "{src}");
                assert_eq!(field.kind, kind, "{src}");
            }
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn receiver_tuple_paths_replay_as_one_field_and_reject_duplicate_views() -> Result<(), std::string::String> {
    for src in ["fn f(&self.{pair.0.1}) {}", "fn f(&{pair.0. 1} self) {}"] {
        check_replayed_signature(src, |view| {
            let &[row] = view.rows(view.list(body::head::PARAMS)).map_err(test_error)?
                else { return Err("expected one receiver".into()) };
            let receiver = body::Param::decode(row).map_err(test_error)?;
            let clause = view.view_clause(receiver.view.ok_or("missing receiver view")?).map_err(test_error)?;
            let &[entry] = view.rows(clause.fields).map_err(test_error)?
                else { return Err("expected one tuple projection".into()) };
            let field = view.view_field(entry).map_err(test_error)?;
            assert_eq!(view.name_text(field.name).map_err(test_error)?, "pair.0.1");
            assert!(view.exprs.is_empty());
            Ok(())
        })?;
    }
    let alloc = blaze_own::testing::heap().alloc();
    for src in [
        "fn f(&{cache.entries} self.{names}) {}",
        "fn f(&self.{pair.0.1e2}) {}",
        "fn f(&{pair.0. 4294967296} self) {}",
        "fn f(&self.{pair.0.4294967296}) {}",
        "fn f(&self.{4294967296}) {}",
    ] {
        let sig = body::lower_signature_with_extensions(
            src, body::Edition::E2024, Extensions::BLAZE_2027, &mut TestCfg, alloc,
        ).map_err(test_error)?;
        let diag = sig.view().diags().next().ok_or("missing view diagnostic")?.map_err(test_error)?;
        assert_eq!(diag.kind, body::DiagKind::Syntax, "{src}");
    }
    Ok(())
}

#[test]
fn generic_modifiers_preserve_names_and_defaults_on_replay() -> Result<(), std::string::String> {
    use body::{GenericParam, TypeParamVariance};

    for keyword in ["const", "comptime"] {
        let src = std::format!("struct Buf<#[attr] {keyword} A: Align, {keyword} N: usize = 8>;");
        check_replayed_signature(&src, |view| {
            let list = view.list(body::head::GENERICS);
            let params = view.rows(list).map_err(test_error)?;
            assert_eq!(params.len(), 2);
            assert_eq!(view.generic_param_variance(body::RowIdx(list.start)), None);
            for (&row, (expected, ty_name, value)) in params.iter().zip([
                ("A", "Align", None), ("N", "usize", Some("8")),
            ]) {
                let GenericParam::Const { name, ty, default } = GenericParam::decode(row).map_err(test_error)?
                    else { return Err("expected a const parameter".into()) };
                assert_eq!(view.name_text(name).map_err(test_error)?, expected);
                let range = view.type_range(ty).map_err(test_error)?;
                assert_eq!(view.text_at(range).map_err(test_error)?, ty_name);
                let range = default.map(|id| view.const_range(id)).transpose().map_err(test_error)?;
                assert_eq!(range.map(|r| view.text_at(r)).transpose().map_err(test_error)?, value);
            }
            Ok(())
        })?;
    }
    for (param, expected, variance) in [
        ("out K: Eq", "K", TypeParamVariance::Covariant),
        ("in T", "T", TypeParamVariance::Contravariant),
        ("inv V = ()", "V", TypeParamVariance::Invariant),
        ("out", "out", TypeParamVariance::Inferred),
        ("inv: Eq", "inv", TypeParamVariance::Inferred),
        ("comptime: Eq", "comptime", TypeParamVariance::Inferred),
    ] {
        let src = std::format!("struct Holder<{param}>;");
        check_replayed_signature(&src, |view| {
            let list = view.list(body::head::GENERICS);
            let &[row] = view.rows(list).map_err(test_error)?
                else { return Err("expected one generic parameter".into()) };
            let GenericParam::Type { name, bounds, default, .. } = GenericParam::decode(row).map_err(test_error)?
                else { return Err("expected a type parameter".into()) };
            assert_eq!(view.name_text(name).map_err(test_error)?, expected);
            assert_eq!(bounds.len, u32::from(param.contains(':')));
            assert_eq!(default.is_some(), param.contains('='));
            assert_eq!(view.generic_param_variance(body::RowIdx(list.start)), Some(variance));
            Ok(())
        })?;
    }
    let src = "unsafe impl<comptime N: usize, #[may_dangle] out T, in U, inv V> Drop for S<N, T, U, V>";
    let alloc = blaze_own::testing::heap().alloc();
    let header = with alloc = alloc { impl_header(src, body::Edition::E2024) }.map_err(test_error)?;
    assert_eq!(header.params.as_slice(), &["N", "T", "U", "V"]);
    assert_eq!(crate::impl_may_dangle_params(src, body::Edition::E2024), Ok(0b10));
    for modifier in ["foo", "r#inv", "r#out"] {
        let src = std::format!("struct Holder<{modifier} T>;");
        let invalid = body::lower_signature_with_extensions(
            &src, body::Edition::E2024, Extensions::BLAZE_2027, &mut TestCfg, alloc,
        ).map_err(test_error)?;
        let diag = invalid.view().diags().next().ok_or("missing variance diagnostic")?.map_err(test_error)?;
        assert_eq!(diag.kind, body::DiagKind::Syntax, "{src}");
        let header = std::format!("impl<{modifier} T> Holder<T>");
        let parsed = with alloc = alloc { impl_header(&header, body::Edition::E2024) };
        assert!(parsed.is_err(), "{header}");
    }
    Ok(())
}

#[test]
fn package_visibility_replays_on_items_and_fields() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    for (scope, pkg) in [
        ("pub(pkg)", true), ("pub(crate)", false), ("pub(in pkg)", false), ("pub(r#pkg)", false), ("pub", false),
    ] {
        let src = std::format!("{scope} struct S({scope} u32);");
        let file = guard(with alloc = alloc {
            lower_file(src.as_bytes(), Edition::CURRENT, Extensions::BLAZE_2027)
        }.map_err(test_error)?, alloc);
        let item = file.view().outline().item(ItemIdx(0)).ok_or("missing struct")?;
        assert_eq!(item.vis_is_pkg(), pkg, "{src}");
        check_replayed_signature(&src, |view| {
            assert_eq!(view.vis_is_pkg(), Some(pkg), "{src}");
            let &[row] = view.rows(view.list(body::head::FIELDS)).map_err(test_error)?
                else { return Err("expected one tuple field".into()) };
            assert_eq!(view.field_vis_is_pkg(row), Some(pkg), "{src}");
            let field = body::Field::decode(row).map_err(test_error)?;
            for vis in [view.vis(), field.vis] {
                if matches!(scope, "pub(in pkg)" | "pub(r#pkg)") {
                    assert!(matches!(vis, body::Vis::In(_)));
                } else {
                    assert_eq!(vis, if scope == "pub" { body::Vis::Pub } else { body::Vis::Crate });
                }
            }
            Ok(())
        })?;
    }
    Ok(())
}

fn check_union_members(
    view: body::ZirBodyView<'_>,
    ty: body::TypeId,
    expected: &[&str],
) -> Result<(), std::string::String> {
    let body::TypeRef::Union(list) = view.ty(ty).map_err(test_error)?
        else { return Err("expected a union type".into()) };
    let ids = view.ids(list).map_err(test_error)?;
    let mut literals = view.union_literal_members(ty).map_err(test_error)?;
    assert_eq!(ids.len() + literals.len(), expected.len());
    let mut types = ids.iter();
    for (position, &written) in expected.iter().enumerate() {
        if matches!(written, "A" | "B" | "C" | "D" | "i32" | "String") {
            let member = body::TypeId(*types.next().ok_or("missing type member")?);
            let range = view.type_range(member).map_err(test_error)?;
            assert_eq!(view.text_at(range).map_err(test_error)?, written);
            assert!(matches!(view.ty(member).map_err(test_error)?, body::TypeRef::Path(_)));
        } else {
            let member = literals.next().ok_or("missing literal member")?.map_err(test_error)?;
            assert_eq!(crate::wide(member.position), position);
            assert_eq!(view.text_at(member.range).map_err(test_error)?, written);
            assert_eq!(member.negative, written.starts_with('-'));
            if matches!(written, "true" | "false") {
                assert_eq!(member.lit, body::Lit::Bool(written == "true"));
            } else if written.starts_with('"') {
                assert_eq!(member.lit, body::Lit::Str);
            } else if written.starts_with("b'") {
                assert_eq!(member.lit, body::Lit::Byte);
            } else if written.starts_with("'") {
                assert_eq!(member.lit, body::Lit::Char);
            } else if written.ends_with("u8") {
                assert_eq!(member.lit, body::Lit::Int(Some(body::IntSuffix::Uint(body::UintTy::U8))));
            } else {
                assert_eq!(member.lit, body::Lit::Int(None));
            }
        }
    }
    Ok(())
}

#[test]
fn union_members_survive_signature_and_body_replay() -> Result<(), std::string::String> {
    use body::{GenericArg, TypeId, TypeRef, head};

    for (src, members) in [
        ("type U = A | B | C;", &["A", "B", "C"][..]),
        ("type U = A | 1;", &["A", "1"][..]),
        ("type U = 1 | A | 2 | B;", &["1", "A", "2", "B"][..]),
        (r#"type Method = "GET" | "POST";"#, &[r#""GET""#, r#""POST""#][..]),
        ("type U = -1 | true;", &["-1", "true"][..]),
        ("type Flag = true | false;", &["true", "false"][..]),
        ("type Port = 1u8 | 2u8;", &["1u8", "2u8"][..]),
        ("type Alpha = 'a' | 'b';", &["'a'", "'b'"][..]),
        ("type Byte = b'a' | b'b';", &["b'a'", "b'b'"][..]),
        (r#"type U = "a" | "b";"#, &[r#""a""#, r#""b""#][..]),
    ] {
        check_replayed_signature(src, |view| {
            let ty = TypeId(view.head_opt(head::TY).ok_or("missing alias")?);
            assert!(view.pats.is_empty(), "{src}");
            check_union_members(view, ty, members)
        })?;
    }
    check_replayed_signature("type U = Vec<A | B>;", |view| {
        let ty = TypeId(view.head_opt(head::TY).ok_or("missing Vec")?);
        let TypeRef::Path(path) = view.ty(ty).map_err(test_error)?
            else { return Err("expected Vec path".into()) };
        let path = view.path(path).map_err(test_error)?;
        let &[segment] = view.segments(path).map_err(test_error)?
            else { return Err("expected one segment".into()) };
        let args = body::Segment::decode(segment).map_err(test_error)?.args;
        let &[row] = view.rows(args).map_err(test_error)?
            else { return Err("expected one argument".into()) };
        let GenericArg::Type(inner) = GenericArg::decode(row).map_err(test_error)?
            else { return Err("expected a type argument".into()) };
        check_union_members(view, inner, &["A", "B"])
    })?;
    for src in ["type Record = { value: A | B };", "type Record = { ..A | B };"] {
        check_replayed_signature(src, |view| {
            let ty = TypeId(view.head_opt(head::TY).ok_or("missing record")?);
            let TypeRef::Record(fields) = view.ty(ty).map_err(test_error)?
                else { return Err(src.into()) };
            let &[row] = view.rows(fields).map_err(test_error)? else { return Err(src.into()) };
            let field = body::Field::decode(row).map_err(test_error)?;
            assert_eq!(field.name.is_some(), src.contains("value"));
            check_union_members(view, field.ty, &["A", "B"])
        })?;
    }
    for src in ["struct S { v: A | B }", "enum E { V(A | B) }"] {
        check_replayed_signature(src, |view| {
            let &[row] = view.rows(view.list(head::FIELDS)).map_err(test_error)?
                else { return Err("expected one field or variant".into()) };
            let field = if src.starts_with("enum") {
                let variant = body::Variant::decode(row).map_err(test_error)?;
                let &[field] = view.rows(variant.fields).map_err(test_error)?
                    else { return Err("expected one variant field".into()) };
                field
            } else {
                row
            };
            let ty = body::Field::decode(field).map_err(test_error)?.ty;
            check_union_members(view, ty, &["A", "B"])
        })?;
    }
    check_replayed_body("fn f() { let x: 1u8 | 2u8; }", |view| {
        let &[row] = view.stmts else { return Err("expected one statement".into()) };
        let body::Stmt::Let { pat, ty: Some(ty), .. } = body::Stmt::decode(row).map_err(test_error)?
            else { return Err("expected a typed let".into()) };
        assert_eq!(view.pats.len(), 1);
        assert_eq!(pat, body::PatId(0));
        assert!(matches!(view.pat(pat).map_err(test_error)?, body::Pat::Bind { .. }));
        assert_eq!(view.types.len(), 1);
        check_union_members(view, ty, &["1u8", "2u8"])
    })?;
    let src = "fn f(x: A | B) -> C | D { let y: i32 | String = x; y }";
    check_replayed_signature(src, |view| {
        let &[row] = view.rows(view.list(head::PARAMS)).map_err(test_error)?
            else { return Err("expected one parameter".into()) };
        let param = body::Param::decode(row).map_err(test_error)?;
        check_union_members(view, param.ty.ok_or("missing parameter type")?, &["A", "B"])?;
        let ret = TypeId(view.head_opt(head::TY).ok_or("missing return type")?);
        check_union_members(view, ret, &["C", "D"])
    })?;
    check_replayed_body(src, |view| {
        let &row = view.stmts.first().ok_or("missing let statement")?;
        let body::Stmt::Let { ty: Some(ty), .. } = body::Stmt::decode(row).map_err(test_error)?
            else { return Err("expected a typed let".into()) };
        check_union_members(view, ty, &["i32", "String"])
    })
}

#[test]
fn callable_returns_own_the_union_and_keep_the_effect_row() -> Result<(), std::string::String> {
    use body::{Segment, TypeId, TypeRef, head};

    for (src, members, effect) in [
        ("type F = fn[&]() -> A | B / e;", ["A", "B"], Some("e")),
        ("type G = fn() -> A | B / {io};", ["A", "B"], Some("io")),
        ("type H = fn() -> 1 | 2;", ["1", "2"], None),
        ("type I = Fn() -> A | B / e;", ["A", "B"], Some("e")),
    ] {
        check_replayed_signature(src, |view| {
            let ty = TypeId(view.head_opt(head::TY).ok_or("missing callable")?);
            let callable = view.ty(ty).map_err(test_error)?;
            let (ret, effects) = if src.contains("Fn(") {
                let TypeRef::Path(path) = callable else { return Err(src.into()) };
                let path = view.path(path).map_err(test_error)?;
                let &[row] = view.segments(path).map_err(test_error)? else { return Err(src.into()) };
                (Segment::decode(row).map_err(test_error)?.ty, view.callable_path_effect_row(row).map_err(test_error)?)
            } else {
                let TypeRef::FnPtr { ret, effects, .. } = callable else { return Err(src.into()) };
                (ret, effects.map(|row| view.effect_row(row)).transpose().map_err(test_error)?)
            };
            check_union_members(view, ret.ok_or("missing output")?, &members)?;
            assert_eq!(effects.is_some(), effect.is_some(), "{src}");
            if let Some(row) = effects {
                assert!(row.is_slash);
                let &[entry] = view.rows(row.entries).map_err(test_error)? else { return Err(src.into()) };
                let entry = view.effect_entry(entry).map_err(test_error)?;
                assert_eq!(Some(view.name_text(entry.name).map_err(test_error)?), effect);
            }
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn alias_refinements_keep_predicates_separate_from_generic_bounds() -> Result<(), std::string::String> {
    use body::{TypeId, TypeRef, head};

    for (src, base_name, expected) in [
        ("type Positive = i32 where self > 0;", "i32", "self > 0"),
        ("type Enabled = bool where !p;", "bool", "!p"),
        ("type Port = u16 where 1 <= p;", "u16", "1 <= p"),
        ("type Port = u16 where p >= 1;", "u16", "p >= 1"),
        ("type Port = u16 where |p| p >= 1;", "u16", "|p| p >= 1"),
        ("type Port = u16 is where p >= 1;", "u16", "p >= 1"),
    ] {
        check_replayed_signature(src, |view| {
            assert_eq!(view.list(head::WHERE).len, 0);
            let ty = TypeId(view.head_opt(head::TY).ok_or("missing refined alias")?);
            let TypeRef::Refined { base, pred } = view.ty(ty).map_err(test_error)?
                else { return Err("expected refinement".into()) };
            let range = view.type_range(base).map_err(test_error)?;
            assert_eq!(view.text_at(range).map_err(test_error)?, base_name);
            let predicate = view.refinement_pred(pred).map_err(test_error)?;
            assert_eq!(view.text_at(predicate.pred).map_err(test_error)?, expected);
            Ok(())
        })?;
    }
    check_replayed_signature("type Port = u16 is 1..=65535;", |view| {
        let ty = TypeId(view.head_opt(head::TY).ok_or("missing pattern alias")?);
        let TypeRef::Pat { pat: body::TyPat::Of(pat), .. } = view.ty(ty).map_err(test_error)?
            else { return Err("expected pattern type".into()) };
        assert!(matches!(view.pat(pat).map_err(test_error)?, body::Pat::Range { inclusive: true, .. }));
        Ok(())
    })?;
    for src in [
        "type Alias<T> = T where T: Copy;",
        "type Alias<'a, T> = &'a T where T: 'a;",
        "type Alias<T> = T where for<'a> T: Trait<'a>;",
        "type Alias<T> = T where [u8; N]: Sized;",
        "type Alias<T> = T where <T as Tr>::Item: Copy;",
        "type Alias<T> where T: Copy = T;",
    ] {
        check_replayed_signature(src, |view| {
            let ty = TypeId(view.head_opt(head::TY).ok_or("missing alias type")?);
            assert!(matches!(view.ty(ty).map_err(test_error)?, TypeRef::Path(_) | TypeRef::Ref { .. }));
            assert_eq!(view.list(head::WHERE).len, 1, "{src}");
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn alias_predicates_and_bounds_affect_signature_fingerprints() -> Result<(), ParseError> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for (alias, before, after) in [
            ("Positive = i32", "self > 0", "self > 1"),
            ("Enabled = bool", "!p", "!q"),
            ("Port = u16", "1 <= p", "2 <= p"),
            ("Port = u16", "p >= 1", "p >= 2"),
            ("Port = u16", "|p| p >= 1", "|p| p > 1"),
            ("Alias<T> = T", "T: Copy", "T: Clone"),
            ("Alias<'a, T> = &'a T", "T: 'a", "T: 'static"),
            ("Alias<T> = T", "for<'a> T: Trait<'a>", "for<'a> T: Other<'a>"),
            ("Alias<T> = T", "[u8; N]: Sized", "[u8; M]: Sized"),
            ("Alias<T> = T", "<T as Tr>::Item: Copy", "<T as Tr>::Item: Clone"),
        ] {
            let signature = |predicate: &str| {
                let src = std::format!("type {alias} where {predicate};");
                let file = guard(lower_file(src.as_bytes(), Edition::CURRENT, Extensions::BLAZE_2027)?, alloc);
                assert_eq!(file.view().outline().errors().count(), 0, "{src}");
                Ok::<_, ParseError>(file.view().item_sig_hash_typed(0))
            };
            assert_ne!(signature(before)?, signature(after)?, "{alias}");
        }
    }
    Ok(())
}

#[cfg(panic = "unwind")]
#[test]
fn unwinding_fill_releases_partial_file() {
    use blaze_own::{Erased, testing::{Counting, heap}};
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

    let counting = Counting::new(heap().alloc());
    let owner = Erased::new(&counting);
    let alloc = owner.handle();
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        with alloc = alloc {
            let file = ZirFile::empty(Edition::Edition2024, Extensions::NONE, VerificationEnabled::Disabled);
            let result = lower::fill_file(file, |file| {
                with alloc = alloc {
                    file.strings.push(b'x');
                    file.line_starts.push(0);
                }
                resume_unwind(std::boxed::Box::new("fill interrupted"))
            });
            drop(guard(result, alloc));
        }
    }));
    assert!(matches!(outcome, Err(payload) if payload.downcast_ref::<&str>() == Some(&"fill interrupted")));
    counting.assert_empty();
}

#[test]
fn outline_scratch_and_discarded_results_release_their_own_allocations() {
    use blaze_own::{Erased, testing::{Counting, heap}};

    let working = Counting::new(heap().alloc());
    let output = Counting::new(heap().alloc());
    let scratch_heap = Erased::new(&working);
    let results = Erased::new(&output);
    {
        let mut scratch = file_items::OutlineScratch::new_in(scratch_heap.handle());
        for source in ["fn a() {}", "struct B { x: usize, y: bool } fn c() {}", "fn broken("] {
            let outline = scratch.outline(source, blaze_surface::Edition::E2021, results.handle());
            assert!(output.live() > 0);
            drop(outline);
            output.assert_empty();
        }
        assert!(working.live() > 0);
    }
    working.assert_empty();

    // The first header fails after collecting parameters. The second is
    // discarded without ever borrowing the returned parameter list.
    with alloc = results.handle() {
        assert!(impl_header("impl<T,", blaze_surface::Edition::E2021).is_err());
        output.assert_empty();
        assert!(impl_header("impl<T> Trait for T", blaze_surface::Edition::E2021).is_ok());
        output.assert_empty();
    }
}

struct TestCfg;
impl body::Cfg for TestCfg {
    fn atom(&mut self, _: &str, _: Option<&str>) -> body::CfgAnswer {
        body::CfgAnswer::Yes
    }
}

#[test]
fn verification_gate_reads_tokens_in_leading_attributes() {
    for src in [
        "# ! [ feature(/* opt-in */ blaze_verify, other) ]",
        "#![doc = \"[\"] #![feature(blaze_verify)]",
        "#!/usr/bin/env blaze\n#![feature(blaze_verify)]",
        "#![blaze::edition /* release */ = \"2026.11\"]",
    ] {
        assert_eq!(detect_verification_enabled(src), VerificationEnabled::Enabled, "{src}");
    }
    for src in [
        "#![feature(other /* , blaze_verify, */)]",
        "#![doc = \"#![feature(blaze_verify)]\"]",
        "#![feature(blaze_verify)",
    ] {
        assert_eq!(detect_verification_enabled(src), VerificationEnabled::Disabled, "{src}");
    }
}

#[test]
fn verification_is_inherited_by_deferred_bodies_and_record_replay() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    for src in [
        "#![feature(blaze_verify)]\nfn f() { ghost { 1 } proof {} }",
        "#![blaze::edition = \"2026.11\"]\nfn f() { ghost { 1 } proof {} }",
        "/* header */ #![no_std] #![feature(other, blaze_verify,)] fn f() { ghost { 1 } proof {} }",
    ] {
        assert_eq!(detect_verification_enabled(src), VerificationEnabled::Enabled);
        with alloc = alloc {
            let file = guard(outline(src, Edition::CURRENT).map_err(test_error)?, alloc);
            let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
            let view = ZirView::read(&bytes).map_err(test_error)?;
            assert_eq!(view.outline().verification(), VerificationEnabled::Enabled);
            let lowered = view.lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc)
                .map_err(test_error)?;
            let body = lowered.view();
            assert!(body.verification().is_enabled());
            assert!(body.diags.is_empty(), "{:?}", body.diags);
            for expected in [body::BlockKind::Ghost, body::BlockKind::Proof] {
                assert!(body.exprs.iter().any(|&row| {
                    matches!(body::Expr::decode(row), Ok(body::Expr::Block { kind, .. }) if kind == expected)
                }));
            }
        }
    }
    for src in [
        "#[feature(blaze_verify)]", "#![feature(blaze_verify_extra)]",
        "// #![feature(blaze_verify)]", "fn f() {} #![feature(blaze_verify)]",
        "#![blaze::edition = \"unknown\"]",
    ] {
        assert_eq!(detect_verification_enabled(src), VerificationEnabled::Disabled);
    }
    Ok(())
}

#[test]
fn item_hashes_include_inherited_verification_with_identical_item_bytes() -> Result<(), std::string::String> {
    let text = "fn f() { 42; }";
    let alloc = blaze_own::testing::heap().alloc();
    let parse = |gate: VerificationEnabled| {
        let outline = file_items::outline_with_syntax(
            text, body::Edition::E2024, Bodies::Skipped, Extensions::NONE, gate, alloc,
        );
        let item = &outline.items()[0];
        let file = with alloc = alloc {
            guard(lower::parse(text, Edition::Edition2024, Extensions::NONE, gate, true)
                .map_err(test_error)?, alloc)
        };
        let fingerprint = file.view().item_fingerprint(0);
        Ok::<_, std::string::String>((
            outline.surface(), item.hash, item.signature_hash, fingerprint.sig_hash, fingerprint.body_hash,
        ))
    };
    let a = parse(VerificationEnabled::Disabled)?;
    let b = parse(VerificationEnabled::Enabled)?;
    assert_ne!(a.0, b.0);
    assert_ne!(a.1, b.1);
    assert_ne!(a.2, b.2);
    assert_ne!(a.3, b.3);
    assert_ne!(a.4, b.4);
    Ok(())
}

#[test]
fn expanding_begins_once_for_lexed_and_folded_paths() -> Result<(), std::string::String> {
    struct Begins(u32);
    impl body::Expand for Begins {
        fn begin_body(&mut self) {
            self.0 += 1;
        }

        fn expand_body<'out>(
            &mut self, _: body::BodyCall<'_>, _: &mut dyn body::Cfg, _: &mut body::BodyOut<'out>,
        ) -> body::Expansion using alloc: Alloc<'out> {
            panic!("a path is not a macro call")
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    for text in ["fn f() { crate::value }", "fn f() { $crate::value }"] {
        let mut begins = Begins(0);
        let plain = body::lower_body(text, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc).map_err(test_error)?;
        let expanded = body::lower_body_expanding_with_extensions(
            text, body::Edition::E2024, Extensions::RECORDS, &mut TestCfg, &mut body::NoModule, &mut begins, alloc,
        ).map_err(test_error)?;
        assert_eq!(begins.0, 1);
        let (a, b) = (plain.view(), expanded.view());
        assert!(a.diags.is_empty());
        assert!(!a.paths.is_empty());
        assert_eq!(a.head, b.head);
        assert_eq!(a.diags, b.diags);
        assert_eq!(a.exprs, b.exprs);
        assert_eq!(a.paths, b.paths);
        assert_eq!(a.names, b.names);
        assert_eq!(a.ids, b.ids);
        assert_eq!(a.rows, b.rows);
        for i in 0..u32::try_from(a.rows.len()).map_err(test_error)? {
            assert_eq!(a.row_range(i), b.row_range(i));
        }
    }
    Ok(())
}

#[test]
fn blaze_edition_records_lower_from_deferred_bodies() -> Result<(), std::string::String> {
    use body::{Expr, FieldInit, StructBase};

    let alloc = blaze_own::testing::heap().alloc();
    let extensions = parser::BlazeEdition::Blaze2026_11.default_extensions();
    let file = guard(with alloc = alloc {
        lower_file(
            br#"fn literals(a: u32, b: &str, base: ()) {
                    .{ a: 1, b: "hi" };
                    .{ a, b };
                    .{ a: 1, ..base };
                    .{ .. };
                    .{};
                    { a: 1 };
                }"#,
            Edition::Edition2024,
            extensions,
        )
    }.map_err(test_error)?, alloc);
    let lowered = file.lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    let view = lowered.view();
    assert!(view.diags.is_empty(), "{:?}", view.diags);
    let mut records = view.exprs.iter().filter_map(|&row| match Expr::decode(row) {
        Ok(Expr::Record { fields, base }) => Some(Ok((fields, base))),
        Ok(_) => None,
        Err(error) => Some(Err(error)),
    });
    for (names, shorthand, rest) in [
        (&["a", "b"][..], false, ""),
        (&["a", "b"][..], true, ""),
        (&["a"][..], false, "base"),
        (&[][..], false, ".."),
        (&[][..], false, ""),
        (&["a"][..], false, ""),
    ] {
        let (fields, base) = records.next().transpose().map_err(test_error)?.ok_or("record expression")?;
        assert_eq!(usize::try_from(fields.len).map_err(test_error)?, names.len());
        if !names.is_empty() {
            for (&row, expected_name) in view.rows(fields).map_err(test_error)?.iter().zip(names) {
                let field = FieldInit::decode(row).map_err(test_error)?;
                assert_eq!(view.name_text(field.name).map_err(test_error)?, *expected_name);
                assert_eq!(field.shorthand, shorthand);
            }
        }
        match base {
            StructBase::None => assert_eq!(rest, ""),
            StructBase::Defaults => assert_eq!(rest, ".."),
            StructBase::Expr(id) => {
                assert_eq!(rest, "base");
                assert_eq!(view.text_at(view.expr_range(id).map_err(test_error)?).map_err(test_error)?, "base");
            }
            StructBase::Spreads(list) => return Err(std::format!("unexpected record spreads: {list:?}")),
        }
    }
    assert!(records.next().transpose().map_err(test_error)?.is_none());
    drop(lowered);
    Ok(())
}

#[test]
fn blaze_edition_inferred_enum_variants_lower_to_zir() -> Result<(), std::string::String> {
    use body::{Expr, FieldInit, FieldPat, InferredVariantPat, Pat, StructBase};

    let alloc = blaze_own::testing::heap().alloc();
    let extensions = parser::BlazeEdition::Blaze2026_11.default_extensions();
    let file = guard(with alloc = alloc {
        lower_file(
            br#"fn variants(mode: Mode) -> u32 {
                let _ = .Precompiled;
                let _ = .Some(42);
                let _ = .Standalone { link: .Incremental };
                match mode {
                    .Jit => 1,
                    .Some(x) => x,
                    .Standalone { link } => link,
                }
            }"#,
            Edition::Edition2024,
            extensions,
        )
    }
    .map_err(test_error)?, alloc);
    let lowered = file
        .lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    let view = lowered.view();
    assert!(view.diags.is_empty(), "{:?}", view.diags);

    let mut expr_variants = view.exprs.iter().filter_map(|&row| match Expr::decode(row) {
        Ok(Expr::InferredVariant { name, fields, base }) => Some(
            view.name_text(name).map(|text| (text, fields, base)).map_err(test_error)
        ),
        Ok(_) => None,
        Err(error) => Some(Err(test_error(error))),
    });
    // .Precompiled (unit)
    let (n0, f0, b0) = expr_variants.next().transpose()?.ok_or("unit variant")?;
    assert_eq!((n0, f0, b0), ("Precompiled", None, StructBase::None));
    // .Some (tuple callee of Call)
    let (n1, f1, b1) = expr_variants.next().transpose()?.ok_or("tuple variant callee")?;
    assert_eq!((n1, f1, b1), ("Some", None, StructBase::None));
    // .Incremental (nested inside .Standalone { link: .Incremental })
    let (n2, f2, b2) = expr_variants.next().transpose()?.ok_or("nested field variant")?;
    assert_eq!((n2, f2, b2), ("Incremental", None, StructBase::None));
    // .Standalone { link: .Incremental }
    let (n3, f3, b3) = expr_variants.next().transpose()?.ok_or("struct variant")?;
    assert_eq!(n3, "Standalone");
    assert_eq!(b3, StructBase::None);
    let flist = f3.ok_or("struct variant fields")?;
    assert_eq!(flist.len, 1);
    let fi = FieldInit::decode(view.rows(flist).map_err(test_error)?[0]).map_err(test_error)?;
    assert_eq!(view.name_text(fi.name).map_err(test_error)?, "link");
    assert!(expr_variants.next().transpose()?.is_none());

    let mut pat_variants = view.pats.iter().filter_map(|&row| match Pat::decode(row) {
        Ok(Pat::InferredVariant { name, kind }) => Some(
            view.name_text(name).map(|text| (text, kind)).map_err(test_error)
        ),
        Ok(_) => None,
        Err(error) => Some(Err(test_error(error))),
    });
    assert_eq!(pat_variants.next().transpose()?, Some(("Jit", InferredVariantPat::Unit)));
    let tuple = pat_variants.next().transpose()?;
    let Some(("Some", InferredVariantPat::Tuple { elems, rest: None })) = tuple else {
        return Err(std::format!("expected tuple variant pat, got {tuple:?}"));
    };
    assert_eq!(elems.len, 1);
    let record = pat_variants.next().transpose()?;
    let Some(("Standalone", InferredVariantPat::Struct { fields, rest: false })) = record else {
        return Err(std::format!("expected struct variant pat, got {record:?}"));
    };
    assert_eq!(fields.len, 1);
    let fp = FieldPat::decode(view.rows(fields).map_err(test_error)?[0]).map_err(test_error)?;
    assert_eq!(view.name_text(fp.name).map_err(test_error)?, "link");
    assert!(pat_variants.next().transpose()?.is_none());
    drop(lowered);
    Ok(())
}

#[test]
fn regex_patterns_lower_to_zir_and_round_trip() -> Result<(), std::string::String> {
    use body::Pat;

    let alloc = blaze_own::testing::heap().alloc();
    let extensions = parser::BlazeEdition::Blaze2026_11.default_extensions();
    let src = r##"fn route(path: &str) -> u32 {
        match path {
            re".*\.tar\.gz" => 1,
            re"/v(?<ver>[0-9]+)" => 2,
            re#"/quoted/"x""# => 3,
            _ => 0,
        }
    }"##;

    let lowered = body::lower_body_with_extensions(
        src,
        body::Edition::E2024,
        extensions,
        &mut TestCfg,
        &mut body::NoModule,
        alloc,
    )
    .map_err(test_error)?;
    let view = lowered.view();
    assert!(view.diags.is_empty(), "unexpected diagnostics: {:?}", view.diags);

    let mut regex_pats = view.pats.iter().filter_map(|&row| match Pat::decode(row) {
        Ok(Pat::Regex { pattern, hashes }) => {
            // Verify encode/decode round-trip on the decoded form directly.
            let encoded = Pat::Regex { pattern, hashes }.encode();
            assert_eq!(Pat::decode(encoded), Ok(Pat::Regex { pattern, hashes }));
            Some(view.name_text(pattern).map(|text| (text, hashes)).map_err(test_error))
        }
        Ok(_) => None,
        Err(error) => Some(Err(test_error(error))),
    });

    assert_eq!(regex_pats.next().transpose()?, Some((r".*\.tar\.gz", 0)));
    assert_eq!(regex_pats.next().transpose()?, Some((r"/v(?<ver>[0-9]+)", 0)));
    assert_eq!(regex_pats.next().transpose()?, Some((r#"/quoted/"x""#, 1)));
    assert_eq!(regex_pats.next().transpose()?, None);
    Ok(())
}

#[test]
fn signature_flags_and_parameter_rows_keep_source_order() -> Result<(), std::string::String> {
    use body::{Param, head, machine::sig};

    let alloc = blaze_own::testing::heap().alloc();
    let signature = body::lower_signature(
        r#"pub extern "C" fn send<T>(x: T, ...) -> T where T: Copy { x }"#,
        body::Edition::E2024, &mut TestCfg, alloc,
    ).map_err(test_error)?;
    let view = signature.view();
    assert_eq!(view.head[head::FLAGS], sig::EXTERN | sig::VARIADIC | sig::HAS_BODY);
    assert_eq!(view.list(head::GENERICS).len, 1);
    assert_eq!(view.list(head::WHERE).len, 1);
    let params = view.rows(view.list(head::PARAMS)).map_err(test_error)?;
    assert_eq!(params.len(), 2);
    assert!(!Param::decode(params[0]).map_err(test_error)?.variadic);
    assert!(Param::decode(params[1]).map_err(test_error)?.variadic);

    let merged = body::lower_signature_with_extensions(
        "fn f(x: u8) using cap: u8 { x }", body::Edition::E2024,
        parser::BlazeEdition::Blaze2026_11.default_extensions(), &mut TestCfg, alloc,
    ).map_err(test_error)?;
    let view = merged.view();
    let params = view.list(head::PARAMS);
    assert_eq!(params.len, 2);
    let rows = view.rows(params).map_err(test_error)?;
    assert!(!Param::decode(rows[0]).map_err(test_error)?.is_using);
    assert!(Param::decode(rows[1]).map_err(test_error)?.is_using);
    // Both original lists stay in the columns before the merged list.
    for i in 0..2 {
        let copy = params.start + i;
        let copied_row = view.rows[usize::try_from(copy).map_err(test_error)?];
        let copied_range = view.row_range(copy).map_err(test_error)?;
        let mut found = false;
        for j in 0..params.start {
            if view.rows[usize::try_from(j).map_err(test_error)?] == copied_row
                && view.row_range(j).map_err(test_error)? == copied_range
            {
                found = true;
                break;
            }
        }
        assert!(found);
    }
    Ok(())
}

#[test]
fn associated_items_keep_source_ranges_out_of_rows() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let signature = body::lower_signature(
        "trait T { type X; const K: u8; fn f(); }",
        body::Edition::E2024, &mut TestCfg, alloc,
    ).map_err(test_error)?;
    let view = signature.view();
    let items = view.list(body::head::ITEMS);
    assert_eq!(items.len, 3);
    let expected = ["type X;", "const K: u8;", "fn f();"];
    for (i, &row) in view.rows(items).map_err(test_error)?.iter().enumerate() {
        let item = view.local_item(row).map_err(test_error)?;
        assert_eq!(view.text_at(item.range).map_err(test_error)?, "");
        let range = view.row_range(items.start + u32::try_from(i).map_err(test_error)?).map_err(test_error)?;
        assert_eq!(view.text_at(range).map_err(test_error)?, expected[i]);
    }
    Ok(())
}

#[test]
fn pattern_reads_distinguish_module_and_block_constants() -> Result<(), std::string::String> {
    use body::{Pat, PatId, ValueName, ValueNames, block_uses};

    struct Answers(usize);
    impl ValueNames for Answers {
        fn value_name(&mut self, name: &str) -> ValueName {
            assert_eq!(name, ["K", "other"][self.0]);
            self.0 += 1;
            if name == "K" { ValueName::Const } else { ValueName::Nothing }
        }

        fn value_name_by_uses(
            &mut self, _: &body::ZirBodyView<'_>, name: &str,
            uses: &[block_uses::BlockUse<'_>], _: &[&str],
        ) -> Option<ValueName> {
            assert_eq!(uses.len(), 1);
            assert_eq!(uses[0].text, "use m::K;");
            (name == "K").then_some(ValueName::Const)
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    for (text, start, imported) in [
        ("fn f() { match 1 { K => 0, other => other } }", 0, false),
        ("fn f() { const K: u8 = 1; match 1 { K => 0, other => other } }", 1, false),
        ("fn f() { use m::K; match 1 { K => 0, other => other } }", 1, true),
    ] {
        let mut answers = Answers(start);
        let lowered = body::lower_body(text, body::Edition::E2024, &mut TestCfg, &mut answers, alloc)
            .map_err(test_error)?;
        let view = lowered.view();
        assert_eq!(answers.0, 2);
        if imported {
            assert_eq!(view.value_reads.len(), 3);
            assert_eq!(view.value_reads[0].flags, block_uses::BY_USES);
            assert_eq!(view.value_reads[1].flags, block_uses::BY_USES | block_uses::UNBOUND);
            assert_eq!(view.value_reads[2].flags, 0);
        } else {
            assert_eq!(view.value_reads.len(), 2 - start);
        }
        assert!(with alloc = alloc { block_uses::reads_hold(&view, &mut Answers(start)) }.map_err(test_error)?);
        let mut reads = view.value_reads().map(|read| {
            let (name, answer) = read.map_err(test_error)?;
            view.name_text(name).map(|text| (text, answer)).map_err(test_error)
        });
        if start == 0 {
            assert_eq!(reads.next().transpose()?, Some(("K", ValueName::Const)));
        }
        assert_eq!(reads.next().transpose()?, Some(("other", ValueName::Nothing)));
        assert_eq!(reads.next().transpose()?, None);
        assert!(matches!(view.pat(PatId(0)).map_err(test_error)?, Pat::Path(_)));
    }
    Ok(())
}

#[test]
fn or_pattern_activates_first_binding_over_outer_local() -> Result<(), std::string::String> {
    use body::{Expr, Pat, PatId};

    let alloc = blaze_own::testing::heap().alloc();
    let lowered = body::lower_body(
        "fn f(x: u8) { match 0 { A(x) | B(x) => x } }",
        body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc,
    ).map_err(test_error)?;
    let view = lowered.view();
    let mut bindings = (0..u32::try_from(view.pats.len()).map_err(test_error)?).filter_map(|i| {
        let id = PatId(i);
        match view.pat(id) {
            Ok(Pat::Bind { shadows, .. }) => Some(Ok((id, shadows))),
            Ok(_) => None,
            Err(error) => Some(Err(error)),
        }
    });
    let (outer, _) = bindings.next().transpose().map_err(test_error)?.ok_or("outer binding")?;
    let (first, shadow) = bindings.next().transpose().map_err(test_error)?.ok_or("first binding")?;
    assert_eq!(shadow, Some(outer));
    assert_eq!(bindings.next().transpose().map_err(test_error)?.ok_or("second binding")?.1, None);
    let resolved = view.exprs.iter().find_map(|&row| match Expr::decode(row) {
        Ok(Expr::Local { pat, .. }) => Some(Ok(pat)),
        Ok(_) => None,
        Err(error) => Some(Err(error)),
    }).transpose().map_err(test_error)?;
    assert_eq!(resolved, Some(first));
    Ok(())
}

#[test]
fn qualified_path_keeps_absolute_prefix_arguments_and_ranges() -> Result<(), std::string::String> {
    use body::{Expr, Segment};

    let alloc = blaze_own::testing::heap().alloc();
    let lowered = body::lower_body(
        "fn f() { ::a::b::c::d::e::f::g::<u8>::h::i::j::k::l::m::n::o::p }",
        body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc,
    ).map_err(test_error)?;
    let view = lowered.view();
    let path = view.exprs.iter().find_map(|&row| match Expr::decode(row) {
        Ok(Expr::Path(p)) => Some(view.path(p)),
        Ok(_) => None,
        Err(error) => Some(Err(error)),
    }).transpose().map_err(test_error)?.ok_or("qualified path")?;
    assert!(path.absolute);
    let segments = view.segments(path).map_err(test_error)?;
    assert_eq!(segments.len(), 16);
    for (i, row) in segments.iter().enumerate() {
        let segment = Segment::decode(*row).map_err(test_error)?;
        let name = view.name_text(segment.name.ok_or("segment name")?).map_err(test_error)?;
        assert_eq!(name, &"abcdefghijklmnop"[i..i + 1]);
        assert_eq!(segment.has_args, i == 6);
        assert_eq!(segment.args.len, if i == 6 { 1 } else { 0 });
        let range = view.row_range(path.segments.start + u32::try_from(i).map_err(test_error)?).map_err(test_error)?;
        let expected = match i {
            0 => "::a",
            6 => "g::<u8>",
            _ => name,
        };
        assert_eq!(view.text_at(range).map_err(test_error)?, expected);
    }
    Ok(())
}

#[test]
fn comptime_pair_keeps_header_paths_and_body_across_outlining() -> Result<(), std::string::String> {
    use body::{Expr, ExprId, Param, Segment, TypeId, TypeRef, head, machine::sig};

    let alloc = blaze_own::testing::heap().alloc();
    let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
    let text = "#[allow(dead_code)] pub comptime fn Pair(T: type, U: type) -> type { type::struct_from(.{ first: T, second: U }) }";
    let signature = body::lower_signature_with_extensions(
        text, body::Edition::E2024, ext, &mut TestCfg, alloc,
    ).map_err(test_error)?;
    let sig_view = signature.view();
    assert!(sig_view.diags.is_empty(), "{:?}", sig_view.diags);
    assert!(sig_view.unhandled.is_empty());
    assert_eq!(sig_view.vis(), body::Vis::Pub);
    assert_eq!(sig_view.list(head::ATTRS).len, 1);
    let flags = sig_view.head[head::FLAGS];
    assert_eq!(flags & (sig::COMPTIME | sig::HAS_BODY), sig::COMPTIME | sig::HAS_BODY);
    let rows = sig_view.rows(sig_view.list(head::PARAMS)).map_err(test_error)?;
    assert_eq!(rows.len(), 2);
    let check_type = |id| -> Result<(), std::string::String> {
        let TypeRef::Path(path) = sig_view.ty(id).map_err(test_error)? else {
            return Err("expected metatype path".into());
        };
        let path = sig_view.path(path).map_err(test_error)?;
        let [seg] = sig_view.segments(path).map_err(test_error)? else {
            return Err("expected single type segment".into());
        };
        let name = Segment::decode(*seg).map_err(test_error)?.name.ok_or("missing segment name")?;
        assert_eq!(sig_view.name_text(name).map_err(test_error)?, "type");
        let range = sig_view.type_range(id).map_err(test_error)?;
        assert_eq!(sig_view.text_at(range).map_err(test_error)?, "type");
        Ok(())
    };
    for (&row, name) in rows.iter().zip(["T", "U"]) {
        let param = Param::decode(row).map_err(test_error)?;
        assert!(!param.flags.is_comptime());
        let pat = param.pat.ok_or("missing parameter pattern")?;
        let range = sig_view.pat_range(pat).map_err(test_error)?;
        assert_eq!(sig_view.text_at(range).map_err(test_error)?, name);
        check_type(param.ty.ok_or("missing parameter type")?)?;
    }
    check_type(TypeId(sig_view.head_opt(head::TY).ok_or("missing return type")?))?;

    let lowered = body::lower_body_with_extensions(
        text, body::Edition::E2024, ext, &mut TestCfg, &mut body::NoModule, alloc,
    ).map_err(test_error)?;
    let direct = lowered.view();
    assert!(direct.diags.is_empty(), "{:?}", direct.diags);
    assert!(direct.unhandled.is_empty());
    assert_ne!(direct.head[head::FLAGS] & sig::COMPTIME, 0);
    assert_eq!(direct.body().ok_or("missing Pair body")?.1.len(), 2);
    let mut record = false;
    let mut call = false;
    for i in 0..u32::try_from(direct.exprs.len()).map_err(test_error)? {
        let expr = direct.expr(ExprId(i)).map_err(test_error)?;
        assert!(!matches!(expr, Expr::Missing));
        record |= matches!(expr, Expr::Record { fields, .. } if fields.len == 2);
        call |= matches!(expr, Expr::Call { args, .. } if args.len == 1);
    }
    assert!(record && call);

    for bodies in [Bodies::Parsed, Bodies::Skipped] {
        let surface = file_items::outline_with_extensions(text, body::Edition::E2024, bodies, ext, alloc);
        assert!(surface.errors().is_empty(), "{:?}", surface.errors());
        let [pair] = surface.items() else { return Err("expected one function".into()) };
        assert_eq!(pair.name.ok_or("missing function name")?.of(text), "Pair");
        assert_eq!(pair.visibility, blaze_surface::WrittenVis::Pub);
        assert_eq!(surface.attrs(pair).len(), 1);
        let (header, _) = text.split_once(" {").ok_or("missing Pair body delimiter")?;
        assert_eq!(pair.signature.of(text).trim_end(), header);
        let lazy = bodies == Bodies::Skipped;
        let file = with alloc = alloc {
            let parsed = lower::parse(text, Edition::CURRENT, ext, VerificationEnabled::Disabled, lazy);
            guard(parsed.map_err(test_error)?, alloc)
        };
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        let item = view.outline().children(None).next().ok_or("missing Pair item")?;
        assert_eq!(item.kind(), ItemKind::Fn);
        assert_eq!(item.name(), Some("Pair"));
        assert_eq!(item.flags() & item_flags::LAZY_BODY != 0, lazy);
        assert_eq!(item.flags() & item_flags::HAS_INNER_ITEMS, 0);
        assert!(item.exports_body());
        let root = usize::try_from(view.item_sig_range[0].start).map_err(test_error)?;
        let expected = inst_flags::PUBLIC | inst_flags::COMPTIME;
        assert_eq!(view.flags[root] & expected, expected);
        assert_eq!(view.raw_tokens.iter().filter(|&&w| word_kind(w) == SyntaxKind::TYPE_KW).count(), 4);
        let sig = view.lower_item_signature(0, &mut TestCfg, alloc).map_err(test_error)?;
        assert_eq!(sig.view().head, sig_view.head);
        assert_eq!(sig.view().rows, sig_view.rows);
        assert_eq!(sig.view().types, sig_view.types);
        let body = view.lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc).map_err(test_error)?;
        assert!(body.view().diags.is_empty());
        assert_eq!(body.view().head, direct.head);
        assert_eq!(body.view().exprs, direct.exprs);
    }
    Ok(())
}

#[test]
fn metatype_spelling_and_explicit_comptime_parameters_are_independent() -> Result<(), std::string::String> {
    use body::{Param, TypeId, TypeRef, head};
    let alloc = blaze_own::testing::heap().alloc();
    let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
    let src = "comptime fn Repeat(comptime T: type, comptime n: usize, comptime: u8) -> type { T }";
    let sig = body::lower_signature_with_extensions(src, body::Edition::E2024, ext, &mut TestCfg, alloc)
        .map_err(test_error)?;
    let view = sig.view();
    assert!(view.diags.is_empty(), "{:?}", view.diags);
    let params = view.rows(view.list(head::PARAMS)).map_err(test_error)?;
    assert_eq!(params.len(), 3);
    for (&row, (name, explicit)) in params.iter().zip([("type", true), ("usize", true), ("u8", false)]) {
        let p = Param::decode(row).map_err(test_error)?;
        assert_eq!(p.flags.is_comptime(), explicit);
        let range = view.type_range(p.ty.ok_or("missing parameter type")?).map_err(test_error)?;
        assert_eq!(view.text_at(range).map_err(test_error)?, name);
    }
    let ret = TypeId(view.head_opt(head::TY).ok_or("missing return type")?);
    let range = view.type_range(ret).map_err(test_error)?;
    assert_eq!(view.text_at(range).map_err(test_error)?, "type");
    for spelling in ["type", "Type", "r#type"] {
        let ty = body::lower_type_text(spelling, body::Edition::E2024, &mut TestCfg, alloc).map_err(test_error)?;
        let view = ty.view();
        let root = view.type_root().ok_or("missing type root")?;
        assert!(matches!(view.ty(root).map_err(test_error)?, TypeRef::Path(_)));
        let range = view.type_range(root).map_err(test_error)?;
        assert_eq!(view.text_at(range).map_err(test_error)?, spelling);
    }
    assert!(body::lower_type_text("type Other", body::Edition::E2024, &mut TestCfg, alloc).is_err());
    for src in [
        "comptime fn Id(x: [u8; 2], T: type) -> type { T }",
        "fn outer() -> ! { comptime fn Id(T: type) -> type { T } loop {} }",
    ] {
        let parsed = guard(with alloc = alloc { ZirFile::parse(src) }, alloc);
        assert!(parsed.is_ok(), "{src}");
    }
    Ok(())
}

#[test]
fn comptime_body_edits_invalidate_callers_but_aliases_stay_items() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let hash = |text: &str| -> Result<_, std::string::String> {
        let file = with alloc = alloc { guard(ZirFile::parse(text).map_err(test_error)?, alloc) };
        assert_eq!(file.item_count(), 2);
        assert_eq!(file.item_name_text(1), "Alias");
        assert_eq!(file.item_kind[1], ItemKind::Type.byte());
        assert!(file.view().item_exports_body(0));
        Ok(file.item_sig_hash[0])
    };
    let first = hash("comptime fn Pair(T: type, U: type) -> type { T } type Alias = u8;")?;
    assert_ne!(first, hash("comptime fn Pair(T: type, U: type) -> type { U } type Alias = u8;")?);
    assert_eq!(first, hash("comptime fn Pair(T: type, U: type) -> type { /* trivia */ T } type Alias = u8;")?);
    // Keep metatype syntax enabled throughout, even after the function ends.
    let src = "comptime fn Id(T: type) -> type { T } type Alias = u8; \
               trait Tr { type Assoc; } impl Tr for Alias { type Assoc = u8; }";
    let ext = parser::BlazeEdition::Blaze2026_11.default_extensions();
    for lazy in [false, true] {
        let file = with alloc = alloc {
            let parsed = lower::parse(src, Edition::CURRENT, ext, VerificationEnabled::Disabled, lazy);
            guard(parsed.map_err(test_error)?, alloc)
        };
        assert_eq!(file.item_count(), 6);
        for (index, name, parent) in [(1usize, "Alias", None), (3, "Assoc", Some(2)), (5, "Assoc", Some(4))] {
            assert_eq!(file.item_kind[index], ItemKind::Type.byte());
            assert_eq!(file.item_name_text(index), name);
            assert_eq!(file.item_parent(u32::try_from(index).map_err(test_error)?), parent);
        }
    }
    for invalid in [
        "fn bad() { type::make(); }",
        "comptime fn Id(T: type) -> type { T } fn bad() { type::make(); }",
    ] {
        let file = guard(with alloc = alloc { ZirFile::parse(invalid) }, alloc);
        assert!(matches!(&*file, Err(ParseError::Syntax { .. })));
        let partial = with alloc = alloc {
            guard(lower::parse(invalid, Edition::CURRENT, Extensions::UNIQ, VerificationEnabled::Disabled, false), alloc)
        };
        assert!(matches!(&*partial, Err(ParseError::Syntax { .. })));
    }
    Ok(())
}

#[test]
fn pointer_qualifiers_do_not_enable_metatype_values_in_the_enclosing_body() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    for ext in [Extensions::NONE, Extensions::UNIQ] {
        with alloc = alloc {
            let valid = "fn good(f: comptime fn(type) -> type, g: fn(comptime x: u8)) {}";
            let parsed = guard(lower::parse(valid, Edition::CURRENT, ext, VerificationEnabled::Disabled, false), alloc);
            assert!(parsed.is_ok(), "{valid}");
            for src in [
                "fn bad(f: comptime fn()) { type::make(); }",
                "fn bad(f: fn(comptime x: u8)) { type::make(); }",
            ] {
                let eager = guard(lower::parse(src, Edition::CURRENT, ext, VerificationEnabled::Disabled, false), alloc);
                assert!(matches!(&*eager, Err(ParseError::Syntax { .. })), "{src}");
                let file = guard(lower_file(src.as_bytes(), Edition::CURRENT, ext).map_err(test_error)?, alloc);
                let slab = guard(file.lower_body(ItemIdx(0)), alloc);
                assert!(matches!(&*slab, Err(ParseError::Syntax { .. })), "{src}");
                let replay = file.lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc)
                    .map_err(test_error)?;
                let mut syntax = false;
                for diag in replay.view().diags() {
                    syntax |= diag.map_err(test_error)?.kind == body::DiagKind::Syntax;
                }
                assert!(syntax, "{src}");
            }
        }
    }
    Ok(())
}

#[test]
fn deferred_metatype_value_inherits_the_function_qualifier() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let src = "comptime fn Meta() -> type { type }";
    let file = guard(with alloc = alloc {
        lower_file(src.as_bytes(), Edition::CURRENT, Extensions::NONE).map_err(test_error)?
    }, alloc);
    let body = file.view().lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc).map_err(test_error)?;
    let view = body.view();
    assert!(view.diags.is_empty(), "{:?}", view.diags);
    let mut found = false;
    for i in 0..u32::try_from(view.exprs.len()).map_err(test_error)? {
        let id = body::ExprId(i);
        let expr = view.expr(id).map_err(test_error)?;
        assert!(!matches!(expr, body::Expr::Missing));
        if matches!(expr, body::Expr::Path(_)) {
            let range = view.expr_range(id).map_err(test_error)?;
            assert_eq!(view.text_at(range).map_err(test_error)?, "type");
            found = true;
        }
    }
    assert!(found);
    let slab = guard(with alloc = alloc { file.lower_body(ItemIdx(0)).map_err(test_error)? }, alloc);
    assert!(!slab.view().tags.is_empty());

    let partial = guard(with alloc = alloc {
        lower_file(src.as_bytes(), Edition::CURRENT, Extensions::UNIQ).map_err(test_error)?
    }, alloc);
    let replay = partial.lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc).map_err(test_error)?;
    assert!(replay.view().diags.is_empty());
    let slab = guard(with alloc = alloc { partial.lower_body(ItemIdx(0)).map_err(test_error)? }, alloc);
    assert!(!slab.view().tags.is_empty());
    Ok(())
}

#[test]
fn token_columns_report_allocation_refusal_without_partial_input() {
    let empty = blaze_own::Inline::<0>::new();
    let allocator = blaze_own::Erased::new(&empty);
    let mut columns = with alloc = allocator.handle() { file_items::TokenColumns::new() };
    let refusal = columns.push_dollar_crate(true, body::Edition::E2024, 0, 6);
    assert!(matches!(refusal, Err(file_items::TokensRefused::Allocation(
        blaze_own::AllocFailure::Refused { .. }
    ))));
    assert!(columns.is_empty());
}

#[test]
fn typed_comptime_string_signatures_and_bodies_lower() -> Result<(), std::string::String> {
    use body::{Param, TypeId, TypeRef, head, machine::sig};

    let alloc = blaze_own::testing::heap().alloc();
    let extensions = parser::BlazeEdition::Blaze2026_11.default_extensions();
    for (text, comptime_param, ret) in [
        ("comptime fn route_id(s: &str) -> u32 { 1 }", false, "u32"),
        ("comptime fn parse_tag(comptime tag: &str) -> usize { 0 }", true, "usize"),
    ] {
        let signature = body::lower_signature_with_extensions(
            text, body::Edition::E2024, extensions, &mut TestCfg, alloc,
        ).map_err(test_error)?;
        let view = signature.view();
        assert!(view.diags.is_empty(), "{:?}", view.diags);
        assert_ne!(view.head[head::FLAGS] & sig::COMPTIME, 0);
        let [row] = view.rows(view.list(head::PARAMS)).map_err(test_error)? else {
            return Err("expected one parameter".into());
        };
        let param = Param::decode(*row).map_err(test_error)?;
        assert_eq!(param.flags.is_comptime(), comptime_param);
        let ty = param.ty.ok_or("missing parameter type")?;
        let TypeRef::Ref { inner, .. } = view.ty(ty).map_err(test_error)? else {
            return Err("expected reference parameter".into());
        };
        let inner_range = view.type_range(inner).map_err(test_error)?;
        assert_eq!(view.text_at(inner_range).map_err(test_error)?, "str");
        let ret_ty = TypeId(view.head_opt(head::TY).ok_or("missing return type")?);
        let ret_range = view.type_range(ret_ty).map_err(test_error)?;
        assert_eq!(view.text_at(ret_range).map_err(test_error)?, ret);

        let lowered = body::lower_body_with_extensions(
            text, body::Edition::E2024, extensions, &mut TestCfg, &mut body::NoModule, alloc,
        ).map_err(test_error)?;
        let body = lowered.view();
        assert!(body.diags.is_empty(), "{:?}", body.diags);
        assert_ne!(body.head[head::FLAGS] & sig::COMPTIME, 0);
    }
    Ok(())
}

#[test]
fn item_body_feed_matches_eager_outlined_and_text_inputs() -> Result<(), std::string::String> {
    #[derive(Default)]
    struct Calls(u32);
    impl body::Expand for Calls {
        fn expand_body<'out>(
            &mut self, call: body::BodyCall<'_>, _: &mut dyn body::Cfg, _: &mut body::BodyOut<'out>,
        ) -> body::Expansion using alloc: Alloc<'out> {
            assert_eq!(call.path, "add::one");
            assert!(matches!(call.input, body::CallInput::Text("({a [b]})")));
            self.0 += 1;
            body::Expansion::Unsupported
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    let source = "fn prefix() {}\n    #[foreign::attr(key)] fn target(x: ((i32,),)) -> i32 { add::one!({a [b]}); x.0.0 + x.0. 0 + (1.0 as i32) }\n";
    let item = source.lines().nth(1).ok_or("missing target item")?.trim_start();
    let eager = guard(with alloc = alloc { ZirFile::parse(source) }.map_err(test_error)?, alloc);
    let outlined = guard(with alloc = alloc {
        lower_file(source.as_bytes(), Edition::CURRENT, Extensions::NONE)
    }.map_err(test_error)?, alloc);
    assert_eq!(eager.item_flags[1] & item_flags::LAZY_BODY, 0);
    assert_ne!(outlined.item_flags[1] & item_flags::LAZY_BODY, 0);

    let mut calls = Calls::default();
    let expected_body = body::lower_body_expanding(
        item, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, &mut calls, alloc,
    ).map_err(test_error)?;
    assert_eq!(calls.0, 1);
    let expected_body = expected_body.view();
    let expected_signature = body::lower_signature(item, body::Edition::E2024, &mut TestCfg, alloc)
        .map_err(test_error)?;
    let expected_signature = expected_signature.view();
    for file in [&*eager, &*outlined] {
        let bytes = blaze_format::to_bytes(file, blaze_format::Own(alloc));
        let zir = ZirView::read(&bytes).map_err(test_error)?;
        let range = zir.item_source_range(1).ok_or("item range")?;
        assert_eq!(&source[range.as_range()], item);
        assert_eq!(zir.item_source_text(1), Some(item));
        let sig = zir.lower_item_signature(1, &mut TestCfg, alloc).map_err(test_error)?;
        let sig = sig.view();
        assert_eq!(sig.head, expected_signature.head);
        assert_eq!(sig.rows, expected_signature.rows);

        calls.0 = 0;
        let lowered = zir.lower_item_body_expanding(1, &mut TestCfg, &mut body::NoModule, &mut calls, alloc)
            .map_err(test_error)?;
        let lowered = lowered.view();
        assert_eq!(calls.0, 1);
        assert_eq!(lowered.head, expected_body.head);
        assert_eq!(lowered.exprs, expected_body.exprs);
        assert_eq!(lowered.paths, expected_body.paths);
        let count = u32::try_from(lowered.exprs.len()).map_err(test_error)?;
        for expr in (0..count).map(body::ExprId) {
            assert_eq!(lowered.expr_range(expr), expected_body.expr_range(expr));
        }
    }
    Ok(())
}

#[test]
fn deferred_trait_item_replays_using_generics_closures_and_nested_items() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let item = "fn f<T>(x: T) -> T using cap: u8 { fn local() {} let pass = |v| v; local(); pass(x) }";
    let source = std::format!("fn before() {{}}\ntrait Tr {{\n    {item}\n}}\n");
    let eager = guard(with alloc = alloc { ZirFile::parse(&source) }.map_err(test_error)?, alloc);
    let lazy = guard(with alloc = alloc { lower_file(source.as_bytes(), Edition::CURRENT, Extensions::NONE) }
        .map_err(test_error)?, alloc);
    let index = 2;
    assert_eq!(eager.item_name_text(index), "f");
    let method = u32::try_from(index).map_err(test_error)?;
    assert_eq!(eager.item_parent(method), Some(1));
    assert_eq!(eager.item_parent(method + 1), Some(method));
    for file in [&*eager, &*lazy] {
        let bytes = blaze_format::to_bytes(file, blaze_format::Own(alloc));
        let zir = ZirView::read(&bytes).map_err(test_error)?;
        assert_eq!(zir.item_source_text(index), Some(item));
        let sig = zir.lower_item_signature(index, &mut TestCfg, alloc).map_err(test_error)?;
        let text_sig = body::lower_signature_in_context(
            item, body::Edition::E2024, body::ItemContext::Trait, &mut TestCfg, alloc,
        ).map_err(test_error)?;
        assert_eq!(sig.view().head, text_sig.view().head);
        assert_eq!(sig.view().rows, text_sig.view().rows);
        let lowered = zir.lower_item_body(index, &mut TestCfg, &mut body::NoModule, alloc).map_err(test_error)?;
        let text_body = body::lower_body(item, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc)
            .map_err(test_error)?;
        assert_eq!(lowered.view().head, text_body.view().head);
        assert_eq!(lowered.view().exprs, text_body.view().exprs);
        assert_eq!(lowered.view().rows, text_body.view().rows);
    }
    Ok(())
}

#[test]
fn records_refuse_invalid_item_replay_roots() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut file = guard(
            lower_file(b"fn valid() {}", Edition::CURRENT, Extensions::NONE).map_err(test_error)?,
            alloc,
        );
        let root = file.item_sig_range[0];
        file.item_sig_range[0].start = root.end;
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid("item instruction ranges"))));
        file.item_sig_range[0] = root;
        let lazy = usize::try_from(file.item_body_range[0].start).map_err(test_error)?;
        let first = file.inst_tokens[lazy + 1];
        file.inst_tokens[lazy + 1] = file.inst_tokens[lazy + 2];
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid("deferred token row"))));
        file.inst_tokens[lazy + 1] = first;
        file.data[lazy] = (file.data[lazy] & !0xffff) | u64::from(u16::from(parser::SyntaxKind::IF_EXPR));
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid("deferred function body"))));
    }
    Ok(())
}

#[test]
fn item_body_feed_preserves_recovered_parser_errors() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let source = b"fn before() {}\nfn broken(x: ) { let value = ; }";
    let file = guard(with alloc = alloc { lower_file(source, Edition::CURRENT, Extensions::NONE) }
        .map_err(test_error)?, alloc);
    assert!(file.data.iter().any(|&data| data & record::opaque::PARSE_ERROR != 0));
    let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
    let view = ZirView::read(&bytes).map_err(test_error)?;
    let lowered = view.lower_item_body(1, &mut TestCfg, &mut body::NoModule, alloc).map_err(test_error)?;
    let text_lowered = body::lower_body(view.item_source_text(1).ok_or("item text")?, body::Edition::E2024,
        &mut TestCfg, &mut body::NoModule, alloc).map_err(test_error)?;
    assert!(!lowered.view().diags.is_empty());
    assert_eq!(lowered.view().diags, text_lowered.view().diags);
    Ok(())
}

#[test]
fn machine_item_can_be_selected_for_direct_signature_lowering() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let file = guard(with alloc = alloc { ZirFile::parse("fn before() {}\nmachine State { state End; }") }
        .map_err(test_error)?, alloc);
    let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
    let view = ZirView::read(&bytes).map_err(test_error)?;
    assert_eq!(view.item_kind[1], ItemKind::Machine.byte());
    assert_eq!(view.item_name_text(1), "State");
    let signature = view.lower_item_signature(1, &mut TestCfg, alloc).map_err(test_error)?;
    assert_ne!(signature.view().head[body::head::MACHINE], body::NONE);
    Ok(())
}

#[test]
fn item_topology_round_trips_as_a_preorder_forest() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(ZirFile::parse("mod nest { fn left() {} mod inner { fn leaf() {} } } fn right() {}")
            .map_err(test_error)?, alloc);
        assert_eq!(file.item_parent.as_slice(), &[NONE, 0, 0, 2, NONE]);
        let tree = file.item_bp_tree();
        assert_eq!(tree.len(), 5);
        assert_eq!(file.item_first_child(0), Some(1));
        assert_eq!(file.item_next_sibling(1), Some(2));
        assert_eq!(file.item_next_sibling(0), Some(4));
        assert_eq!(file.item_parent(0), None);
        assert_eq!(file.item_subtree_size(0), 4);
        assert_eq!(file.item_depth(3), 2);
        assert_eq!(file.item_lca(1, 3), Some(0));
        assert_eq!(file.item_lca(3, 4), None);
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        assert!(view == file.view());
        let reopened = view.item_bp_tree();
        assert_eq!(view.item_parent(u32::MAX), None);
        assert_eq!(view.item_first_child(u32::MAX), None);
        for (i, &parent) in view.item_parent.iter().enumerate() {
            let i = u32::try_from(i).map_err(test_error)?;
            assert_eq!(reopened.parent(i).unwrap_or(NONE), parent);
            assert_eq!(view.item_parent(i), reopened.parent(i));
            assert_eq!(view.item_first_child(i), reopened.first_child(i));
            assert_eq!(reopened.first_child(i), tree.first_child(i));
            assert_eq!(reopened.next_sibling(i), tree.next_sibling(i));
            assert_eq!(reopened.subtree_size(i), tree.subtree_size(i));
            assert_eq!(reopened.depth(i), tree.depth(i));
            for j in 0..tree.len() {
                assert_eq!(reopened.lca(i, j), tree.lca(i, j));
            }
        }
    }
    Ok(())
}

#[test]
fn empty_files_and_deferred_bodies_have_independent_forests() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let empty = guard(ZirFile::parse("").map_err(test_error)?, alloc);
        let bytes = blaze_format::to_bytes(&*empty, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        assert!(view == empty.view());
        assert!(view.item_bp_tree().is_empty());
        assert!(empty.item_bp_tree().is_empty());

        let outlined = guard(lower_file(b"fn outer() { fn local() {} local(); } fn next() {} const VALUE: i64 = 3;",
            Edition::CURRENT, Extensions::NONE).map_err(test_error)?, alloc);
        assert_eq!(outlined.item_parent.as_slice(), &[NONE, NONE, NONE]);
        assert_eq!(outlined.item_next_sibling(0), Some(1));
        assert_eq!(outlined.item_subtree_size(0), 1);
        let body = guard(outlined.lower_body(ItemIdx(0)).map_err(test_error)?, alloc);
        assert_eq!(body.file.item_name_text(0), "local");
        assert_eq!(body.file.item_bp_tree().len(), 1);
        assert_eq!(body.file.item_parent(0), None);
        let bytes = blaze_format::to_bytes(&body.file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        assert!(view == body.file.view());
        assert_eq!(view.item_subtree_size(0), 1);
        let result = guard(outlined.lower_body(ItemIdx(2)), alloc);
        assert!(matches!(&*result, Err(ParseError::NotBody(ItemIdx(2)))));
    }
    Ok(())
}

#[test]
fn lazy_flags_are_local_to_each_deferred_body() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(lower_file(
            b"fn outer() { fn nested() {} call!(); } fn next() { 1; }",
            Edition::CURRENT, Extensions::NONE,
        ).map_err(test_error)?, alloc);
        let mask = item_flags::LAZY_BODY | item_flags::HAS_INNER_ITEMS | item_flags::HAS_MACRO_CALL;
        assert_eq!(file.item_flags[0] & mask, mask);
        assert_eq!(file.item_flags[1] & mask, item_flags::LAZY_BODY);
        file.view().validate().map_err(test_error)?;
    }
    Ok(())
}

#[test]
fn topology_validation_checks_parents_between_metadata_and_ranges() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut file = guard(ZirFile::parse("mod a { mod b { fn c() {} } fn d() {} } fn e() {}")
            .map_err(test_error)?, alloc);
        assert_eq!(file.item_parent.as_slice(), &[NONE, 0, 1, 0, NONE]);
        file.item_parent[3] = 1;
        file.item_metadata[3].repr.align = 3;
        file.item_sig_range[3] = RangeU32::default();
        assert!(matches!(file.view().validate(), Err(ZirRecordError::Invalid("item repr alignment"))));
        file.item_metadata[3].repr.align = 0;
        assert!(matches!(file.view().validate(),
            Err(ZirRecordError::Invalid("BPT1 parent disagrees with item directory"))));
        file.item_parent[3] = 0;
        file.item_parent[4] = 0;
        assert!(matches!(file.view().validate(), Err(ZirRecordError::Invalid("item instruction ranges"))));
    }
    Ok(())
}

#[test]
fn record_rejects_bad_bpt1_encoding_and_parent_disagreement() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut file = guard(ZirFile::parse("mod outer { fn nested() {} }").map_err(test_error)?, alloc);
        file.item_parent[1] = NONE;
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        assert!(matches!(ZirView::read(&bytes),
            Err(ZirRecordError::Invalid("BPT1 parent disagrees with item directory"))));
        file.item_parent[1] = 0;
        file.item_bp_bytes[0] = 0;
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid("BPT1 encoding"))));
    }
    Ok(())
}

#[test]
fn dispatch_syntax_survives_the_record() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(ZirFile::parse("
            trait Measure {
                fn required(&self) -> i64;
                fn defaulted(&self) -> i64 { self.required() }
            }
            struct Value(i64);
            impl Measure for Value {
                fn required(&self) -> i64 { self.0 }
            }
            fn fixture(x: i64) -> i64 {
                let borrow = |y| x + y;
                let own = move |y| x - y;
                borrow(own(1))
            }
        ").map_err(test_error)?, alloc);
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        assert!(view == file.view());
        let mut closures = view.tags.iter().zip(view.flags).filter_map(|(&tag, &flags)| {
            (tag == ZirTag::Closure.byte()).then_some(flags & inst_flags::MOVE)
        });
        assert_eq!(closures.next(), Some(0));
        assert_eq!(closures.next(), Some(inst_flags::MOVE));
        assert_eq!(closures.next(), None);
        for tag in [ZirTag::TraitSig, ZirTag::ImplHead, ZirTag::Receiver, ZirTag::MethodCall] {
            assert!(view.tags.contains(&tag.byte()), "{tag:?}");
        }
    }
    Ok(())
}

#[test]
fn record_view_borrows_the_encoded_columns() -> Result<(), std::string::String> {
    use blaze_format::{FormatError, Verified};
    use core::ptr::addr_of;

    #[repr(align(16))]
    struct Page([u8; 16384]);

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(ZirFile::parse("const fn increment(n: i64) -> i64 {\n n + 1\n }")
            .map_err(test_error)?, alloc);
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let mut page = Page([0; 16384]);
        let n = bytes.len();
        for shift in [1, 2, 3, 7, 8] {
            let shifted = &mut page.0[shift..shift + n];
            shifted.copy_from_slice(&bytes);
            assert!(matches!(ZirFlatView::from_bytes(shifted),
                Err(ZirRecordError::Format(FormatError::Header(_)))));
        }
        let mapped = &mut page.0[..n];
        mapped.copy_from_slice(&bytes);
        let root = blaze_format::open::<ZirRecord>(mapped).map_err(test_error)?;
        let root_at = Verified::at(root);
        let record = Verified::get(root);
        let base = mapped.as_ptr().addr();
        let data = addr_of!(record.data).addr() - base;
        let column_fields = [addr_of!(record.flags).addr() - base, addr_of!(record.holes).addr() - base];
        let header = blaze_format::header(mapped).map_err(test_error)?;
        let header_base = addr_of!(header).addr();
        let view = ZirFlatView::open_verified(root).map_err(test_error)?;
        assert!(view == file.view());
        assert!(ZirFlatView::from_bytes(mapped).map_err(test_error)? == view);
        assert_eq!(view.item_name_text(0), "increment");
        assert_eq!(view.item_sig_hash, &*file.item_sig_hash);
        for column in [view.tags.as_ptr(), view.strings.as_ptr(), view.data.as_ptr().cast(),
            view.item_sig_hash.as_ptr().cast(), view.token_ranges.as_ptr().cast()]
        {
            assert!(mapped.as_ptr_range().contains(&column));
            assert_eq!(column.addr() & 7, 0);
        }
        let lines = view.line_starts.as_ptr().addr() - base;
        let source = view.strings.as_ptr().addr() - base;
        let kind = view.item_kind.as_ptr().addr() - base;
        let flags = view.flags.as_ptr().addr() - base;
        let token = view.tags.iter().position(|&tag| tag == ZirTag::Token.byte()).ok_or("token instruction")?;
        let item_flags_at = view.item_flags.as_ptr().addr() - base;
        for end in [0, blaze_format::HEADER_LEN - 1, n - 1] {
            assert!(matches!(ZirFlatView::from_bytes(&mapped[..end]),
                Err(ZirRecordError::Format(FormatError::Header(_)))));
        }
        mapped[root_at] ^= 1;
        assert!(matches!(ZirFlatView::from_bytes(mapped), Err(ZirRecordError::Invalid("BZZIR01 magic"))));
        mapped.copy_from_slice(&bytes);
        mapped[addr_of!(header.schema).addr() - header_base] ^= 1;
        assert!(matches!(ZirFlatView::from_bytes(mapped),
            Err(ZirRecordError::Format(FormatError::Schema { .. }))));
        mapped.copy_from_slice(&bytes);
        // The envelope fixes byte order. A big-endian length must fail before the root walk.
        let len = addr_of!(header.len).addr() - header_base;
        mapped[len..len + 8].reverse();
        assert!(matches!(ZirFlatView::from_bytes(mapped),
            Err(ZirRecordError::Format(FormatError::Header(_)))));
        mapped.copy_from_slice(&bytes);
        let root_field = addr_of!(header.root).addr() - header_base;
        mapped[root_field..root_field + 8].fill(0xff);
        assert!(matches!(ZirFlatView::from_bytes(mapped),
            Err(ZirRecordError::Format(FormatError::OutOfBounds { .. }))));
        mapped.copy_from_slice(&bytes);
        mapped[source] ^= 1;
        assert!(matches!(ZirFlatView::from_bytes(mapped), Err(ZirRecordError::Invalid("surface source digest"))));
        for (at, bad) in [(data, i32::MIN.to_le_bytes()), (data + 4, u32::MAX.to_le_bytes())] {
            mapped.copy_from_slice(&bytes);
            mapped[at..at + 4].copy_from_slice(&bad);
            assert!(matches!(ZirFlatView::from_bytes(mapped),
                Err(ZirRecordError::Format(FormatError::OutOfBounds { .. }))));
        }
        for start in [0u32, 1] {
            mapped.copy_from_slice(&bytes);
            mapped[lines + 4..lines + 8].copy_from_slice(&start.to_le_bytes());
            assert!(matches!(ZirFlatView::from_bytes(mapped), Err(ZirRecordError::Invalid("line table"))));
        }
        // These offsets are individually in bounds but overlap, or refer to an empty column.
        for field in column_fields {
            mapped.copy_from_slice(&bytes);
            let relative = i32::try_from(blaze_format::HEADER_LEN).map_err(test_error)?
                - i32::try_from(field).map_err(test_error)?;
            mapped[field..field + 4].copy_from_slice(&relative.to_le_bytes());
            assert!(matches!(ZirFlatView::from_bytes(mapped), Err(ZirRecordError::Invalid("ZIR column offset"))));
        }
        mapped.copy_from_slice(&bytes);
        mapped[kind + 1] = 1; // one item, then seven padding bytes
        assert!(matches!(ZirFlatView::from_bytes(mapped), Err(ZirRecordError::Invalid("ZIR padding"))));
        mapped.copy_from_slice(&bytes);
        mapped[item_flags_at + 1] |= 0x80;
        assert!(matches!(ZirFlatView::from_bytes(mapped), Err(ZirRecordError::Invalid("unknown item flags"))));
        mapped.copy_from_slice(&bytes);
        mapped[flags + token] |= inst_flags::MOVE;
        assert!(matches!(ZirFlatView::from_bytes(mapped), Err(ZirRecordError::Invalid("token instruction"))));
    }
    Ok(())
}

#[test]
fn parse_errors_own_their_messages() {
    let alloc = blaze_own::testing::heap().alloc();
    let error = guard(with alloc = alloc { ZirFile::parse("fn broken(") }, alloc);
    assert!(matches!(&*error, Err(ParseError::Syntax { .. })));
    let error = guard(with alloc = alloc { ZirFile::parse("fn broken() { \"unterminated }") }, alloc);
    assert!(matches!(&*error, Err(ParseError::Syntax { .. })));
}

#[test]
fn native_entry_headers_preserve_bindings_and_outer_test_markers() -> Result<(), std::string::String> {
    let text = concat!(
        "fn main() using (alloc, out, cx, fs, net, clock) {}",
        "#[blaze::test] fn foo() using (alloc, clock) {}",
        "#[cfg_attr(a, blaze::test)] fn other() using (in, mut term: Term<'_>,) {}",
        "fn ordinary(#[blaze::test] arg: u32) {}",
        "struct S;",
    );
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let eager = guard(ZirFile::parse(text).map_err(test_error)?, alloc);
        let lazy = guard(lower_file(text.as_bytes(), Edition::CURRENT, Extensions::NONE)
            .map_err(test_error)?, alloc);
        for file in [&*eager, &*lazy] {
            assert_eq!(file.view().outline().errors().count(), 0);
            assert_eq!(file.view().outline().source(), text);
            assert!(file.using_capabilities(ItemIdx(0)).is_some_and(|caps|
                caps.eq(["alloc", "out", "cx", "fs", "net", "clock"])));
            assert!(file.using_capabilities(ItemIdx(1)).is_some_and(|caps| caps.eq(["alloc", "clock"])));
            assert!(file.using_capabilities(ItemIdx(2)).is_some_and(|caps| caps.eq(["in", "term"])));
            assert!(file.using_capabilities(ItemIdx(3)).is_some_and(|mut caps| caps.next().is_none()));
            assert!(file.using_capabilities(ItemIdx(4)).is_none());
            assert!(file.is_blaze_test(ItemIdx(1)));
            for idx in [0, 2, 3, 4, 5] {
                assert!(!file.is_blaze_test(ItemIdx(idx)));
            }
        }
        let malformed = guard(ZirFile::parse("fn bad() using (alloc:, clock) {}"), alloc);
        assert!(matches!(&*malformed, Err(ParseError::Syntax { .. })));
    }
    Ok(())
}

#[test]
fn absolute_native_tests_are_inert_in_eager_and_lazy_lowering() -> Result<(), std::string::String> {
    let text = concat!(
        "#[::blaze::test] fn rooted() {}",
        "#[ /* a */ :: /* b */ blaze /* c */ :: // d\n test ] fn spaced() {}",
        "#[::blaze::test::other] fn longer() {}",
        "#[::other::test] fn foreign() {}",
        "#[::blaze::r#test] fn raw_member() {}",
        "#[::r#blaze::r#test] fn raw_path() {}",
        "#[blaze::r#test] fn relative() {}",
        "#[::blaze::r#test::other] fn raw_longer() {}",
    );
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let eager = guard(ZirFile::parse(text).map_err(test_error)?, alloc);
        let lazy = guard(lower_file(text.as_bytes(), Edition::CURRENT, Extensions::NONE)
            .map_err(test_error)?, alloc);
        for file in [&*eager, &*lazy] {
            let outline = file.view().outline();
            assert_eq!(outline.errors().count(), 0);
            for idx in [ItemIdx(0), ItemIdx(1), ItemIdx(4), ItemIdx(5), ItemIdx(6)] {
                assert!(file.is_blaze_test(idx));
                let item = outline.item(idx).ok_or("missing native test")?;
                assert_eq!(item.metadata().blaze, blaze_flags::OTHER);
                assert_eq!(item.flags() & (item_flags::HAS_NON_INERT_ATTR | item_flags::HAS_MACRO_CALL), 0);
            }
            assert!(!file.is_blaze_test(ItemIdx(2)));
            assert!(!file.is_blaze_test(ItemIdx(3)));
            assert!(!file.is_blaze_test(ItemIdx(7)));
            assert_ne!(outline.item(ItemIdx(3)).ok_or("missing foreign test")?.flags()
                & item_flags::HAS_NON_INERT_ATTR, 0);
        }
    }
    Ok(())
}

#[test]
fn native_main_shorthand_exposes_canonical_type_spellings() -> Result<(), std::string::String> {
    check_native_signature(
        "fn main() using (alloc, out, cx, fs, net, clock) {}",
        &[
            ("alloc", "Alloc"), ("out", "Out"), ("cx", "Cx"),
            ("fs", "Fs"), ("net", "Net"), ("clock", "Clock"),
        ],
    )
}

#[test]
fn native_using_replays_the_same_signature_and_body_from_text_and_zir() -> Result<(), std::string::String> {
    check_native_signature(
        "#[blaze::test] fn reading() using (alloc, in, clock) { let _ = clock; }",
        &[("alloc", "Alloc"), ("in", "In"), ("clock", "Clock")],
    )
}

fn check_native_signature(text: &str, bindings: &[(&str, &str)]) -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let file = guard(with alloc = alloc {
        lower_file(text.as_bytes(), Edition::CURRENT, Extensions::NONE)
    }.map_err(test_error)?, alloc);
    let sig = body::lower_signature(text, body::Edition::E2024, &mut TestCfg, alloc).map_err(test_error)?;
    let replay = file.lower_item_signature(0, &mut TestCfg, alloc).map_err(test_error)?;
    for view in [sig.view(), replay.view()] {
        assert!(view.diags.is_empty());
        let params = view.rows(view.list(body::head::PARAMS)).map_err(test_error)?;
        assert_eq!(params.len(), bindings.len());
        for (&row, &(expected, ty)) in params.iter().zip(bindings) {
            let param = body::Param::decode(row).map_err(test_error)?;
            assert!(param.is_using);
            let name = param.using_name.ok_or("missing capability name")?;
            assert_eq!(view.name_text(name).map_err(test_error)?, expected);
            let body::TypeRef::Path(path) = view.ty(param.ty.ok_or("missing capability type")?).map_err(test_error)?
                else { return Err("expected a capability path".into()) };
            let path = view.path(path).map_err(test_error)?;
            let &[segment] = view.segments(path).map_err(test_error)?
                else { return Err("expected an unqualified path".into()) };
            let name = body::Segment::decode(segment).map_err(test_error)?.name.ok_or("missing type name")?;
            assert_eq!(view.name(name).map_err(test_error)?, body::Name::of(ty).0);
            assert_eq!(view.name_text(name).map_err(test_error)?, ty);
            assert_eq!(view.name_text_of(body::Name::of(ty)).map_err(test_error)?, Some(ty));
        }
    }
    let direct = body::lower_body(text, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    let loaded = file.lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc).map_err(test_error)?;
    for view in [direct.view(), loaded.view()] {
        assert!(view.diags.is_empty());
        assert_eq!(usize::try_from(view.list(body::head::PARAMS).len).map_err(test_error)?, bindings.len());
    }
    assert_eq!(direct.view().exprs, loaded.view().exprs);
    Ok(())
}

#[test]
fn capability_clauses_lower_in_source_order() -> Result<(), std::string::String> {
    let text = concat!(
        "struct Cap(i64);",
        "fn start(x: i64) using cap: Cap -> i64 { x }",
        "fn middle(x: i64) using { cap: Cap } -> i64 { x }",
        "fn end(x: i64) -> i64 using { cap: Cap } { x }",
    );
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let eager = guard(ZirFile::parse(text).map_err(test_error)?, alloc);
        let outline = guard(lower_file(text.as_bytes(), Edition::CURRENT, Extensions::NONE)
            .map_err(test_error)?, alloc);
        assert_eq!(eager.item_count(), 5);
        assert_eq!(eager.item_sig_tokens.as_slice(), outline.item_sig_tokens.as_slice());
        for file in [&*eager, &*outline] {
            assert_eq!(file.tags.iter().filter(|&&tag| tag == ZirTag::UsingClause.byte()).count(), 3);
            assert_eq!(file.tags.iter().filter(|&&tag| tag == ZirTag::Capability.byte()).count(), 3);
        }
    }
    Ok(())
}

#[test]
fn mapped_outline_keeps_exact_rows_and_deferred_diagnostics() -> Result<(), std::string::String> {
    let text = "fn first() {} fn deferred() { let x = ; } fn last() {}";
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(lower_file(text.as_bytes(), Edition::CURRENT, Extensions::NONE).map_err(test_error)?, alloc);
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        let outline = view.outline();
        assert!(outline.errors_exact().is_none());
        let diagnostics = outline.errors_with_bodies_exact().ok_or("deferred syntax error")?;
        let let_start = u32::try_from(text.find("let").ok_or("let statement")?).map_err(test_error)?;
        assert!(diagnostics.errors().iter().all(|error| {
            error.range.start >= let_start && !diagnostics.message(error).is_empty()
        }));
        assert!(outline.surface_items().any(|entry| entry.name == "last"));
        assert_eq!(outline.surface(), file.view().outline().surface());
        let exact_record = outline.to_file_items().ok_or("FileItems record bytes")?;
        assert!(bytes.as_ptr_range().contains(&exact_record.as_ptr()));
    }
    Ok(())
}

#[test]
fn outlines_lower_bodies_without_changing_parent_columns() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(lower_file(b"fn value(x: i64) -> i64 { x + 1 }", Edition::CURRENT, Extensions::NONE)
            .map_err(test_error)?, alloc);
        assert_eq!(file.item_count(), 1);
        assert_eq!(file.item_name_text(0), "value");
        assert_ne!(file.item_flags[0] & item_flags::LAZY_BODY, 0);
        let tags = file.tags.as_ptr();
        let hash = file.item_body_hash[0];
        let body = guard(file.lower_body(ItemIdx(0)).map_err(test_error)?, alloc);
        assert!(body.file.tags.contains(&ZirTag::Binary.byte()));
        assert_eq!(file.tags.as_ptr(), tags);
        assert_eq!(file.item_body_hash[0], hash);
    }
    Ok(())
}

#[test]
fn deferred_expansion_body_preserves_token_provenance_and_holes() -> Result<(), std::string::String> {
    use blaze_expand::{HoleOf, TokenOrigin};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let text = "fn f() -> u32 { 0u32 }";
        let places = [
            (0, 2, 0), (3, 4, 1), (4, 5, 2), (5, 6, 3), (7, 8, 4),
            (8, 9, 5), (10, 13, 6), (14, 15, 7), (16, 20, 8), (21, 22, 9),
        ];
        let tokens = blaze_expand::lex(text, blaze_expand::Edition::E2021, alloc).map_err(test_error)?;
        assert_eq!(tokens.len(), places.len());
        let origins = places.iter().map(|&(_, _, index)| TokenOrigin::Def(index));
        let expansion = crate::expand::test_expansion(tokens, origins, Some(8));
        let mut scratch = OutlineScratch::new_in(alloc);
        let slab = guard(ZirSlab::from_expansion(
            &expansion, Edition::Edition2021, Extensions::NONE, VerificationEnabled::Enabled,
            RenderedItems { text, columns: None, places: &places, scratch: &mut scratch },
        ).map_err(test_error)?, alloc);
        let replay = slab.view().lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc)
            .map_err(test_error)?;
        assert_eq!(replay.view().verification(), VerificationEnabled::Enabled);
        let body = guard(slab.file.lower_body(ItemIdx(0)).map_err(test_error)?, alloc);
        let bytes = blaze_format::to_bytes(&body.file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        assert_eq!(view.verification, VerificationEnabled::Enabled);
        assert_eq!(view.raw_token_text(1), "0u32");
        assert_eq!(view.holes, &[Hole::new(1, HoleOf::Line)]);
        assert_eq!(view.token_input(1), Some(RangeU32 { start: 8, end: 9 }));
        assert_eq!(view.token_context(1), slab.view().input_token_context(8));
        assert_eq!(view.origin_map[8].token_origin(), Some(TokenOrigin::Def(8)));
    }
    Ok(())
}

#[test]
fn records_refuse_empty_lazy_body_token_ranges() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut file = guard(lower_file(b"fn f() {}", Edition::CURRENT, Extensions::NONE).map_err(test_error)?, alloc);
        let lazy = usize::try_from(file.item_body_range[0].start).map_err(test_error)?;
        file.inst_tokens[lazy].end = file.inst_tokens[lazy].start;
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid("deferred function body"))));
    }
    Ok(())
}

#[test]
fn macro_doc_comments_affect_bodies_and_exported_signatures() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for (old, new, exported) in [
            ("d!(/**old*/);", "d!(/**new*/);", true),
            ("d!(/// old\n);", "d!(/// new\n);", true),
            ("fn f() { d!(/**old*/); }", "fn f() { d!(/**new*/); }", false),
            ("#[inline] fn f() { d!(/**old*/); }", "#[inline] fn f() { d!(/**new*/); }", true),
            ("fn f<T>() { d![{()} /*!old*/]; }", "fn f<T>() { d![{()} /*!new*/]; }", true),
            ("fn f() { macro_rules! d { () => { /**old*/ }; } }", "fn f() { macro_rules! d { () => { /**new*/ }; } }", false),
        ] {
            let a = guard(ZirFile::parse(old).map_err(test_error)?, alloc);
            let b = guard(ZirFile::parse(new).map_err(test_error)?, alloc);
            assert_ne!(a.item_body_hash[0], b.item_body_hash[0], "{old}");
            assert_eq!(a.item_sig_hash[0] != b.item_sig_hash[0], exported, "{old}");
        }
        let a = guard(ZirFile::parse("#[d(/**old*/)] fn f() {}").map_err(test_error)?, alloc);
        let b = guard(ZirFile::parse("#[d(/**new*/)] fn f() {}").map_err(test_error)?, alloc);
        assert_ne!(a.item_sig_hash[0], b.item_sig_hash[0]);
        let a = guard(ZirFile::parse("d!(/* old */);").map_err(test_error)?, alloc);
        let b = guard(ZirFile::parse("d!(/* new */);").map_err(test_error)?, alloc);
        assert_eq!(a.item_sig_hash[0], b.item_sig_hash[0]);
        assert_eq!(a.item_body_hash[0], b.item_body_hash[0]);
    }
    Ok(())
}

#[test]
fn fragment_hash_tracks_doc_comments_only_inside_macro_delimiters() {
    let hash = |text: &str| fingerprint::normalized_token_hash(text, Edition::CURRENT, "test");
    assert_ne!(hash("d!(/**old*/)"), hash("d!(/**new*/)"));
    assert_ne!(hash("macro_rules! d { () => { /**old*/ }; }"), hash("macro_rules! d { () => { /**new*/ }; }"));
    assert_ne!(hash("#[d(/**old*/)]"), hash("#[d(/**new*/)]"));
    assert_ne!(hash("d!{[()] //! old\n}"), hash("d!{[()] //! new\n}"));
    assert_eq!(hash("d!{[()]} /**old*/"), hash("d!{[()]} /**new*/"));
    assert_eq!(hash("!(/**old*/)"), hash("!(/**new*/)"));
    assert_eq!(hash("d!(/* old */)"), hash("d!(/* new */)"));
}

#[test]
fn sibling_hashes_ignore_trivia_and_unrelated_items() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let a = guard(ZirFile::parse("fn value(x: i64) -> i64 { x + 1 }").map_err(test_error)?, alloc);
        let b = guard(ZirFile::parse("fn other() {}\nfn value ( x : i64 ) -> i64 { /* comment */ x + 1 }")
            .map_err(test_error)?, alloc);
        assert_eq!(a.item_sig_hash[0], b.item_sig_hash[1]);
        assert_eq!(a.item_body_hash[0], b.item_body_hash[1]);
        assert_eq!(a.item_disambig[0], b.item_disambig[1]);
    }
    Ok(())
}

#[test]
fn item_attributes_are_structured_and_borrowed_after_round_trip() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(ZirFile::parse(r#"
            #[repr(C, align(0x20), packed(2))]
            #[blaze::linear]
            struct Packet { #[blaze::capability] value: u64 }
            #[repr(transparent)] struct Handle(u64);
            #[repr(u16)] enum Tag { First, Last }
            #[repr(soa, wire)] struct Columns { value: u32 }
            #[blaze::pure] #[blaze::noalloc] fn value() -> i64 { 7 }
        "#).map_err(test_error)?, alloc);
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        assert!(bytes.as_ptr_range().contains(&view.item_metadata.as_ptr().cast::<u8>()));
        assert!(view == file.view());
        for item in 0..file.item_count() {
            assert_eq!(view.item_metadata(item), file.item_metadata(item));
            let metadata = view.item_metadata(item);
            match view.item_name_text(item) {
                "Packet" => {
                    assert_eq!(metadata.repr, ReprMetadata { flags: repr_flags::C, align: 32, packed: 2 });
                    assert_eq!(metadata.blaze, blaze_flags::LINEAR);
                }
                "Handle" => assert_eq!(metadata.repr.flags, repr_flags::TRANSPARENT),
                "Tag" => assert_eq!(metadata.repr.flags, repr_flags::U16),
                "Columns" => assert_eq!(metadata.repr.flags, repr_flags::SOA | repr_flags::WIRE),
                "value" if file.item_kind[item] == ItemKind::Fn.byte() => {
                    assert_eq!(metadata.blaze, blaze_flags::PURE | blaze_flags::NOALLOC);
                    let inst = usize::try_from(file.item_sig_range[item].start).map_err(test_error)?;
                    assert_ne!(file.flags[inst] & inst_flags::PURE, 0);
                }
                "value" if file.item_parent[item] == 0 => {
                    assert_eq!(metadata.blaze, blaze_flags::CAPABILITY);
                    assert_eq!(metadata.repr, ReprMetadata::default());
                }
                _ => assert_eq!(metadata, ItemMetadata::default()),
            }
            assert_eq!(file.item_flags[item] & item_flags::HAS_NON_INERT_ATTR, 0);
        }
    }
    Ok(())
}

#[test]
fn inner_attributes_belong_to_the_list_owner() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(ZirFile::parse(r#"
            #[blaze::reflect] trait T { #![blaze::linear] fn f(); }
            impl T for S { #![blaze::sans_io] #[blaze::pure] fn f() {} }
            unsafe extern "C" { #![blaze::noalloc] fn g(); }
        "#).map_err(test_error)?, alloc);
        let expected = [
            blaze_flags::REFLECT | blaze_flags::LINEAR, 0,
            blaze_flags::SANS_IO, blaze_flags::PURE,
            blaze_flags::NOALLOC, 0,
        ];
        assert_eq!(file.item_count(), expected.len());
        for (item, flags) in expected.into_iter().enumerate() {
            assert_eq!(file.item_metadata(item).blaze, flags, "item {item}");
        }
    }
    Ok(())
}

#[test]
fn metadata_does_not_read_nested_or_conditional_attributes() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(ZirFile::parse(r#"
            #[cfg_attr(any(), repr(C), blaze::pure)]
            #[doc = "repr(transparent) blaze::linear"]
            struct Outer { #[repr(align(8))] value: u32 }
            fn outer() { #[blaze::pure] fn inner() {} }
            #[foreign::pure] fn foreign() {}
            #[repr::custom] struct Foreign;
            #[blaze::future(payload = "exact spelling")]
            struct Future;
        "#).map_err(test_error)?, alloc);
        for item in 0..file.item_count() {
            let metadata = file.item_metadata(item);
            match file.item_name_text(item) {
                "value" => assert_eq!(metadata.repr.align, 8),
                "inner" => assert_eq!(metadata.blaze, blaze_flags::PURE),
                "Future" => assert_eq!(metadata.blaze, blaze_flags::OTHER),
                _ => assert_eq!(metadata, ItemMetadata::default()),
            }
        }
        assert!(file.tags.contains(&ZirTag::CfgGate.byte()));
        assert_eq!(file.tags.iter().filter(|&&t| t == ZirTag::MacroCall.byte()).count(), 2);
        let view = file.view();
        let future = file.tags.iter().enumerate().find(|&(i, &t)|
            t == ZirTag::Attr.byte() && file.inst_tokens[i].as_range().any(|token|
                view.raw_token_text(token) == "future")).ok_or("future attribute row")?.0;
        let span = view.file_span(ZirInst(u32::try_from(future).map_err(test_error)?));
        let lo = usize::try_from(span.lo).map_err(test_error)?;
        let hi = usize::try_from(span.hi).map_err(test_error)?;
        assert_eq!(&file.strings[lo..hi],
            b"#[blaze::future(payload = \"exact spelling\")]");
    }
    Ok(())
}

#[test]
fn repr_hints_retain_unknown_and_conflicting_syntax() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(ZirFile::parse(r#"
            #[repr(Rust, simd, i8, i16, i32, i64, i128, isize,
                   u8, u16, u32, u64, u128, usize)] struct Hints;
            #[repr(packed)] struct Packed;
            #[repr(align(0b1_000), align(0o20))] struct Conflict;
            #[repr(custom(C, align(64)), packed(3), align(4294967296))] struct Unknown;
        "#).map_err(test_error)?, alloc);
        assert_eq!(file.item_metadata(0).repr.flags,
            repr_flags::RUST | repr_flags::SIMD | repr_flags::I8 | repr_flags::I16 |
            repr_flags::I32 | repr_flags::I64 | repr_flags::I128 | repr_flags::ISIZE |
            repr_flags::U8 | repr_flags::U16 | repr_flags::U32 | repr_flags::U64 |
            repr_flags::U128 | repr_flags::USIZE);
        assert_eq!(file.item_metadata(1).repr.packed, 1);
        assert_eq!(file.item_metadata(2).repr,
            ReprMetadata { flags: repr_flags::OTHER, align: 16, packed: 0 });
        assert_eq!(file.item_metadata(3).repr,
            ReprMetadata { flags: repr_flags::OTHER, align: 0, packed: 0 });
        file.view().validate().map_err(test_error)?;
    }
    Ok(())
}

#[test]
fn repr_syntax_hints_round_trip_before_layout_validation() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = guard(ZirFile::parse(r#"
            #[repr(wire)] struct Bare;
            #[repr(wire(v1))] struct Versioned;
            #[repr(align(1073741824))] struct Aligned;
            #[repr(packed(1073741824))] struct Packed;
            #[repr(wire)] #[repr(wire(v1))] struct Mixed;
            #[repr(packed(4))] #[repr(packed(2))] struct Repeated;
        "#).map_err(test_error)?, alloc);
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).map_err(test_error)?;
        use repr_flags::{OTHER, WIRE};
        let expected = [
            (WIRE, 0, 0), (OTHER, 0, 0), (0, 1 << 30, 0), (0, 0, 1 << 30),
            (WIRE | OTHER, 0, 0), (OTHER, 0, 4),
        ];
        assert_eq!(file.item_count(), expected.len());
        for (i, (flags, align, packed)) in expected.into_iter().enumerate() {
            let hint = ReprMetadata { flags, align, packed };
            assert_eq!(file.item_metadata(i).repr, hint, "{}", file.item_name_text(i));
            assert_eq!(view.item_metadata(i).repr, hint, "{}", view.item_name_text(i));
        }
    }
    Ok(())
}

#[test]
fn metadata_and_digests_are_invariant_under_trivia_siblings_and_outlining() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let source = "#[repr(C, align(16))] #[blaze::linear] struct S(u64); #[blaze::pure] fn value() -> i64 { 7 }";
        let eager = guard(ZirFile::parse(source).map_err(test_error)?, alloc);
        let outline = guard(lower_file(source.as_bytes(), Edition::CURRENT, Extensions::NONE).map_err(test_error)?, alloc);
        assert_eq!(&*eager.item_metadata, &*outline.item_metadata);
        assert_eq!(&*eager.item_sig_hash, &*outline.item_sig_hash);
        assert_eq!(&*eager.item_body_hash, &*outline.item_body_hash);
        let shifted = guard(ZirFile::parse("fn unrelated() {}\n#[repr ( C , align (16) )] /* comment */ #[blaze :: linear] struct S (u64); #[blaze :: pure] fn value () -> i64 { /* comment */ 7 }")
            .map_err(test_error)?, alloc);
        for item in 0..eager.item_count() {
            assert_eq!(eager.item_metadata(item), shifted.item_metadata(item + 1));
            assert_eq!(eager.item_sig_hash[item], shifted.item_sig_hash[item + 1]);
            assert_eq!(eager.item_body_hash[item], shifted.item_body_hash[item + 1]);
        }
        let changed = guard(ZirFile::parse("#[blaze::linear] struct S(u64); #[blaze::noalloc] fn value() -> i64 { 7 }")
            .map_err(test_error)?, alloc);
        let function = eager.item_count() - 1;
        assert_ne!(eager.item_sig_hash[function], changed.item_sig_hash[function]);
        assert_eq!(eager.item_body_hash[function], changed.item_body_hash[function]);
    }
    Ok(())
}

#[test]
fn records_refuse_invalid_metadata_columns_and_values() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut file = guard(ZirFile::parse("struct S;").map_err(test_error)?, alloc);
        let invalid = [
            ItemMetadata { repr: ReprMetadata { flags: !repr_flags::ALL, align: 0, packed: 0 }, blaze: 0 },
            ItemMetadata { repr: ReprMetadata::default(), blaze: !blaze_flags::ALL },
            ItemMetadata { repr: ReprMetadata { flags: 0, align: 3, packed: 0 }, blaze: 0 },
            ItemMetadata { repr: ReprMetadata { flags: 0, align: 0, packed: 3 }, blaze: 0 },
        ];
        for metadata in invalid {
            file.item_metadata[0] = metadata;
            let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
            assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid(_))));
        }
        file.item_metadata.clear();
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid("unequal item columns"))));
    }
    Ok(())
}

/// Keep the ZIR corpus gate independent of AIR admission and its dependencies.
/// Every real source must retain its metadata and normalized hashes after both
/// publication and an unrelated source edit.
fn corpus_records_and_digests(name: &str, min_files: usize) -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let cwd = std::env::current_dir().map_err(test_error)?;
        let root = cwd.ancestors()
            .find(|path| path.join("crates/blaze-zir/Cargo.toml").is_file())
            .ok_or("locate corpus workspace")?;
        let mut pending = crate::scratch::vector(alloc);
        pending.push(root.join("crates").join(name));
        let mut paths = crate::scratch::vector(alloc);
        while let Some(directory) = pending.pop() {
            let entries = std::fs::read_dir(&directory)
                .map_err(|why| std::format!("{}: {why}", directory.display()))?;
            for entry in entries {
                let entry = entry.map_err(test_error)?;
                let kind = entry.file_type().map_err(test_error)?;
                if kind.is_dir() {
                    pending.push(entry.path());
                } else if kind.is_file() && entry.path().extension().is_some_and(|ext| ext == "rs") {
                    paths.push(entry.path());
                }
            }
        }
        paths.as_mut_slice().sort_unstable();
        assert!(paths.len() >= min_files, "{name}: expected at least {min_files} sources, got {}", paths.len());
        for path in paths.as_slice() {
            let source = std::fs::read_to_string(path)
                .map_err(|why| std::format!("{}: {why}", path.display()))?;
            let file = guard(
                ZirFile::parse(&source).map_err(|why| std::format!("{}: {why:?}", path.display()))?,
                alloc,
            );
            let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
            let view = ZirView::read(&bytes).map_err(|why| std::format!("{}: {why:?}", path.display()))?;
            assert!(view == file.view(), "{}: record drift", path.display());
            let edited = std::format!("// shifted source\n{source}\nconst __ZIR_METADATA_PROBE: () = ();\n");
            let shifted = guard(
                ZirFile::parse(&edited).map_err(|why| std::format!("edited {}: {why:?}", path.display()))?,
                alloc,
            );
            let count = file.item_count();
            assert_eq!(shifted.item_count(), count + 1, "{}", path.display());
            assert_eq!(&shifted.item_sig_hash[..count], view.item_sig_hash, "{}", path.display());
            assert_eq!(&shifted.item_body_hash[..count], view.item_body_hash, "{}", path.display());
            assert_eq!(&shifted.item_metadata[..count], view.item_metadata, "{}", path.display());
        }
        std::println!("{name}: {} sources passed ZIR metadata, record and digest checks", paths.len());
    }
    Ok(())
}

#[test]
fn cas_corpus_records_and_digests() -> Result<(), std::string::String> {
    corpus_records_and_digests("blaze-cas", 47)?;
    Ok(())
}

#[test]
fn std_corpus_records_and_digests() -> Result<(), std::string::String> {
    corpus_records_and_digests("blaze-std", 426)?;
    Ok(())
}

#[test]
fn core_corpus_records_and_digests() -> Result<(), std::string::String> {
    corpus_records_and_digests("blaze-core", 156)?;
    Ok(())
}

#[test]
fn lir_corpus_records_and_digests() -> Result<(), std::string::String> {
    corpus_records_and_digests("blaze-lir", 1)?;
    Ok(())
}

#[test]
fn record_type_omission_and_multi_spread_lower_to_zir() -> Result<(), std::string::String> {
    use body::{Expr, ExprId, Field, FieldInit, StructBase, TypeId, TypeRef, head};

    let alloc = blaze_own::testing::heap().alloc();
    let extensions = parser::BlazeEdition::Blaze2026_11.default_extensions();
    let file = guard(with alloc = alloc {
        lower_file(
            br#"type Composed = { ..A, ..B, -b, -c, d: i32 };
                fn merge(a: A, b: B) {
                    .{ ..a, ..b };
                    .{ ..a, ..b, c: 3 };
                    .{ c: 3, ..a, ..b };
                    .{ a: 1, ..a };
                }"#,
            Edition::Edition2024,
            extensions,
        )
    }
    .map_err(test_error)?, alloc);

    // 1. Type-level record omission `{ ..A, ..B, -b, -c, d: i32 }`.
    let sig = file
        .lower_item_signature(0, &mut TestCfg, alloc)
        .map_err(test_error)?;
    let sig_view = sig.view();
    assert!(sig_view.diags.is_empty(), "{:?}", sig_view.diags);
    let root_ty = TypeId(sig_view.head_opt(head::TY).ok_or("type alias target")?);
    let TypeRef::Record(fields) = sig_view.ty(root_ty).map_err(test_error)? else {
        return Err("expected TypeRef::Record".into());
    };
    let rows = sig_view.rows(fields).map_err(test_error)?;
    assert_eq!(rows.len(), 5);
    let expected = [
        (None, false),
        (None, false),
        (Some("b"), true),
        (Some("c"), true),
        (Some("d"), false),
    ];
    for (&row, expected_field) in rows.iter().zip(expected) {
        let f = Field::decode(row).map_err(test_error)?;
        let name = f.name.map(|n| sig_view.name_text(n)).transpose().map_err(test_error)?;
        assert_eq!((name, f.omitted), expected_field);
    }
    assert_eq!(sig_view.name_text_of(body::Name::of("d")).map_err(test_error)?, Some("d"));
    drop(sig);

    // 2. Value-level multi-spread `.{ ..a, ..b }`, `.{ ..a, ..b, c: 3 }`, `.{ c: 3, ..a, ..b }`
    //    alongside zero-bloat single-base `.{ a: 1, ..a }`.
    let body = file
        .lower_item_body(1, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    let view = body.view();
    assert!(view.diags.is_empty(), "{:?}", view.diags);
    let mut expected = [
        (&[][..], &["a", "b"][..]),
        (&["c"][..], &["a", "b"][..]),
        (&["c"][..], &["a", "b"][..]),
        (&["a"][..], &["a"][..]),
    ].into_iter();
    for i in 0..u32::try_from(view.exprs.len()).map_err(test_error)? {
        let Expr::Record { fields, base } = view.expr(ExprId(i)).map_err(test_error)? else {
            continue;
        };
        let (expected_fields, expected_spreads) = expected.next().ok_or("extra record expression")?;
        let rows = view.rows(fields).map_err(test_error)?;
        assert_eq!(rows.len(), expected_fields.len());
        for (&row, &name) in rows.iter().zip(expected_fields) {
            let fi = FieldInit::decode(row).map_err(test_error)?;
            assert_eq!(view.name_text(fi.name).map_err(test_error)?, name);
        }
        match base {
            StructBase::Expr(id) => {
                let range = view.expr_range(id).map_err(test_error)?;
                assert_eq!([view.text_at(range).map_err(test_error)?].as_slice(), expected_spreads);
            }
            StructBase::Spreads(list) => {
                assert!(expected_spreads.len() >= 2);
                let ids = view.ids(list).map_err(test_error)?;
                assert_eq!(ids.len(), expected_spreads.len());
                for (&id, &name) in ids.iter().zip(expected_spreads) {
                    let range = view.expr_range(ExprId(id)).map_err(test_error)?;
                    assert_eq!(view.text_at(range).map_err(test_error)?, name);
                }
            }
            StructBase::None | StructBase::Defaults => return Err(std::format!("unexpected multi-spread base: {base:?}")),
        }
    }
    assert!(expected.next().is_none(), "missing record expression");
    drop(body);
    Ok(())
}

mod effects {
    use super::{Extensions, TestCfg, test_error};
    use crate::body::{
        Closure, DiagKind, Edition, EffectEntryKind, EffectRowRef, Expr, NoModule, Param, TypeRef,
        ZirBodyView, head, lower_body_with_extensions, lower_signature_with_extensions,
    };
    use std::string::String;

    fn check_row(view: ZirBodyView<'_>, row: EffectRowRef, syntax: &str, names: &[&str]) -> Result<(), String> {
        assert_eq!(row.is_slash, syntax.starts_with('/'));
        assert_eq!(row.is_var, syntax == "/ e");
        let entries = view.rows(row.entries).map_err(test_error)?;
        assert_eq!(entries.len(), names.len(), "{syntax}");
        for (&node, &name) in entries.iter().zip(names) {
            let entry = view.effect_entry(node).map_err(test_error)?;
            assert_eq!(view.name_text(entry.name).map_err(test_error)?, name);
            let kind = if name == "e" || name == "net" && syntax.ends_with("..net}") {
                EffectEntryKind::RowVar
            } else {
                EffectEntryKind::Concrete
            };
            assert_eq!(entry.kind, kind);
        }
        Ok(())
    }

    #[test]
    fn result_error_requires_a_function_signature() -> Result<(), String> {
        use crate::{FnResultError, body::lower_type_text};

        let alloc = blaze_own::testing::heap().alloc();
        let ty = lower_type_text("Result<Config, _>", Edition::E2024, &mut TestCfg, alloc)
            .map_err(test_error)?;
        let alias = lower_signature_with_extensions(
            "type Out = Result<Config, _>;", Edition::E2024, Extensions::BLAZE_2027, &mut TestCfg, alloc,
        ).map_err(test_error)?;
        for view in [ty.view(), alias.view()] {
            assert!(view.diags.is_empty(), "{:?}", view.diags);
            assert!(view.head_opt(head::TY).is_some());
            assert_eq!(view.fn_result_error().map_err(test_error)?, FnResultError::NotResult);
        }
        Ok(())
    }

    #[test]
    fn result_error_and_effects_survive_signature_replay() -> Result<(), String> {
        use crate::{FnResultError, lower_file, scratch::guard};

        let alloc = blaze_own::testing::heap().alloc();
        let ext = Extensions::BLAZE_2027;
        let inferred = Some(("Config", "_"));
        let union = Some(("Config", "ErrA | ErrB"));
        for (ret, expected) in [
            ("-> Result<Config, _>", inferred),
            ("-> core::result::Result<Config, _>", inferred),
            ("-> std::result::Result<Config, _>", inferred),
            ("-> bstd::Result<Config, _>", inferred),
            ("-> bstd /* . */ :: /* . */ Result<Config, _>", inferred),
            ("-> bstd.Result<Config, _>", None),
            ("-> core.result.Result<Config, _>", None),
            ("-> core /* :: */ . result::Result<Config, _>", None),
            ("-> core::result.Result<Config, _>", None),
            ("-> ::bstd::Result<Config, _>", inferred),
            ("-> ::bstd::result::Result<Config, _>", inferred),
            ("-> ::r#core::r#result::r#Result<Config, _>", inferred),
            ("-> Result<Config, _> / {io}", inferred),
            ("-> Result<Config, ErrA | ErrB>", union),
            ("-> Result<Config, IoErr>", Some(("Config", "IoErr"))),
            ("-> Result<Config, Vec<_>>", Some(("Config", "Vec<_>"))),
            ("-> Result<_, IoErr>", Some(("_", "IoErr"))),
            ("-> Config", None),
            ("-> Option<_>", None),
            ("-> Other<Config, _>", None),
            ("-> Vec<Result<Config, _>>", None),
            ("-> Result<Config>", None),
            ("-> Result<Config, _, IoErr>", None),
            ("-> Result<'static, _>", None),
            ("-> Result<Config, 3>", None),
            ("-> ::Result<Config, _>", None),
            ("-> core::Result<Config, _>", None),
            ("-> std::other::Result<Config, _>", None),
            ("-> crate::bstd::Result<Config, _>", None),
            ("-> other::core::result::Result<Config, _>", None),
            ("-> bstd<T>::Result<Config, _>", None),
            ("-> Result(Config, _)", None),
            ("-> ()", None),
            ("", None),
        ] {
            let src = std::format!("fn f() {ret} {{ todo!() }}");
            let direct = lower_signature_with_extensions(
                &src, Edition::E2024, ext, &mut TestCfg, alloc,
            ).map_err(test_error)?;
            let file = guard(with alloc = alloc {
                lower_file(src.as_bytes(), crate::Edition::CURRENT, ext)
            }.map_err(test_error)?, alloc);
            assert_eq!(file.view().outline().errors().count(), 0, "{src}");
            let replay = file.lower_item_signature(0, &mut TestCfg, alloc).map_err(test_error)?;
            for view in [direct.view(), replay.view()] {
                assert!(view.diags.is_empty(), "{src}: {:?}", view.diags);
                let row = view.fn_effect_row().map_err(test_error)?;
                if ret.ends_with("/ {io}") {
                    check_row(view, row.ok_or("missing io effect")?, "/ {io}", &["io"])?;
                } else {
                    assert!(row.is_none(), "{src}");
                }
                let result = view.fn_result_error().map_err(test_error)?;
                assert_eq!(result.is_inferred(), expected == inferred, "{src}");
                assert_eq!(result.is_explicit_union(), expected == union, "{src}");
                let written = |id| {
                    let range = view.type_range(id).map_err(test_error)?;
                    view.text_at(range).map_err(test_error)
                };
                let args = match result {
                    FnResultError::NotResult => None,
                    FnResultError::Inferred { ok, err }
                    | FnResultError::ExplicitUnion { ok, err }
                    | FnResultError::Explicit { ok, err } => Some((written(ok)?, written(err)?)),
                };
                assert_eq!(args, expected, "{src}");
            }
        }
        Ok(())
    }

    #[test]
    fn function_pointer_and_closure_keep_effect_syntax_and_entries() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        let cases: &[(&str, &[&str])] = &[
            ("/ {}", &[]),
            ("/ {diverge, state, suspend}", &["diverge", "state", "suspend"]),
            ("/ e", &["e"]),
            ("/ {diverge, ..e}", &["diverge", "e"]),
            ("/ {diverge, ..net}", &["diverge", "net"]),
            ("/ {panic, block, diverge, state, suspend, device, convergent}",
                &["panic", "block", "diverge", "state", "suspend", "device", "convergent"]),
            ("! {Alloc, Fs}", &["Alloc", "Fs"]),
        ];
        for &(syntax, names) in cases {
            let src = std::format!("fn f(cb: fn() {syntax}) {syntax} {{ || -> i32 {syntax} {{ 1 }} }}");
            let sig = lower_signature_with_extensions(
                &src, Edition::E2024, Extensions::BLAZE_2027, &mut TestCfg, alloc,
            ).map_err(test_error)?;
            let view = sig.view();
            assert!(view.diags.is_empty(), "{src}: {:?}", view.diags);
            check_row(view, view.fn_effect_row().map_err(test_error)?.ok_or("function row")?, syntax, names)?;
            let &[param] = view.rows(view.list(head::PARAMS)).map_err(test_error)? else { return Err(src.clone()) };
            let ty = Param::decode(param).map_err(test_error)?.ty.ok_or("parameter type")?;
            let TypeRef::FnPtr { effects: Some(id), .. } = view.ty(ty).map_err(test_error)? else {
                return Err(std::format!("missing fn pointer row in {src}"));
            };
            check_row(view, view.effect_row(id).map_err(test_error)?, syntax, names)?;

            let body = lower_body_with_extensions(
                &src, Edition::E2024, Extensions::BLAZE_2027, &mut TestCfg, &mut NoModule, alloc,
            ).map_err(test_error)?;
            let view = body.view();
            assert!(view.diags.is_empty(), "{src}: {:?}", view.diags);
            let (root, _) = view.body().ok_or("function body")?;
            let Expr::Block { tail: Some(tail), .. } = view.expr(root).map_err(test_error)? else {
                return Err("expected tail expression".into());
            };
            let Expr::Closure { row } = view.expr(tail).map_err(test_error)? else {
                return Err("expected closure".into());
            };
            let closure = Closure::decode(view.row(row).map_err(test_error)?).map_err(test_error)?;
            let row = view.effect_row(closure.effects.ok_or("closure row")?).map_err(test_error)?;
            check_row(view, row, syntax, names)?;
        }
        Ok(())
    }

    #[test]
    fn nested_slash_rows_diagnose_only_concrete_capabilities() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = Extensions::ALL_BLAZE;
        let src = "fn f(cb: fn() / {r#AlLoC, allocate}) { || -> i32 / {fS, ..net} { 1 } }";
        let sig = lower_signature_with_extensions(src, Edition::E2024, ext, &mut TestCfg, alloc)
            .map_err(test_error)?;
        let body = lower_body_with_extensions(src, Edition::E2024, ext, &mut TestCfg, &mut NoModule, alloc)
            .map_err(test_error)?;
        for (view, word) in [(sig.view(), "r#AlLoC"), (body.view(), "fS")] {
            let mut diags = view.diags();
            let diag = diags.next().ok_or("missing nested capability diagnostic")?.map_err(test_error)?;
            assert_eq!(diag.kind, DiagKind::CapabilityInEffectRow);
            assert_eq!(view.text_at(diag.range).map_err(test_error)?, word);
            assert!(diags.next().is_none());
        }
        Ok(())
    }

    #[test]
    fn marked_slash_only_enables_its_own_effect_row() -> Result<(), String> {
        use crate::body::{self, ItemWords, lower_body_words_expanding, lower_signature_words};
        use blaze_own::Alloc;

        struct NoCalls;
        impl body::Expand for NoCalls {
            fn expand_body<'out>(
                &mut self, _: body::BodyCall<'_>, _: &mut dyn body::Cfg, _: &mut body::BodyOut<'out>,
            ) -> body::Expansion using alloc: Alloc<'out> {
                body::Expansion::Unsupported
            }
        }

        let src = "fn f(cb: fn() / {fs}) / {net} { || -> i32 / {alloc} { 1 } }";
        let alloc = blaze_own::testing::heap().alloc();
        let pe = crate::parser_edition(Edition::E2024);
        let lexed = parser::LexedStr::new(pe, src);
        let mut input = lexed.to_input(pe);
        let (_, ranges) = with alloc = alloc { body::input_columns(&lexed, pe) };
        let (start, _) = ranges.iter().enumerate().filter(|(_, range)| range.get(src) == Some("/"))
            .nth(1).ok_or("missing marked slash")?;
        input.mark_extensions(start, Extensions::ALL_BLAZE);
        let item = ItemWords { words: input.words(), ranges: &ranges };
        let sig = lower_signature_words(src, item, Edition::E2024, &mut TestCfg, alloc).map_err(test_error)?;
        let body = lower_body_words_expanding(
            src, item, Edition::E2024, &mut TestCfg, &mut NoModule, &mut NoCalls, alloc,
        ).map_err(test_error)?;
        for (view, word) in [(sig.view(), "net"), (body.view(), "alloc")] {
            let mut diags = view.diags();
            let diag = diags.next().ok_or("missing marked capability diagnostic")?.map_err(test_error)?;
            assert_eq!(diag.kind, DiagKind::CapabilityInEffectRow);
            assert_eq!(view.text_at(diag.range).map_err(test_error)?, word);
            assert!(diags.next().is_none());
        }
        Ok(())
    }

    #[test]
    fn slash_capability_diagnostics_preserve_entries_and_exact_word_spans() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        let syntax = "/ {alloc, fs, net, Alloc, Fs, Net, r#AlLoC, panic, ..e}";
        let src = std::format!("fn f() {syntax} {{}}");
        let refused = ["alloc", "fs", "net", "Alloc", "Fs", "Net", "r#AlLoC"];
        for ext in [Extensions::NONE, Extensions::BLAZE_2027] {
            let sig = lower_signature_with_extensions(&src, Edition::E2024, ext, &mut TestCfg, alloc)
                .map_err(test_error)?;
            let view = sig.view();
            let row = view.fn_effect_row().map_err(test_error)?.ok_or("function row")?;
            check_row(view, row, syntax, &["alloc", "fs", "net", "Alloc", "Fs", "Net", "r#AlLoC", "panic", "e"])?;
            let mut diags = view.diags();
            if ext == Extensions::BLAZE_2027 {
                for word in refused {
                    let diag = diags.next().ok_or("missing capability diagnostic")?.map_err(test_error)?;
                    assert_eq!(diag.kind, DiagKind::CapabilityInEffectRow);
                    assert_eq!(view.text_at(diag.range).map_err(test_error)?, word);
                    assert_eq!(crate::wide(diag.range.raw().start), src.find(word).ok_or(word)?);
                }
            }
            assert!(diags.next().is_none());
        }
        Ok(())
    }
}

mod pipe {
    use super::{Extensions, TestCfg, test_error};
    use std::string::String;
    use crate::body::{
        DiagKind, Edition, Expr, ExprId, List, MatchSource, MethodCall, NoModule, PatId, Stmt, StmtId,
        ZirBodyView, lower_body, lower_body_with_extensions,
    };

    fn tail(view: ZirBodyView<'_>) -> Result<ExprId, String> {
        let (root, _) = view.body().ok_or("function body")?;
        let Expr::Block { tail: Some(id), .. } = view.expr(root).map_err(test_error)? else {
            return Err(std::format!("expected tail in {}", view.item()));
        };
        Ok(id)
    }

    fn text<'a>(view: ZirBodyView<'a>, id: ExprId) -> Result<&'a str, String> {
        view.text_at(view.expr_range(id).map_err(test_error)?).map_err(test_error)
    }

    fn clean_tail(view: ZirBodyView<'_>) -> Result<ExprId, String> {
        assert!(view.diags.is_empty(), "{}: {:?}", view.item(), view.diags);
        assert!(view.unhandled.is_empty(), "{}", view.item());
        tail(view)
    }

    // Check the callee (or method receiver) and the post-order edges of the actual result.
    fn call_args<'a>(view: ZirBodyView<'a>, id: ExprId, target: &str, method: bool) -> Result<&'a [u32], String> {
        let expr = view.expr(id).map_err(test_error)?;
        let (callee, args) = if method {
            let Expr::MethodCall { row, .. } = expr else { return Err(std::format!("expected method in {}", view.item())) };
            let call = MethodCall::decode(view.row(row).map_err(test_error)?).map_err(test_error)?;
            assert_eq!(view.name_text(call.name).map_err(test_error)?, "m");
            (call.receiver, call.args)
        } else {
            let Expr::Call { callee, args } = expr else { return Err(std::format!("expected call in {}", view.item())) };
            (callee, args)
        };
        assert_eq!(text(view, callee)?, target);
        let ids = view.ids(args).map_err(test_error)?;
        assert!(callee.0 < id.0 && ids.iter().all(|&arg| arg < id.0));
        Ok(ids)
    }

    fn check_args<'a>(
        view: ZirBodyView<'a>, args: List, values: &[&str], labels: &[(u32, &str, &str)],
    ) -> Result<&'a [u32], String> {
        let ids = view.ids(args).map_err(test_error)?;
        assert_eq!(ids.len(), values.len(), "{}", view.item());
        let list = view.call_arg_labels(args);
        let rows = view.rows(list).map_err(test_error)?;
        assert_eq!(rows.len(), labels.len());
        assert_eq!(view.has_named_args(args), !labels.is_empty());
        assert_eq!(view.call_arg_labels(List { start: args.start, len: 0 }), List::EMPTY);
        for ((index, &id), &value) in (0..args.len).zip(ids).zip(values) {
            assert_eq!(text(view, ExprId(id))?, value);
            let at = view.call_arg_label_at(args, index).map_err(test_error)?;
            assert_eq!(at.is_some(), labels.iter().any(|label| label.0 == index));
        }
        for (i, (&node, &(index, name, field))) in rows.iter().zip(labels).enumerate() {
            let label = view.call_arg_label(node).map_err(test_error)?;
            assert_eq!(label.arg_index, index);
            assert_eq!(view.call_arg_label_at(args, index).map_err(test_error)?, Some(label));
            assert_eq!(view.name_text(label.name).map_err(test_error)?, name);
            let spelling = view.name_range(label.name).map_err(test_error)?;
            let range = view.row_range(list.start + u32::try_from(i).map_err(test_error)?).map_err(test_error)?;
            assert_eq!(view.text_at(spelling).map_err(test_error)?, name);
            assert_eq!(view.text_at(range).map_err(test_error)?, field);
            assert_eq!(spelling.raw().start, range.raw().start);
        }
        assert_eq!(view.call_arg_label_at(args, args.len).map_err(test_error)?, None);
        Ok(ids)
    }

    #[test]
    fn named_arguments_keep_values_and_source_ranges_through_pipes() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        let offset = (0, "offset", "offset: 1");
        let len = (1, "len", "len: 2");
        let cases: &[(&str, &[&str], &[(u32, &str, &str)])] = &[
            ("fn p() { foo(offset: 1, len: 2) }", &["1", "2"], &[offset, len]),
            ("fn p() { foo(buf, offset: 1, len: 2) }", &["buf", "1", "2"],
                &[(1, "offset", "offset: 1"), (2, "len", "len: 2")]),
            ("fn p() { obj.read(buf, offset: x, len: y) }", &["buf", "x", "y"],
                &[(1, "offset", "offset: x"), (2, "len", "len: y")]),
            ("fn p() { x |> foo(offset: _, len: 2) }", &["x", "2"], &[(0, "offset", "offset: _"), len]),
            ("fn p() { x |> foo(len: 2) }", &["x", "2"], &[len]),
            ("fn p() { foo(buf, #[cfg(false)] offset: 1, len: 2) }", &["buf", "2"], &[len]),
            ("fn p() { foo(#[cfg(false)] offset: 1) }", &[], &[]),
            ("fn p() { foo(buf) }", &["buf"], &[]),
        ];
        for &(src, values, labels) in cases {
            let body = lower_body_with_extensions(
                src, Edition::E2024, Extensions::BLAZE_2027, &mut TestCfg, &mut NoModule, alloc,
            ).map_err(test_error)?;
            let view = body.view();
            let expr = view.expr(clean_tail(view)?).map_err(test_error)?;
            let args = if src.contains("obj.read") {
                let Expr::MethodCall { row, .. } = expr else { return Err(src.into()) };
                let method = MethodCall::decode(view.row(row).map_err(test_error)?).map_err(test_error)?;
                assert_eq!(text(view, method.receiver)?, "obj");
                assert_eq!(view.name_text(method.name).map_err(test_error)?, "read");
                method.args
            } else {
                let Expr::Call { callee, args } = expr else { return Err(src.into()) };
                assert_eq!(text(view, callee)?, "foo");
                args
            };
            check_args(view, args, values, labels)?;
        }
        Ok(())
    }

    #[test]
    fn nested_named_arguments_have_independent_label_lists() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn p() { f(a: g(b: 1)) }";
        let body = lower_body_with_extensions(
            src, Edition::E2024, Extensions::BLAZE_2027, &mut TestCfg, &mut NoModule, alloc,
        ).map_err(test_error)?;
        let view = body.view();
        let Expr::Call { args, .. } = view.expr(clean_tail(view)?).map_err(test_error)? else { return Err(src.into()) };
        let &[inner] = check_args(view, args, &["g(b: 1)"], &[(0, "a", "a: g(b: 1)")])? else { return Err(src.into()) };
        let Expr::Call { args, .. } = view.expr(ExprId(inner)).map_err(test_error)? else { return Err(src.into()) };
        check_args(view, args, &["1"], &[(0, "b", "b: 1")])?;
        Ok(())
    }

    #[test]
    fn missing_named_argument_value_reports_syntax_error() -> Result<(), String> {
        let body = lower_body_with_extensions(
            "fn p() { foo(offset:) }", Edition::E2024, Extensions::BLAZE_2027,
            &mut TestCfg, &mut NoModule, blaze_own::testing::heap().alloc(),
        ).map_err(test_error)?;
        assert!(body.view().diags().any(|d| matches!(d, Ok(d) if d.kind == DiagKind::Syntax)));
        Ok(())
    }

    fn hoisted_call(view: ZirBodyView<'_>, block: ExprId) -> Result<(PatId, ExprId, ExprId), String> {
        let Expr::Block { stmts, tail: Some(call), .. } = view.expr(block).map_err(test_error)?
            else { return Err(view.item().into()) };
        let &[stmt] = view.ids(stmts).map_err(test_error)? else { return Err(view.item().into()) };
        let Stmt::Let { pat, init: Some(lhs), else_: None, .. } = view.stmt(StmtId(stmt)).map_err(test_error)?
            else { return Err(view.item().into()) };
        assert!(call.0 < block.0);
        Ok((pat, lhs, call))
    }

    #[test]
    fn chained_calls_feed_postfix_and_piped_match() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "fn p() { (a |> f(1) |> g(2, _)).match { Some(v) => v, None => 0 } }",
            "fn p() { a |> f(1) |> g(2, _) |> match { Some(v) => v, None => 0 } }",
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(test_error)?;
            let view = body.view();
            let Expr::Match { scrutinee, source: MatchSource::Normal, .. } =
                view.expr(clean_tail(view)?).map_err(test_error)? else { return Err(src.into()) };
            let block = if src.contains(".match") {
                let Expr::Paren(inner) = view.expr(scrutinee).map_err(test_error)? else { return Err(src.into()) };
                inner
            } else {
                scrutinee
            };
            let (pat, f, g) = hoisted_call(view, block)?;
            let &[two, local] = call_args(view, g, "g", false)? else { return Err(src.into()) };
            assert_eq!(text(view, ExprId(two))?, "2");
            assert!(matches!(view.expr(ExprId(local)), Ok(Expr::Local { pat: binding, .. }) if binding == pat));
            let &[a, one] = call_args(view, f, "f", false)? else { return Err(src.into()) };
            assert_eq!((text(view, ExprId(a))?, text(view, ExprId(one))?), ("a", "1"));
        }
        Ok(())
    }

    #[test]
    fn pure_targets_insert_or_substitute_without_a_block() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, target, expected) in [
            ("fn p() { x |> obj.m(a) }", "obj", ("x", "a")),
            ("fn p() { x |> obj.m(a, _) }", "obj", ("a", "x")),
            ("fn p() { x |> f(_, a) }", "f", ("x", "a")),
            ("fn p() { x |> f(a, _) }", "f", ("a", "x")),
            ("fn p() { x |> f(_, side()) }", "f", ("x", "side()")),
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(test_error)?;
            let view = body.view();
            let &[a, b] = call_args(view, clean_tail(view)?, target, target == "obj")? else { return Err(src.into()) };
            assert_eq!((text(view, ExprId(a))?, text(view, ExprId(b))?), expected);
            for &node in view.exprs {
                assert_ne!(Expr::decode(node).map_err(test_error)?, Expr::Underscore, "{src}");
            }
        }
        Ok(())
    }

    #[test]
    fn a_middle_placeholder_preserves_both_neighbors() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, target) in [
            ("fn p() { x |> f(a, _, b) }", "f"),
            ("fn p() { x |> obj.m(a, _, b) }", "obj"),
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(test_error)?;
            let view = body.view();
            let &[a, x, b] = call_args(view, clean_tail(view)?, target, target == "obj")?
                else { return Err(src.into()) };
            assert_eq!([text(view, ExprId(a))?, text(view, ExprId(x))?, text(view, ExprId(b))?], ["a", "x", "b"]);
        }
        Ok(())
    }

    #[test]
    fn effectful_predecessors_force_a_single_lhs_binding() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, target, other) in [
            ("fn p() { side1() |> f(side2(), _) }", "f", "side2()"),
            ("fn p(a: i32) { side1() |> f(a, _) }", "f", "a"),
            ("fn p() { side1() |> make_obj().m(a) }", "make_obj()", "a"),
            ("fn p() { side1() |> get_fn()(a) }", "get_fn()", "a"),
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(test_error)?;
            let view = body.view();
            let (pat, lhs, call) = hoisted_call(view, clean_tail(view)?)?;
            assert!(call_args(view, lhs, "side1", false)?.is_empty());
            let &[a, b] = call_args(view, call, target, target == "make_obj()")? else { return Err(src.into()) };
            let (local, arg) = if target == "f" { (ExprId(b), ExprId(a)) } else { (ExprId(a), ExprId(b)) };
            assert_eq!(text(view, arg)?, other);
            assert!(matches!(view.expr(local), Ok(Expr::Local { pat: binding, .. }) if binding == pat));
            assert_eq!(view.expr_range(local).map_err(test_error)?, view.expr_range(lhs).map_err(test_error)?);
            assert_eq!(text(view, local)?, "side1()");
            assert!(lhs.0 < local.0);
        }
        Ok(())
    }

    #[test]
    fn static_path_read_follows_pipe_assignment() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn p() { { N = 1; 2 } |> pair(crate::N, _) }";
        let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(test_error)?;
        let view = body.view();
        let (pat, lhs, call) = hoisted_call(view, clean_tail(view)?)?;
        assert_eq!(text(view, lhs)?, "{ N = 1; 2 }");
        let &[path, local] = call_args(view, call, "pair", false)? else { return Err(src.into()) };
        assert_eq!(text(view, ExprId(path))?, "crate::N");
        assert!(matches!(view.expr(ExprId(local)), Ok(Expr::Local { pat: binding, .. }) if binding == pat));
        Ok(())
    }

    #[test]
    fn misplaced_placeholders_report_only_the_offending_bytes() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "fn p() { x |> f(_, _) }",
            "fn p() { x |> obj.m(_, a, _) }",
            "fn p() { x |> _ }",
            "fn p() { x |> f(g(_)) }",
            "fn p() { x |> f(a, _ + 1) }",
            "fn p() { x |> obj.m(Some(_)) }",
            "fn p() { x |> (f(_)) }",
            "fn p() { x |> (_)(a) }",
            "fn p() { x |> _.m(a) }",
            "fn p() { x |> f({ let a = g(_); a }) }",
            "fn p() { x |> f({ g(_); 2 }) }",
            "fn p() { x |> f({ _ = g(_); 2 }) }",
            "fn p() { x |> f({ a[g(_)] = 1; 2 }) }",
            r#"fn p() { x |> f({ builtin # asm("{0}", in(reg) g(_)); 2 }) }"#,
            "fn p() { x |> f(|_| g(_)) }",
            "fn p() { x |> f(match y { v if g(_) => v, 0 => 1 }) }",
            "fn p() { x |> f(match y { _ => g(_) }) }",
            "fn p() { x |> f(S { value: g(_) }) }",
            "fn p() { a |> f(1) |> g(2, _).match { Some(v) => v, None => 0 } }",
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(test_error)?;
            let view = body.view();
            let mut diags = view.diags();
            let diag = diags.next().ok_or(src)?.map_err(test_error)?;
            assert_eq!(diag.kind, DiagKind::Syntax, "{src}");
            assert_eq!(crate::wide(diag.range.raw().start), src.rfind('_').ok_or(src)?, "{src}");
            assert_eq!(view.text_at(diag.range).map_err(test_error)?, "_");
            assert!(diags.next().is_none(), "{src}");
            assert_eq!(view.expr(tail(view)?).map_err(test_error)?, Expr::Missing);
        }
        Ok(())
    }

    #[test]
    fn all_extra_and_nested_holes_are_diagnosed_and_cleared() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn p() { x |> f(_, _, _, g(_), h(_)) }";
        let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(test_error)?;
        let view = body.view();
        assert_eq!(view.expr(tail(view)?).map_err(test_error)?, Expr::Missing);
        assert_eq!(view.diags().count(), 4);
        for (offset, _) in src.match_indices('_').skip(1) {
            let mut found = false;
            for diag in view.diags() {
                let d = diag.map_err(test_error)?;
                if d.kind == DiagKind::Syntax && crate::wide(d.range.raw().start) == offset {
                    assert_eq!(view.text_at(d.range).map_err(test_error)?, "_");
                    found = true;
                }
            }
            assert!(found, "missing placeholder diagnostic at {offset}");
        }
        for &node in view.exprs {
            assert_ne!(Expr::decode(node).map_err(test_error)?, Expr::Underscore, "{src}");
        }
        Ok(())
    }

    #[test]
    fn assignment_places_patterns_and_inner_pipes_own_their_underscores() -> Result<(), String> {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "fn p() { x |> f({ _ = 1; 2 }) }",
            "fn p() { x |> f({ (_) = 1; 2 }) }",
            r#"fn p() { x |> f({ builtin # asm("{0}", out(reg) _); 2 }) }"#,
            "fn p() { x |> f(|_| 2) }",
            "fn p() { x |> f(match y { _ => 2 }) }",
            "fn p() { x |> f(y |> g(_)) }",
        ] {
            let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc).map_err(test_error)?;
            let view = body.view();
            let &[x, arg] = call_args(view, clean_tail(view)?, "f", false)? else { return Err(src.into()) };
            assert_eq!(text(view, ExprId(x))?, "x");
            if src.contains("g(_)") {
                let &[y] = call_args(view, ExprId(arg), "g", false)? else { return Err(src.into()) };
                assert_eq!(text(view, ExprId(y))?, "y");
            }
        }
        Ok(())
    }
}

#[test]
fn elvis_pipe_errdefer_fstring_and_delegation_lower_cleanly_in_zir() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();

    // 1. Elvis `?:` + `try { ... }` desugar into Option `match` + `Try` lang items with zero errors.
    let elvis_src = "fn f(a: Option<i32>, u: Option<U>) -> i32 { let _ = a ?: 7; try { u?.profile?.age } ?: expensive() }";
    let elvis_body = body::lower_body(elvis_src, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    let ev = elvis_body.view();
    assert!(ev.diags.is_empty(), "elvis diags: {:?}", ev.diags);
    assert!(ev.unhandled.is_empty(), "elvis unhandled: {:?}", ev.unhandled);
    assert!(ev.langs & body::LangItem::OptionSome.bit() != 0, "elvis must reference Option::Some");
    assert!(ev.langs & body::LangItem::OptionNone.bit() != 0, "elvis must reference Option::None");
    assert!(ev.langs & body::LangItem::TryTraitFromOutput.bit() != 0, "try block must reference Try::from_output");

    // 2. Pipe `x |> double |> add(3)` binds double(x) before calling add with the result and 3.
    let pipe_src = "fn f(x: i32) -> i32 { x |> double |> add(3) }";
    let pipe_body = body::lower_body(pipe_src, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    let pv = pipe_body.view();
    assert!(pv.diags.is_empty(), "pipe diags: {:?}", pv.diags);
    assert!(pv.unhandled.is_empty(), "pipe unhandled: {:?}", pv.unhandled);
    let mut expected_counts = [1u32, 2].into_iter();
    for &node in pv.exprs {
        let e = body::Expr::decode(node).map_err(test_error)?;
        assert!(!matches!(e, body::Expr::Binary { .. }), "pipe must not remain a Binary node");
        if let body::Expr::Call { args, .. } = e {
            assert_eq!(expected_counts.next(), Some(args.len), "unexpected pipe call arity");
        }
    }
    assert_eq!(expected_counts.next(), None, "expected double(x) and add(tmp, 3)");

    // 3. `errdefer` emits `Stmt::Let` + `Stmt::Expr(Expr::Defer(..))` directly inside the block's
    //    statement list, plus `Try::branch` disarming on `Ok`/`Some` returns and root tail.
    let errdefer_src = "fn load() -> Result<i32, ()> { errdefer { cleanup(); } if fail() { return Err(()); } Ok(1) }";
    let errdefer_body = body::lower_body(errdefer_src, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    let dv = errdefer_body.view();
    assert!(dv.diags.is_empty(), "errdefer diags: {:?}", dv.diags);
    assert!(dv.unhandled.is_empty(), "errdefer unhandled: {:?}", dv.unhandled);
    let root = body::ExprId(dv.head_opt(body::head::ROOT).ok_or("missing root expr")?);
    let body::Expr::Block { stmts: root_stmts, .. } = dv.expr(root).map_err(test_error)? else {
        return Err("expected root block".into());
    };
    let root_stmt_ids = dv.ids(root_stmts).map_err(test_error)?;
    let mut saw_let = false;
    let mut saw_defer_stmt = false;
    for &sid in root_stmt_ids {
        match dv.stmt(body::StmtId(sid)).map_err(test_error)? {
            body::Stmt::Let { .. } => saw_let = true,
            body::Stmt::Expr { expr, .. } => {
                saw_defer_stmt |= matches!(dv.expr(expr).map_err(test_error)?, body::Expr::Defer(_));
            }
            body::Stmt::Item { .. } => {}
        }
    }
    assert!(saw_let && saw_defer_stmt, "errdefer must place both armed-flag let and Expr::Defer in root block stmts");
    assert!(dv.langs & body::LangItem::TryTraitBranch.bit() != 0, "errdefer return/tail must check Try::branch");
    assert!(dv.langs & body::LangItem::TryTraitFromOutput.bit() != 0, "errdefer ok path must use Try::from_output");
    assert!(dv.langs & body::LangItem::TryTraitFromResidual.bit() != 0, "errdefer err path must use FromResidual");

    // 4. `f"hello \u{1f600} {user.name} ({items.len():x}) {'a: loop { break 'a 1; }}"` lowers to
    //    `Expr::FormatArgs` keeping `\u{1f600}` intact as text and not splitting on `'a:`.
    let fstr_src = r#"fn fmt_user(user: &U, items: &[i32]) { let _ = f"hello \u{1f600} {user.name} ({items.len():x}) {'a: loop { break 'a 1; }}"; }"#;
    let fstr_body = body::lower_body(fstr_src, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    let fv = fstr_body.view();
    assert!(fv.diags.is_empty(), "f-string diags: {:?}", fv.diags);
    assert!(fv.unhandled.is_empty(), "f-string unhandled: {:?}", fv.unhandled);
    let mut fmt_row = None;
    for &node in fv.exprs {
        if let body::Expr::FormatArgs { row } = body::Expr::decode(node).map_err(test_error)? {
            fmt_row = Some(row);
            break;
        }
    }
    let row = fmt_row.ok_or("f-string must lower to Expr::FormatArgs")?;
    let fa = fv.format_args(fv.row(row).map_err(test_error)?).map_err(test_error)?;
    assert_eq!(fa.args.len, 3, "expected 3 interpolated expression args");
    assert_eq!(fa.pieces.len, 6, "expected 3 text pieces + 3 arg pieces");

    // 5. Trait delegation signature stores `delegate_expr` in `head::DELEGATE`.
    let del_src = "impl Greeter for Wrapper by self.inner;";
    let del_sig = body::lower_signature(del_src, body::Edition::E2024, &mut TestCfg, alloc)
        .map_err(test_error)?;
    let sv = del_sig.view();
    assert!(sv.diags.is_empty(), "delegated impl diags: {:?}", sv.diags);
    assert_eq!(sv.delegate_expr(), Some("self.inner"));
    Ok(())
}

#[test]
fn impl_header_stops_at_the_outer_angle_only() -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let edition = blaze_surface::Edition::E2024;
    let text = "impl<'a, #[attr(x => y)] F: Fn(&'a T) -> A<B<T>>, T, const N: usize = { 4 >> 1 },> const Trait<F> for S<T, N> where T: Copy";
    let header = with alloc = alloc { impl_header(text, edition) }.map_err(test_error)?;
    assert_eq!(header.params.as_slice(), &["F", "T", "N"]);
    assert_eq!(header.flags, blaze_surface::ImplFlags::CONST);
    assert_eq!(header.trait_, Some("Trait<F>"));
    assert_eq!(header.self_ty, "S<T, N>");
    for bad in ["impl<T: Fn() -> A<T>", "impl<T)> S", "impl<#[a(>] T> S"] {
        let result = with alloc = alloc { impl_header(bad, edition) };
        assert!(matches!(result, Err(HeaderError::Unclosed)), "{bad}");
    }
    Ok(())
}

#[test]
fn input_mark_preserves_nested_call_order_and_ends() -> Result<(), std::string::String> {
    use blaze_surface::{PathKind, Range};
    use body_paths::{InputMark, input_mark};

    let alloc = blaze_own::testing::heap().alloc();
    let call = |end: u32| nested::NestedCall {
        block: 0,
        path: Range::new(0, 1),
        range: Range::new(0, end),
        expr: false,
        attrs: Range::new(0, 0),
        elem_attrs: Range::new(0, 0),
    };
    let depth = 128u32;
    let repeats = usize::try_from(depth).map_err(test_error)?;
    let text = std::format!("m!({}::a::b![fn f()]{} )", "n!(".repeat(repeats), ")".repeat(repeats));
    let len = u32::try_from(text.len()).map_err(test_error)?;
    let mut seen = 0u32;
    let mark = input_mark(&text, &call(len), &mut |path, range| {
        let start = 3 + 3 * seen;
        let end = len - 2 - seen;
        assert_eq!(range, Range::new(start, end));
        if seen == depth {
            assert_eq!(path.kind, PathKind::Abs);
            assert_eq!(path.segments(), &["a", "b"]);
        } else {
            assert_eq!(path.segments(), &["n"]);
        }
        seen += 1;
        true
    }, alloc);
    assert_eq!(seen, depth + 1);
    assert_eq!(mark, Some(InputMark::ItemWord("fn")));

    let broken = "m!(a![b!{x]  ";
    let broken_len = u32::try_from(broken.len()).map_err(test_error)?;
    let mark = input_mark(broken, &call(broken_len), &mut |path, range| {
        if path.segments() == &["a"] {
            assert_eq!(range, Range::new(3, broken_len));
            true
        } else {
            false
        }
    }, alloc);
    assert_eq!(mark, Some(InputMark::Call(Range::new(6, 11))));
    Ok(())
}

#[test]
fn cfg_unescapes_string_values_and_refuses_malformed_raw_literals_without_panicking() -> Result<(), std::string::String> {
    struct MatchMacos {
        saw_macos: bool,
        calls: u32,
    }
    impl body::Cfg for MatchMacos {
        fn atom(&mut self, name: &str, value: Option<&str>) -> body::CfgAnswer {
            self.calls += 1;
            if name == "target_os" && value == Some("macos") {
                self.saw_macos = true;
                body::CfgAnswer::Yes
            } else {
                body::CfgAnswer::No
            }
        }
    }

    let alloc = blaze_own::testing::heap().alloc();

    // 1. Escaped string literal in #[cfg(target_os = "\x6dacos")] must decode to "macos"
    //    and keep the guarded `return 1;` statement.
    let mut cfg = MatchMacos { saw_macos: false, calls: 0 };
    let escaped_src = "fn f() -> u8 { #[cfg(target_os = \"\\x6dacos\")] return 1; 2 }";
    let escaped_body = body::lower_body(escaped_src, body::Edition::E2024, &mut cfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    assert!(cfg.saw_macos, "cfg predicate must receive unescaped value \"macos\"");
    let ev = escaped_body.view();
    assert!(ev.diags.is_empty(), "escaped cfg diags: {:?}", ev.diags);
    let has_return = ev.exprs.iter().any(|&node| {
        matches!(body::Expr::decode(node), Ok(body::Expr::Return { .. }))
    });
    assert!(has_return, "guarded return statement must survive escaped cfg predicate");

    // 2. Malformed raw string with non-ASCII suffix (`r""é`) must neither panic on UTF-8
    //    boundary slicing nor query `cfg.atom` with bogus raw bytes.
    let mut bad_cfg = MatchMacos { saw_macos: false, calls: 0 };
    let bad_cfg_src = "fn f() { #[cfg(feature = r\"\"é)] let _ = 1; }";
    let bad_cfg_body = body::lower_body(bad_cfg_src, body::Edition::E2024, &mut bad_cfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    assert_eq!(bad_cfg.calls, 0, "malformed raw cfg string must not invoke cfg.atom");
    assert!(!bad_cfg_body.view().diags.is_empty(), "malformed raw cfg string must emit a syntax diagnostic");

    // 3. Malformed raw string in `format_args!(r""é)` must also refuse without UTF-8 panic.
    let bad_fmt_src = "fn f() { let _ = format_args!(r\"\"é); }";
    let _bad_fmt_body = body::lower_body(bad_fmt_src, body::Edition::E2024, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;

    // 4. Raw byte string length must reject suffixed raw literals instead of slicing unchecked.
    assert_eq!(body::lit::lit_of(parser::SyntaxKind::BYTE_STRING, "br#\"ab\"#"), Some(body::Lit::ByteStr(2)));
    assert_eq!(body::lit::lit_of(parser::SyntaxKind::BYTE_STRING, "br\"\"foo"), None);
    assert_eq!(body::lit::lit_of(parser::SyntaxKind::BYTE_STRING, "br\"\"é"), None);
    Ok(())
}

fn test_error(e: impl core::fmt::Debug) -> std::string::String {
    std::format!("{e:?}")
}

fn check_replayed_body(
    src: &str,
    check: impl Fn(body::ZirBodyView<'_>) -> Result<(), std::string::String>,
) -> Result<(), std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let ext = Extensions::BLAZE_2027;
    let direct = body::lower_body_with_extensions(
        src, body::Edition::E2024, ext, &mut TestCfg, &mut body::NoModule, alloc,
    ).map_err(test_error)?;
    let file = guard(with alloc = alloc {
        lower_file(src.as_bytes(), Edition::CURRENT, ext)
    }.map_err(test_error)?, alloc);
    assert_eq!(file.view().outline().errors().count(), 0, "{src}");
    let replay = file.lower_item_body(0, &mut TestCfg, &mut body::NoModule, alloc)
        .map_err(test_error)?;
    for view in [direct.view(), replay.view()] {
        assert!(view.diags.is_empty(), "{src}: {:?}", view.diags);
        assert!(view.body().is_some(), "{src}");
        check(view)?;
    }
    Ok(())
}

#[test]
fn bare_pattern_paths_decode_every_segment() -> Result<(), std::string::String> {
    use body::{Pat, Segment, ValueName, ValueNames};

    struct Answer(ValueName);
    impl ValueNames for Answer {
        fn value_name(&mut self, name: &str) -> ValueName {
            assert_eq!(name, "K");
            self.0
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    for kind in [ValueName::Const, ValueName::UnitStruct, ValueName::UnitVariant] {
        let lowered = body::lower_body(
            "fn f() { match x { K => 1 } }", body::Edition::E2024, &mut TestCfg, &mut Answer(kind), alloc,
        ).map_err(test_error)?;
        let view = lowered.view();
        assert!(view.diags.is_empty(), "{:?}", view.diags);
        let &[pat] = view.pats else { return Err("expected one bare pattern".into()) };
        let Pat::Path(id) = Pat::decode(pat).map_err(test_error)? else { return Err("expected path".into()) };
        let path = view.path(id).map_err(test_error)?;
        let &[row] = view.segments(path).map_err(test_error)? else { return Err("expected one segment".into()) };
        let name = Segment::decode(row).map_err(test_error)?.name.ok_or("missing segment name")?;
        assert_eq!(view.name_text(name).map_err(test_error)?, "K");
        assert_eq!(view.callable_path_effect_row(row).map_err(test_error)?, None);
    }
    Ok(())
}

#[test]
fn is_ranges_distinguish_operators_from_qualified_bounds() -> Result<(), std::string::String> {
    use body::{BinOp, Expr, ExprId, Lit, Pat};

    let int = Pat::Lit(Lit::Int(None));
    let negative = Pat::NegLit(Lit::Int(None));
    for (src, binary, lower, upper) in [
        ("fn f() { let ok = x is 1..; }", None, int, None),
        ("fn f() { let ok = x is 1.. && ready; }", Some((BinOp::And, "ready")), int, None),
        ("fn f() { let ok = x is 1.. < flag; }", Some((BinOp::Lt, "flag")), int, None),
        ("fn f() { let ok = x is 1.. - flag; }", Some((BinOp::Sub, "flag")), int, None),
        ("fn f() { let ok = x is 1.. <= flag; }", Some((BinOp::Le, "flag")), int, None),
        ("fn f() { let ok = x is 1.. << 2; }", Some((BinOp::Shl, "2")), int, None),
        ("fn f() { let ok = x is -5..-1; }", None, negative, Some("-1")),
        ("fn f() { let ok = x is 1..<T as Tr>::MAX; }", None, int, Some("<T as Tr>::MAX")),
    ] {
        check_replayed_body(src, |view| {
            let count = u32::try_from(view.exprs.len()).map_err(test_error)?;
            let mut found = (0..count).map(ExprId).filter_map(|id| view.is_pattern_expr(id).map(|info| (id, info)));
            let (test, info) = found.next().ok_or("missing is expression")?;
            assert!(found.next().is_none());
            if let Some((expected, right)) = binary {
                let rhs = (0..count).map(ExprId).find_map(|id| {
                    if let Ok(Expr::Binary { op, lhs, rhs }) = view.expr(id) {
                        return (op == expected && lhs == test).then_some(rhs);
                    }
                    None
                }).ok_or("missing binary operator after range")?;
                let range = view.expr_range(rhs).map_err(test_error)?;
                assert_eq!(view.text_at(range).map_err(test_error)?, right);
            }
            let Pat::Range { lo: Some(lo), hi, inclusive: false } = view.pat(info.pat).map_err(test_error)?
                else { return Err(src.into()) };
            assert_eq!(view.pat(lo).map_err(test_error)?, lower);
            assert_eq!(hi.is_some(), upper.is_some());
            if let (Some(hi), Some(bound)) = (hi, upper) {
                let pat = view.pat(hi).map_err(test_error)?;
                if bound.starts_with('-') {
                    assert_eq!(pat, negative);
                } else {
                    assert!(matches!(pat, Pat::Path(_)));
                }
                let range = view.pat_range(hi).map_err(test_error)?;
                assert_eq!(view.text_at(range).map_err(test_error)?, bound);
            }
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn boolean_is_matches_are_reachable_and_postordered() -> Result<(), std::string::String> {
    use body::{Arm, BinOp, Expr, Stmt, StmtId, UnOp};

    for src in [
        "fn f() { if x is Some(v) || ready {} }",
        "fn f() { if !(x is Some(v)) {} }",
        "fn f() { let ok = x is Some(v); }",
        "fn f() { let ok = x is E::A != flag; }",
        "fn f() { let ok = x is Foo != bar; }",
    ] {
        check_replayed_body(src, |view| {
            let (root, _) = view.body().ok_or("missing body")?;
            let Expr::Block { stmts, tail, .. } = view.expr(root).map_err(test_error)? else { return Err(src.into()) };
            let mut seen = std::vec::Vec::new();
            seen.push(root);
            let operand = if let Some(id) = tail {
                let Expr::If { cond, then, else_: None } = view.expr(id).map_err(test_error)? else { return Err(src.into()) };
                seen.extend([id, then]);
                cond
            } else {
                let &[stmt] = view.ids(stmts).map_err(test_error)? else { return Err(src.into()) };
                let Stmt::Let { init: Some(init), .. } = view.stmt(StmtId(stmt)).map_err(test_error)?
                    else { return Err(src.into()) };
                init
            };
            let id = if src.contains("!=") || src.contains("||") {
                let Expr::Binary { op, lhs, rhs } = view.expr(operand).map_err(test_error)? else { return Err(src.into()) };
                assert_eq!(op, if src.contains("!=") { BinOp::Ne } else { BinOp::Or });
                seen.extend([operand, rhs]);
                lhs
            } else if src.contains("!(") {
                let Expr::Unary { op: UnOp::Not, operand: paren } = view.expr(operand).map_err(test_error)?
                    else { return Err(src.into()) };
                let Expr::Paren(inner) = view.expr(paren).map_err(test_error)? else { return Err(src.into()) };
                seen.extend([operand, paren]);
                inner
            } else {
                operand
            };
            let Expr::Match { scrutinee, arms, .. } = view.expr(id).map_err(test_error)? else { return Err(src.into()) };
            assert!(view.is_pattern_expr(id).is_some(), "{src}");
            assert!(scrutinee.0 < id.0);
            seen.extend([id, scrutinee]);
            let &[yes, no] = view.rows(arms).map_err(test_error)? else { return Err(src.into()) };
            for row in [yes, no] {
                let arm = Arm::decode(row).map_err(test_error)?;
                assert!(arm.body.0 < id.0);
                seen.push(arm.body);
            }
            seen.sort_unstable_by_key(|id| id.0);
            assert_eq!(seen.len(), view.exprs.len(), "{src}");
            for (index, id) in seen.into_iter().enumerate() {
                assert_eq!(id.ix(), index, "{src}");
            }
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn nested_pattern_guards_emit_no_expressions_or_bindings() -> Result<(), std::string::String> {
    use body::{DiagKind, Expr, ExprId, Lit, Stmt, StmtId};

    let src = "fn f() { let (a if x is Some(v), b) = (v, 2); }";
    check_replayed_body(src, |view| {
        let (root, _) = view.body().ok_or("missing body")?;
        let Expr::Block { stmts, .. } = view.expr(root).map_err(test_error)? else { return Err(src.into()) };
        let &[stmt] = view.ids(stmts).map_err(test_error)? else { return Err(src.into()) };
        let Stmt::Let { init: Some(init), .. } = view.stmt(StmtId(stmt)).map_err(test_error)?
            else { return Err(src.into()) };
        let Expr::Tuple { elems } = view.expr(init).map_err(test_error)? else { return Err(src.into()) };
        let &[read, two] = view.ids(elems).map_err(test_error)? else { return Err(src.into()) };
        assert!(matches!(view.expr(ExprId(read)).map_err(test_error)?, Expr::Path(_)));
        assert_eq!(view.expr(ExprId(two)).map_err(test_error)?, Expr::Lit(Lit::Int(None)));
        assert_eq!(view.exprs.len(), 4, "only the block, tuple and its two elements");
        Ok(())
    })?;

    let malformed = body::lower_body_with_extensions(
        "fn f() { let (a if x + , b) = (v, 2); }",
        body::Edition::E2024, Extensions::BLAZE_2027,
        &mut TestCfg, &mut body::NoModule, blaze_own::testing::heap().alloc(),
    ).map_err(test_error)?;
    assert!(malformed.view().diags().any(|d| matches!(d, Ok(d) if d.kind == DiagKind::Syntax)));
    Ok(())
}

#[test]
fn guard_is_binds_only_through_its_own_arm() -> Result<(), std::string::String> {
    use body::{Arm, BinOp, Expr, Pat, PatId};

    let src = "fn f() { match t { _ if x is Some(v) && v > 0 => v, _other => v } }";
    check_replayed_body(src, |view| {
        let (root, _) = view.body().ok_or("missing body")?;
        let Expr::Block { tail: Some(tail), .. } = view.expr(root).map_err(test_error)? else { return Err(src.into()) };
        let Expr::Match { arms, .. } = view.expr(tail).map_err(test_error)? else { return Err(src.into()) };
        let &[first, next] = view.rows(arms).map_err(test_error)? else { return Err(src.into()) };
        let first = Arm::decode(first).map_err(test_error)?;
        let next = Arm::decode(next).map_err(test_error)?;
        let guard = first.guard.ok_or("missing guard")?;
        let Expr::Binary { op: BinOp::And, lhs, rhs } = view.expr(guard).map_err(test_error)? else { return Err(src.into()) };
        let test = view.is_pattern_expr(lhs).ok_or("missing is")?;
        assert!(test.in_condition_chain);
        let Pat::TupleStruct { elems, .. } = view.pat(test.pat).map_err(test_error)? else { return Err(src.into()) };
        let &[binding] = view.ids(elems).map_err(test_error)? else { return Err(src.into()) };
        let Expr::Binary { op: BinOp::Gt, lhs: read, .. } = view.expr(rhs).map_err(test_error)? else { return Err(src.into()) };
        for id in [read, first.body] {
            let Expr::Local { pat, .. } = view.expr(id).map_err(test_error)? else { return Err(src.into()) };
            assert_eq!(pat, PatId(binding));
        }
        assert!(matches!(view.expr(next.body).map_err(test_error)?, Expr::Path(_)));
        Ok(())
    })
}

#[test]
fn is_pattern_bindings_follow_positive_condition_chains() -> Result<(), std::string::String> {
    use body::{Arm, Expr, ExprId, Lit, Pat};

    for (src, lets, matches, local_reads) in [
        ("fn f() { if x is Some(v) && v > 0 { v } else { v }; v }", 1, 0, 2),
        ("fn f() { while iter.next() is Some(v) && !v.done() { v; } v }", 1, 0, 2),
        ("fn f() { let ok = tok is (A | B); ok }", 0, 1, 0),
        ("fn f() { let ok = tok is A | B; ok }", 0, 1, 0),
        ("fn f() { if !(x is Some(v)) { v } else { v } }", 0, 1, 0),
        ("fn f() { if a is Some(v) || b is Some(y) { v } }", 0, 2, 0),
        ("fn f() { if a is Some(v) && check(v) || fallback { v } }", 0, 1, 0),
        ("fn f() { if (a is Some(v) && b is Some(y)) || fallback { v } }", 0, 2, 0),
        ("fn f() { match t { _ if x is Some(v) && v > 0 => v, _other => 0 } }", 1, 0, 2),
        ("fn f() { if (a is Some(v)) && check(v) { v } else { v } }", 1, 0, 2),
        ("fn f() { if let Some(v) = x { v }; match y { None => false } }", 0, 0, 1),
    ] {
        check_replayed_body(src, |view| {
            let mut observed = (0, 0, 0);
            let count = u32::try_from(view.exprs.len()).map_err(test_error)?;
            for id in (0..count).map(ExprId) {
                let expr = view.expr(id).map_err(test_error)?;
                if let Expr::Local { .. } = expr {
                    let range = view.expr_range(id).map_err(test_error)?;
                    if view.text_at(range).map_err(test_error)? == "v" {
                        let after_then = src.find("else").or_else(|| src.rfind("} v"));
                        if let Some(limit) = after_then {
                            assert!(crate::wide(range.raw().start) < limit, "binding escaped in {src}");
                        }
                        observed.2 += 1;
                    }
                }
                let Some(info) = view.is_pattern_expr(id) else {
                    assert!(!matches!(expr, Expr::Let { .. }) || src.contains("if let"), "{src}");
                    continue;
                };
                if info.in_condition_chain {
                    assert_eq!(expr, Expr::Let { pat: info.pat, init: info.scrutinee });
                    observed.0 += 1;
                } else {
                    let Expr::Match { scrutinee, arms, source: body::MatchSource::Elvis } = expr else { return Err(src.into()) };
                    assert_eq!(scrutinee, info.scrutinee);
                    assert!(scrutinee.0 < id.0);
                    let &[yes, no] = view.rows(arms).map_err(test_error)? else { return Err(src.into()) };
                    let yes = Arm::decode(yes).map_err(test_error)?;
                    let no = Arm::decode(no).map_err(test_error)?;
                    assert_eq!(yes.pat, info.pat);
                    assert_eq!(view.pat(no.pat).map_err(test_error)?, Pat::Wild);
                    for (arm, result) in [(yes, true), (no, false)] {
                        assert!(arm.body.0 < id.0);
                        assert_eq!(arm.guard, None);
                        assert_eq!(view.expr(arm.body).map_err(test_error)?, Expr::Lit(Lit::Bool(result)));
                    }
                    observed.1 += 1;
                }
            }
            assert_eq!(observed, (lets, matches, local_reads), "{src}");
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn direct_parameter_defaults_survive_signature_and_body_replay() -> Result<(), std::string::String> {
    use body::{Param, ParamFlags, RowIdx};

    let src = "fn connect(host: Url, timeout: u64 = 5000) { timeout }";
    let check = |view: body::ZirBodyView<'_>| -> Result<(), std::string::String> {
        let list = view.fn_param_rows().ok_or("missing parameter rows")?;
        let &[host, timeout] = view.rows(list).map_err(test_error)? else { return Err(src.into()) };
        let host = Param::decode(host).map_err(test_error)?;
        let timeout = Param::decode(timeout).map_err(test_error)?;
        assert!(!host.flags.contains(ParamFlags::HAS_DEFAULT));
        assert!(timeout.flags.contains(ParamFlags::HAS_DEFAULT));
        assert_eq!(timeout.lifetime, None);
        assert_eq!(view.param_default(RowIdx(list.start)), None);
        let index = RowIdx(list.start.checked_add(1).ok_or("parameter index")?);
        let value = view.param_default(index).ok_or("missing timeout")?;
        assert_eq!(view.text_at(value).map_err(test_error)?, "5000");
        Ok(())
    };
    check_replayed_signature(src, check)?;
    check_replayed_body(src, check)
}

#[test]
fn malformed_parameter_defaults_report_syntax_without_capturing_a_value() -> Result<(), std::string::String> {
    use body::{DiagKind, Expr, ExprId, Param, ParamFlags, RowIdx};

    let src = "fn f(x: u8 = 1 + ) {}";
    let alloc = blaze_own::testing::heap().alloc();
    let ext = Extensions::BLAZE_2027;
    let signature = body::lower_signature_with_extensions(
        src, body::Edition::E2024, ext, &mut TestCfg, alloc,
    ).map_err(test_error)?;
    let lowered = body::lower_body_with_extensions(
        src, body::Edition::E2024, ext, &mut TestCfg, &mut body::NoModule, alloc,
    ).map_err(test_error)?;
    for view in [signature.view(), lowered.view()] {
        assert!(view.diags().any(|d| matches!(d, Ok(d) if d.kind == DiagKind::Syntax)));
        let params = view.fn_param_rows().ok_or("missing parameters")?;
        let &[row] = view.rows(params).map_err(test_error)? else { return Err(src.into()) };
        let param = Param::decode(row).map_err(test_error)?;
        assert!(!param.flags.contains(ParamFlags::HAS_DEFAULT));
        assert_eq!(view.param_default(RowIdx(params.start)), None);
    }
    assert!(signature.view().exprs.is_empty());
    let view = lowered.view();
    let (root, _) = view.body().ok_or("missing body")?;
    assert_eq!(view.exprs.len(), 1);
    assert_eq!(root, ExprId(0));
    assert!(matches!(view.expr(root).map_err(test_error)?, Expr::Block { tail: None, .. }));
    Ok(())
}

#[test]
fn parameter_defaults_stay_out_of_the_executable_body() -> Result<(), std::string::String> {
    use body::{Expr, ExprId, RowIdx};

    for default in ["5000", "{ let n = 50; n * 100 }"] {
        let src = std::format!("fn f(x: u64 = {default}) {{}}");
        let check = |view: body::ZirBodyView<'_>| -> Result<(), std::string::String> {
            let params = view.fn_param_rows().ok_or("missing parameters")?;
            let range = view.param_default(RowIdx(params.start)).ok_or("missing default")?;
            assert_eq!(view.text_at(range).map_err(test_error)?, default);
            Ok(())
        };
        check_replayed_signature(&src, |view| {
            assert!(view.exprs.is_empty());
            check(view)
        })?;
        check_replayed_body(&src, |view| {
            let (root, _) = view.body().ok_or("missing body")?;
            assert_eq!(view.exprs.len(), 1);
            assert_eq!(root, ExprId(0));
            assert!(matches!(view.expr(root), Ok(Expr::Block { tail: None, .. })));
            check(view)
        })?;
    }
    Ok(())
}

#[test]
fn scoped_unsafe_preserves_hazards_on_functions_and_blocks() -> Result<(), std::string::String> {
    use body::{BlockKind, Expr, FnMode, UnsafeHazard, UnsafeHazardSet, UnsafeHazards};

    let set = UnsafeHazardSet::singleton(UnsafeHazard::Bounds).insert(UnsafeHazard::Ptr);
    for (prefix, hazards) in [
        ("unsafe", UnsafeHazards::Unscoped),
        ("unsafe(bounds | ptr)", UnsafeHazards::Scoped(set)),
        ("unsafe(ptr, bounds)", UnsafeHazards::Scoped(set)),
    ] {
        let src = std::format!("{prefix} fn f() {{ {prefix} {{ work() }} }}");
        check_replayed_signature(&src, |view| {
            assert_eq!(view.fn_hazards(), Some(hazards));
            Ok(())
        })?;
        check_replayed_body(&src, |view| {
            assert_eq!(view.fn_hazards(), Some(hazards));
            let (root, _) = view.body().ok_or("missing body")?;
            assert_eq!(view.block_hazards(root), None);
            let Expr::Block { tail: Some(tail), .. } = view.expr(root).map_err(test_error)? else {
                return Err(src.clone());
            };
            assert!(matches!(view.expr(tail), Ok(Expr::Block { kind: BlockKind::Unsafe, .. })));
            assert_eq!(view.block_hazards(tail), Some(hazards));
            Ok(())
        })?;
    }

    for (src, hazards) in [
        ("unsafe(bounds) proof fn f() {}", UnsafeHazards::Scoped(UnsafeHazardSet::singleton(UnsafeHazard::Bounds))),
        ("unsafe(bad) proof fn f() {}", UnsafeHazards::Invalid),
    ] {
        let signature = body::lower_signature_with_extensions(
            src, body::Edition::E2024, Extensions::BLAZE_2027, &mut TestCfg, blaze_own::testing::heap().alloc(),
        ).map_err(test_error)?;
        assert_eq!(signature.view().fn_hazards(), Some(hazards), "{src}");
        assert_eq!(signature.view().fn_mode(), FnMode::Proof, "{src}");
    }

    let invalid = body::lower_body_with_extensions(
        "unsafe(unknown) fn f() { unsafe(ptr | bogus) {} }",
        body::Edition::E2024, Extensions::BLAZE_2027,
        &mut TestCfg, &mut body::NoModule, blaze_own::testing::heap().alloc(),
    ).map_err(test_error)?;
    let view = invalid.view();
    assert_eq!(view.fn_hazards(), Some(UnsafeHazards::Invalid));
    let count = u32::try_from(view.exprs.len()).map_err(test_error)?;
    assert!((0..count).any(|i| view.block_hazards(body::ExprId(i)) == Some(UnsafeHazards::Invalid)));
    Ok(())
}

#[test]
fn callable_capture_is_distinct_from_a_reference_to_a_pointer() -> Result<(), std::string::String> {
    use body::{CallableCapture, Param, TypeRef, head};

    for (prefix, capture, reference) in [
        ("fn", CallableCapture::None, false),
        ("&fn", CallableCapture::None, true),
        ("&mut fn", CallableCapture::None, true),
        ("move fn", CallableCapture::Move, false),
        ("fn[move]", CallableCapture::Move, false),
        ("fn[&]", CallableCapture::Ref, false),
        ("fn[&mut]", CallableCapture::RefMut, false),
    ] {
        let src = std::format!("fn f(cb: {prefix}(A) -> B / e) {{}}");
        check_replayed_signature(&src, |view| {
            let &[param] = view.rows(view.list(head::PARAMS)).map_err(test_error)? else {
                return Err(src.clone());
            };
            let ty = Param::decode(param).map_err(test_error)?.ty.ok_or("missing type")?;
            let pointer = if reference {
                assert_eq!(view.fn_ptr_capture(ty), None);
                let TypeRef::Ref { inner, .. } = view.ty(ty).map_err(test_error)? else {
                    return Err(src.clone());
                };
                inner
            } else {
                ty
            };
            assert_eq!(view.fn_ptr_capture(pointer), Some(capture));
            let TypeRef::FnPtr { effects: Some(row), .. } = view.ty(pointer).map_err(test_error)? else {
                return Err(src.clone());
            };
            let effects = view.effect_row(row).map_err(test_error)?;
            assert!(effects.is_var && effects.is_slash);
            assert_eq!(effects.entries.len, 1);
            Ok(())
        })?;
    }

    for (callable, name) in [
        ("Fn(A) -> B / {io}", "io"),
        ("FnMut(A) -> B / e", "e"),
        ("FnOnce(A) -> B / pure", "pure"),
    ] {
        let src = std::format!("fn f(cb: {callable}) {{}}");
        check_replayed_signature(&src, |view| {
            let &[param] = view.rows(view.list(head::PARAMS)).map_err(test_error)? else {
                return Err(src.clone());
            };
            let ty = Param::decode(param).map_err(test_error)?.ty.ok_or("missing type")?;
            let TypeRef::Path(id) = view.ty(ty).map_err(test_error)? else { return Err(src.clone()) };
            let path = view.path(id).map_err(test_error)?;
            let &[segment] = view.segments(path).map_err(test_error)? else { return Err(src.clone()) };
            let effects = view.callable_path_effect_row(segment).map_err(test_error)?
                .ok_or("missing path effects")?;
            let wrong_shape = body::Node { flags: segment.flags & !(1 << 5), ..segment };
            assert!(view.callable_path_effect_row(wrong_shape).is_err());
            let dangling = body::Node { f: body::NONE - 1, ..segment };
            assert!(view.callable_path_effect_row(dangling).is_err());
            let &[entry] = view.rows(effects.entries).map_err(test_error)? else { return Err(src.clone()) };
            let effect = view.effect_entry(entry).map_err(test_error)?;
            assert_eq!(view.name_text(effect.name).map_err(test_error)?, name);
            Ok(())
        })?;
    }
    Ok(())
}
