//! Follow the descriptor boundary explicitly. User-written type functions lower
//! to ZIR, while built-in type aliases already have a resolver. Both paths feed
//! published nominal types to the same generic JIT body on native hosts.

use super::assertions::{must_ok, must_some};
use blaze_build::comptime_type::ComptimeTypes;
use blaze_ids::ContentId;
use blaze_ladder::{Covariant, front2::heads::CrateCfg};
use blaze_typeck::comptime_types::{ComptimeTypeResolver, ResolvedComptimeType, comptime_args_digest};
use blaze_typeck::typed_body::comptime_type::{
    ComptimeTypeDef, ComptimeTypeKey, SynthEnumDef, SynthField, SynthRepr, SynthStructDef, SynthVariant,
    SynthVariantFields, SynthVisibility,
};
use blaze_typeck::{AdtKind, Name, PNode, PortableTys, UintTy};
use blaze_zir::{ItemIdx, lower_file};
use bstd::reflect::meta::{FieldDesc, PrimType, StructRepr, TypeKey};
use edition::BlazeEdition;

const BLAZE: BlazeEdition = BlazeEdition::Blaze2026_11;

#[test]
fn comptime_fn_struct_from_binds_fields_to_type_arguments() {
    use blaze_consteval::{ComptimeTypeEvaluator, ComptimeTypeExpr, ComptimeTypeLimits, ConstVal};
    use blaze_zir::body::{Expr, ExprId, FieldInit, NoModule, TypeId, head, machine::sig};
    use bstd::reflect::meta::FieldVis;

    let alloc = blaze_own::testing::heap().alloc();
    let source = b"pub comptime fn Pair(T: type, U: type) -> type {
        type::struct_from(.{ first: T, second: U })
    }";
    let file = with alloc = alloc {
        Covariant::new(must_ok(lower_file(source, BLAZE.rust(), BLAZE.default_extensions()), "Pair"), alloc)
    };
    let mut cfg = CrateCfg::atoms_only(&[]);
    let signature = must_ok(file.lower_item_signature(0, &mut cfg, alloc), "Pair signature");
    let signature = signature.view();
    assert!(signature.diags.is_empty(), "{:?}", signature.diags);
    assert_ne!(must_some(signature.head_opt(head::FLAGS), "flags") & sig::COMPTIME, 0);
    let result = TypeId(must_some(signature.head_opt(head::TY), "return type"));
    let span = must_ok(signature.type_range(result), "return type span");
    assert_eq!(must_ok(signature.text_at(span), "return type spelling"), "type");

    let body = must_ok(file.lower_item_body(0, &mut cfg, &mut NoModule, alloc), "Pair body");
    let view = body.view();
    assert!(view.diags.is_empty(), "{:?}", view.diags);
    assert!(view.unhandled.is_empty());
    let (root, params) = must_some(view.body(), "function body");
    assert_eq!(params.len(), 2);
    let Expr::Block { tail: Some(tail), .. } = must_ok(view.expr(root), "root") else {
        panic!("missing function result");
    };
    let Expr::Call { callee, args } = must_ok(view.expr(tail), "tail") else {
        panic!("expected struct_from call");
    };
    let callee = must_ok(view.expr_range(callee), "callee span");
    assert_eq!(must_ok(view.text_at(callee), "callee"), "type::struct_from");
    let &[arg] = must_ok(view.ids(args), "arguments") else { panic!("expected one descriptor") };
    let Expr::Record { fields, .. } = must_ok(view.expr(ExprId(arg)), "descriptor") else {
        panic!("expected structural record");
    };
    // The evaluator takes descriptors, not ZIR. Bind each projected local by
    // its pattern ID, so a reordered or duplicated argument changes the result.
    let &[first, second] = must_ok(view.rows(fields), "fields") else { panic!("expected two fields") };
    let fields = [first, second].map(|row| {
        let field = must_ok(FieldInit::decode(row), "field");
        let name = must_ok(view.name_text(field.name), "field name");
        let Expr::Local { pat, .. } = must_ok(view.expr(field.expr), "field type") else {
            panic!("expected a type parameter");
        };
        let index = must_some(params.iter().position(|&id| id == pat.0), "parameter binding");
        (name, FieldVis::Pub, ComptimeTypeExpr::Arg(index))
    });
    with alloc = alloc {
        let mut eval = Covariant::new(ComptimeTypeEvaluator::new(), alloc);
        let byte = must_ok(eval.arena.prim(PrimType::U8), "u8");
        let word = must_ok(eval.arena.prim(PrimType::U32), "u32");
        let args = [ConstVal::Type(byte), ConstVal::Type(word)];
        let expr = ComptimeTypeExpr::BuildStruct { repr: StructRepr::Rust, fields: &fields };
        let function = TypeKey::of_named("app::Pair");
        let value = must_ok(eval.eval_type_fn(function, &args, expr, ComptimeTypeLimits::default()),
            "evaluate Pair");
        let ConstVal::Type(pair) = value else { panic!("expected a type result") };
        assert_eq!(eval.arena.field_type(pair, "first"), Ok(byte));
        assert_eq!(eval.arena.field_type(pair, "second"), Ok(word));

        let entry = must_some(eval.arena.get_synthesized_by_ty(pair), "synthesized Pair");
        // eval_type_fn specializes the descriptor's function key by the full argument list.
        let key = ComptimeTypeKey {
            def_id: ContentId(function.0),
            comptime_args_digest: entry.comptime_fn_key.0,
        };
        let [a, b] = eval.arena.synthesized_fields(entry) else { panic!("expected both fields") };
        let descriptor = [a, b].map(|field| {
            assert_eq!(field.vis, FieldVis::Pub);
            SynthField {
                name: eval.arena.str_at(field.name),
                ty: ContentId(field.ty_key.0),
                visibility: SynthVisibility::Pub,
            }
        });
        let def = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::Rust, fields: &descriptor });
        let mut portable = PortableTys::new_in(alloc);
        let byte_ty = must_ok(portable.intern(PNode::Uint(UintTy::U8)), "portable u8");
        let word_ty = must_ok(portable.intern(PNode::Uint(UintTy::U32)), "portable u32");
        let mut types = Covariant::new(ComptimeTypes::new(portable.view(), &|_| false), alloc);
        let mut resolver = Covariant::new(must_ok(ComptimeTypeResolver::with_builtins(), "resolver"), alloc);
        let registered = must_ok(types.intern_from_resolver(&mut resolver, Some(BLAZE), key, def, |id| {
            [(PrimType::U8, byte_ty), (PrimType::U32, word_ty)].into_iter()
                .find_map(|(prim, ty)| (id == ContentId(prim.type_key().0)).then_some(ty))
        }), "publish evaluated Pair");
        let adt = must_some(types.adt(registered.item), "published Pair");
        let [a, b] = adt.fields else { panic!("expected both published fields") };
        assert_eq!((a.ty, b.ty), (byte_ty, word_ty));
        #[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
        jit_layouts(&types, &[(registered.item, 8)]);
    }
}

#[test]
fn required_and_key_of_publish_nominal_struct_and_enum() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut portable = PortableTys::new_in(alloc);
    let word = must_ok(portable.intern(PNode::Uint(UintTy::U32)), "portable u32");
    let mut types = Covariant::new(ComptimeTypes::new(portable.view(), &|_| false), alloc);
    with alloc = alloc {
        let src = b"type Pair = Required<Input>; type Tag = KeyOf<Pair>;";
        let file = Covariant::new(
            must_ok(lower_file(src, BLAZE.rust(), BLAZE.default_extensions()), "type aliases"), alloc,
        );
        let mut resolver = Covariant::new(must_ok(ComptimeTypeResolver::with_builtins(), "resolver"), alloc);
        let scalar = must_ok(resolver.arena.prim(PrimType::U32), "u32");
        let optional = must_ok(resolver.arena.option_of(scalar), "Option<u32>");
        let input = must_ok(resolver.arena.register_source_struct(
            "Input", TypeKey::of_named("app::Input"), StructRepr::Rust,
            &[FieldDesc::pub_field("first", optional), FieldDesc::pub_field("second", scalar)],
        ), "reflected input");
        let pair = Covariant::new(
            must_ok(resolver.resolve_type_expr_alias(file.view(), ItemIdx(0)), "Required<Input>"), alloc,
        );
        let ResolvedComptimeType::Struct(record) = &*pair else { panic!("expected a struct") };
        assert_eq!(record.slab.file.item_name_text(0), "Pair");
        let input_args = comptime_args_digest(must_some(resolver.arena.key_of(input), "Input key"), &[]);
        let scalar_key = ContentId(must_some(resolver.arena.key_of(scalar), "u32 key").0);
        // Build checks the supplied descriptor against the evaluator's digest.
        // Required unwraps the first field and preserves the second.
        let fields = ["first", "second"].map(|name| SynthField {
            name, ty: scalar_key, visibility: SynthVisibility::Pub,
        });
        let def = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::Rust, fields: &fields });
        let built = must_ok(types.intern_resolved(
            &mut resolver, Some(BLAZE), &pair, input_args, def, |id| (id == scalar_key).then_some(word),
        ), "build Pair");
        let adt = must_some(types.adt(record.item_key), "Pair by typeck key");
        assert_eq!(adt.kind, AdtKind::Struct);
        assert_eq!(adt.fields, must_some(types.adt(built.item), "Pair by AIR key").fields);
        let [first, second] = adt.fields else { panic!("expected two fields") };
        assert_eq!((first.name, first.ty), (Name::of("first"), word));
        assert_eq!((second.name, second.ty), (Name::of("second"), word));

        let tag = Covariant::new(
            must_ok(resolver.resolve_type_expr_alias(file.view(), ItemIdx(1)), "KeyOf<Pair>"), alloc,
        );
        let ResolvedComptimeType::KeyOfEnum(keys) = &*tag else { panic!("expected an enum") };
        let pair_args = comptime_args_digest(must_some(resolver.arena.key_of(record.ty), "Pair key"), &[]);
        let variants = [("First", 0), ("Second", 1)].map(|(name, discriminant)| SynthVariant {
            name, discriminant, fields: SynthVariantFields::Unit,
        });
        let def = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::U8, variants: &variants });
        let tag_built = must_ok(types.intern_resolved(
            &mut resolver, Some(BLAZE), &tag, pair_args, def, |_| None,
        ), "build Tag");
        assert_ne!(built.item, tag_built.item);
        let tag_adt = must_some(types.adt(keys.item_key), "Tag by typeck key");
        assert_eq!(tag_adt.kind, AdtKind::Enum);
        assert_eq!(tag_adt.variants, must_some(types.adt(tag_built.item), "Tag by AIR key").variants);
        let [first, second] = tag_adt.variants else { panic!("expected two keys") };
        assert_eq!((first.name, second.name), (Name::of("First"), Name::of("Second")));

        #[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
        jit_layouts(&types, &[(record.item_key, 8), (keys.item_key, 1)]);
    }
}

/// Compile one real generic body, then specialize it with each typeck key.
/// No struct or enum is declared in the runtime source. Only the nominal
/// overlay can supply the layouts used to lower the size_of intrinsic.
#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
fn jit_layouts(types: &ComptimeTypes<'_>, cases: &[(blaze_typeck::ItemKey, u64)]) {
    use blaze_ladder::crates::{Inputs, Toolchain};
    use blaze_ladder::direct_comptime::CompiledComptime;
    use blaze_ladder::front2::program::Front2Program;
    use blaze_ladder::program_texts::ProgramTexts;
    use blaze_ladder::refusal::SourceFile;
    use blaze_ladder::run::{NewFront, OverflowChecks, Panic, build_nominal_instance};
    use blaze_ladder::seam::FrontEnd;

    let text = r#"#![feature(no_core, lang_items, intrinsics, rustc_attrs)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for usize {}
impl Copy for i32 {}
#[rustc_intrinsic]
#[rustc_nounwind]
pub const fn size_of<T>() -> usize;
fn width<T>() -> usize { size_of::<T>() }
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 { let _ = width::<u8>(); 0 }
"#;
    let alloc = blaze_own::testing::heap().alloc();
    let files = [SourceFile { path: "src/main.rs", text }];
    let front = NewFront { package: "layouts", edition: BLAZE.manifest(), shelf: None, overflow: OverflowChecks::Off };
    let tc = Toolchain::none(alloc);
    let texts = must_ok(ProgramTexts::new(&files, "src/main.rs", front, &tc, Panic::Unwind), "texts");
    let user = texts.user();
    let inputs = must_ok(Inputs::new(&user, &tc), "inputs");
    let crates = inputs.crates();
    let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
    let erased = blaze_own::Erased::new(&frame);
    let names = must_ok(inputs.resolve(&crates, erased.bump()), "scope");
    let mut program = must_ok(Front2Program::new(&names, &frame, &files, alloc), "front2");
    let row = must_some((0..program.fn_count()).find(|&i| {
        program.function(i).is_some_and(|f| f.path.rsplit("::").next() == Some("width"))
    }), "reachable width<T>");
    let clock = blaze_core::wait::Monotonic::new();
    for &(key, expected) in cases {
        let mut ground = PortableTys::new_in(alloc);
        let ty = must_ok(ground.intern(PNode::Adt(key, blaze_typeck::List::EMPTY)), "nominal type");
        let mut subst = blaze_build::Subst { args: &[ty], ground: &mut ground, scratch: alloc };
        let built = must_ok(build_nominal_instance(&mut program, row, &mut subst, types, alloc), "lower width");
        let compiled = must_ok(CompiledComptime::compile(built.func.view(), &clock, alloc), "compile width");
        assert_eq!(must_ok(compiled.call0(), "execute width"), expected);
    }
}
