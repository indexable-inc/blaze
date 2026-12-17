//! `type_id::<T>()` in constants: the pinned core, library/core/src/any.rs, `TypeId::of` is
//! `const { intrinsics::type_id::<T>() }`, and library/core/src/intrinsics/reflection.rs: "Gets
//! an identifier which is globally unique to the specified type. This function will return the
//! same value for a type regardless of whichever crate it is invoked in." Its value is the 128
//! bits of blaze-build `instance::type_id_hash`, the one function the builder's row calls too
//! (blaze-build intrinsics/tests.rs `type_id_is_the_one_hash_at_run_time` checks the built code
//! against it), so the constant and the run-time value are one. `TypeId` is 16 bytes here, a
//! struct of two words as core's `data: [*const (); 2]`; `transmute::<_, u128>` reads it back as
//! `TypeId::as_u128` does.
//!
//! Control: with the `Intrinsic::TypeId` arm taken out of machine.rs `intrinsic` (it falls to
//! `other => unsupported(..)`), every constant here is refused with `Unsupported { what:
//! "type_id" }`.

use blaze_own::Alloc;
use blaze_typeck::{PNode, PortableTys, UintTy};

use super::{eval_int, world};
use crate::Intrinsic;
use crate::fixture::World;

/// The hash of `u8`, `u32` and `(u8, u32)` from a table of their own: the one function's value,
/// independent of the table (and so of the world) the type is interned in.
fn expected() -> Result<[u128; 3], alloc::string::String> {
    let heap: Alloc<'static> = blaze_own::testing::heap().alloc();
    let mut t = PortableTys::new_in(heap);
    let filler = t.intern(PNode::Bool).map_err(|e| alloc::format!("{e:?}"))?;
    let u32_ = t.intern(PNode::Uint(UintTy::U32)).map_err(|e| alloc::format!("{e:?}"))?;
    let u8_ = t.intern(PNode::Uint(UintTy::U8)).map_err(|e| alloc::format!("{e:?}"))?;
    let l = t.intern_list(&[u8_, u32_]).map_err(|e| alloc::format!("{e:?}"))?;
    let pair = t.intern(PNode::Tuple(l)).map_err(|e| alloc::format!("{e:?}"))?;
    assert_ne!(filler, u8_);
    let h = |x| blaze_build::instance::type_id_hash(x, t.view(), heap).map_err(|e| alloc::format!("{e:?}"));
    Ok([h(u8_)?, h(u32_)?, h(pair)?])
}

/// Equal for one type asked twice, different for two types, and equal to the builder's value
/// (the one function, from another table). Prints
/// `test tests::type_id::type_id_is_the_one_hash_in_a_constant ... ok`.
#[test]
fn type_id_is_the_one_hash_in_a_constant() -> Result<(), alloc::string::String> {
    let mut w = world();
    w.strukt("Tid", &[("lo", "u64"), ("hi", "u64")]);
    let out = w.ty("Tid");
    w.intrinsic("type_id", 1, &[], out, Intrinsic::TypeId);
    w.konst("U8", "u128", "transmute::<Tid, u128>(type_id::<u8>())");
    w.konst("U8_AGAIN", "u128", "transmute::<Tid, u128>(type_id::<u8>())");
    w.konst("U32", "u128", "transmute::<Tid, u128>(type_id::<u32>())");
    w.konst("PAIR", "u128", "transmute::<Tid, u128>(type_id::<(u8, u32)>())");
    w.konst("SWAPPED", "u128", "transmute::<Tid, u128>(type_id::<(u32, u8)>())");
    w.assert_build();
    let [u8_, u32_, pair] = expected()?;
    assert_eq!(eval_int(&mut w, "U8"), Ok(u8_), "the one function's value");
    assert_eq!(eval_int(&mut w, "U8_AGAIN"), Ok(u8_), "one type asked twice");
    assert_eq!(eval_int(&mut w, "U32"), Ok(u32_));
    assert_eq!(eval_int(&mut w, "PAIR"), Ok(pair));
    let swapped = eval_int(&mut w, "SWAPPED")?;
    assert_ne!(swapped, pair, "`(u32, u8)` is another type than `(u8, u32)`");
    assert_ne!(u8_, u32_);
    Ok(())
}

/// The reflection family's names and shapes (library/core/src/intrinsics/reflection.rs,
/// library/core/src/reflect.rs): `field_representing_type_name` (a named field's identifier, a
/// tuple's or tuple variant's its index), `type_id_variant_name`, `blaze_type_name_of`,
/// `type_id_function_ptr` (`None` for a type that is not a fn pointer) and `offset_of`.
/// blaze-std's `own::raw::{field_name, variant_name, implements}` and blaze-text's
/// `debug.rs` (`id.variant(i).name()`, `field.name()`) reach the first three; before this
/// each was "the intrinsic `..`, which blaze's intrinsics table does not hold".
///
/// Control: the same constant `B_NAME` in a world that holds no field text
/// (`field_names_known = false`) is refused naming `Pair`, never answered empty; the tuple
/// field's name `T1_NAME`, which needs no text, still evaluates there.
#[test]
fn field_and_variant_names_come_from_the_world() {
    let build = |field_names_known: bool| {
        let mut w = world();
        w.field_names_known = field_names_known;
        w.strukt("Tid", &[("lo", "u64"), ("hi", "u64")]);
        w.strukt("Pair", &[("a", "u64"), ("b", "u32")]);
        w.enum_("Shape", None, &[("Dot", &[], None), ("Line", &["u32", "u32"], None)]);
        let tid = w.ty("Tid");
        let usize_ = w.ty("usize");
        let str_ = w.ty("&str");
        w.intrinsic("type_id", 1, &[], tid, Intrinsic::TypeId);
        w.intrinsic("type_id_field_representing_type", 0, &[tid, usize_, usize_], tid, Intrinsic::TypeIdFieldRepresentingType);
        w.intrinsic("field_representing_type_name", 0, &[tid], str_, Intrinsic::FieldRepresentingTypeName);
        w.intrinsic("type_id_variant_name", 0, &[tid, usize_], str_, Intrinsic::TypeIdVariantName);
        w.intrinsic("blaze_type_name_of", 0, &[tid], str_, Intrinsic::BlazeTypeNameOf);
        let u32_ = w.ty("u32");
        w.intrinsic("offset_of", 1, &[u32_, u32_], usize_, Intrinsic::OffsetOf);
        w.konst("B_NAME", "&str", "field_representing_type_name(type_id_field_representing_type(type_id::<Pair>(), 0, 1))");
        w.konst("T1_NAME", "&str", "field_representing_type_name(type_id_field_representing_type(type_id::<(u8, u16)>(), 0, 1))");
        w.konst("LINE_1", "&str", "field_representing_type_name(type_id_field_representing_type(type_id::<Shape>(), 1, 1))");
        w.konst("LINE", "&str", "type_id_variant_name(type_id::<Shape>(), 1)");
        w.konst("PAST", "&str", "type_id_variant_name(type_id::<Shape>(), 2)");
        w.konst("NOT_ENUM", "&str", "type_id_variant_name(type_id::<Pair>(), 0)");
        w.konst("PAIR_NAME", "&str", "blaze_type_name_of(type_id::<Pair>())");
        w.konst("B_OFF", "usize", "offset_of::<Pair>(0, 1)");
        w.assert_build();
        w
    };
    let text = |w: &mut World, name: &str| -> alloc::vec::Vec<u8> {
        let r = w.eval(name).unwrap_or_else(|e| panic!("`{name}`: {:?}", e.refusal));
        r.data.allocs[1].bytes.as_slice().to_vec()
    };

    let mut w = build(true);
    assert_eq!(text(&mut w, "B_NAME"), b"b", "a named field's identifier");
    assert_eq!(text(&mut w, "T1_NAME"), b"1", "a tuple field's name is its index");
    assert_eq!(text(&mut w, "LINE_1"), b"1", "a tuple variant's field too");
    assert_eq!(text(&mut w, "LINE"), b"Line");
    assert_eq!(text(&mut w, "PAIR_NAME"), b"Pair");
    assert_eq!(eval_int(&mut w, "B_OFF"), Ok(8));
    let past = super::refusal(&mut w, "PAST");
    assert!(past.contains("OutOfBounds"), "{past}");
    let not_enum = super::refusal(&mut w, "NOT_ENUM");
    assert!(not_enum.contains("not an enum"), "{not_enum}");

    let mut bare = build(false);
    let refused = super::refusal(&mut bare, "B_NAME");
    assert!(refused.contains("the name of a field"), "{refused}");
    assert_eq!(text(&mut bare, "T1_NAME"), b"1", "an index needs no text");
}

/// `type_id_function_ptr`: a fn pointer type's safety, ABI, inputs and output; `None` for any
/// other type. Control: `u64`'s answer is `None` (blaze-std's `raw::implements` asks it of
/// every leaf it walks).
#[test]
fn a_fn_pointer_type_is_described() {
    let mut w = world();
    w.strukt("Tid", &[("lo", "u64"), ("hi", "u64")]);
    w.enum_("Abi", None, &[("Named", &["&str"], None), ("ExternRust", &[], None), ("ExternC", &[], None)]);
    w.strukt(
        "FnPtr",
        &[
            ("is_unsafe", "bool"),
            ("abi", "Abi"),
            ("inputs", "&[Tid]"),
            ("output", "Tid"),
            ("variadic", "bool"),
            ("is_splatted", "bool"),
            ("splatted_index", "u8"),
        ],
    );
    w.enum_("OptFnPtr", None, &[("None", &[], None), ("Some", &["FnPtr"], None)]);
    let tid = w.ty("Tid");
    let opt = w.ty("OptFnPtr");
    w.intrinsic("type_id", 1, &[], tid, Intrinsic::TypeId);
    w.intrinsic("type_id_function_ptr", 0, &[tid], opt, Intrinsic::TypeIdFunctionPtr);
    w.konst("UNSAFE_C_INPUTS", "usize", "match type_id_function_ptr(type_id::<unsafe extern \"C\" fn(u8, u16) -> u32>()) { OptFnPtr::Some(f) => if f.is_unsafe { match f.abi { Abi::ExternC => match f.inputs { [_, _] => 2, _ => 400 }, Abi::Named(_) | Abi::ExternRust => 100 } } else { 200 }, OptFnPtr::None => 300 }");
    w.konst("RUST_SAFE", "usize", "match type_id_function_ptr(type_id::<fn() -> u8>()) { OptFnPtr::Some(f) => match f.abi { Abi::ExternRust => if f.is_unsafe { 1 } else { 0 }, Abi::Named(_) | Abi::ExternC => 100 }, OptFnPtr::None => 300 }");
    w.konst("LEAF", "usize", "match type_id_function_ptr(type_id::<u64>()) { OptFnPtr::Some(_) => 1, OptFnPtr::None => 0 }");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "UNSAFE_C_INPUTS"), Ok(2));
    assert_eq!(eval_int(&mut w, "RUST_SAFE"), Ok(0));
    assert_eq!(eval_int(&mut w, "LEAF"), Ok(0), "not a fn pointer: `None`");
}

/// A `TypeId` made by ONE evaluation and reflected on by ANOTHER: bstd's
/// `const { assert!(is_flat::<T>()) }` (chan.rs `bounded`) reads `Q::ASK`, an associated
/// constant whose value holds `TypeId::of::<dyn Address>()`, and asks `type_id_vtable` of it.
/// `TID_U32` and `F1` are such constants (a type's id, a field's id); `U32_SIZE` and `F1_OFF`
/// read them in evaluations of their own. The record of `TID_U32` names the id its bytes hold
/// (`ConstRecord::type_ids`); `SIGNED`, which made an id but holds none, names none.
///
/// Controls: `FORGED` asks of bits no type made (a transmuted integer) and is still refused by
/// name. With the learning loop taken out of machine.rs `decode` (or `type_ids_named`
/// answering empty), `U32_SIZE` and `F1_OFF` are refused as `FORGED` is: the refusal
/// blaze-std's `bstd::sync::chan::bounded` met (test-17 log, "a `TypeId` whose type was not
/// produced in this constant evaluation").
#[test]
fn a_type_id_made_by_one_evaluation_is_reflected_on_in_another() -> Result<(), alloc::string::String> {
    let mut w = world();
    w.strukt("Tid", &[("lo", "u64"), ("hi", "u64")]);
    w.strukt("Pair", &[("a", "u64"), ("b", "u32")]);
    w.enum_("OptUsize", None, &[("None", &[], None), ("Some", &["usize"], None)]);
    let tid = w.ty("Tid");
    let usize_ = w.ty("usize");
    let bool_ = w.ty("bool");
    let opt_usize = w.ty("OptUsize");
    w.intrinsic("type_id", 1, &[], tid, Intrinsic::TypeId);
    w.intrinsic("type_id_size_of", 0, &[tid], opt_usize, Intrinsic::TypeIdSizeOf);
    w.intrinsic("type_id_is_signed", 0, &[tid], bool_, Intrinsic::TypeIdIsSigned);
    w.intrinsic("type_id_field_representing_type", 0, &[tid, usize_, usize_], tid, Intrinsic::TypeIdFieldRepresentingType);
    w.intrinsic("field_representing_type_offset", 0, &[tid], usize_, Intrinsic::FieldRepresentingTypeOffset);
    w.konst("TID_U32", "Tid", "type_id::<u32>()");
    w.konst("F1", "Tid", "type_id_field_representing_type(type_id::<Pair>(), 0, 1)");
    w.konst("SIGNED", "bool", "type_id_is_signed(type_id::<i32>())");
    w.konst("U32_SIZE", "usize", "match type_id_size_of(TID_U32) { OptUsize::Some(n) => n, OptUsize::None => 0 }");
    w.konst("F1_OFF", "usize", "field_representing_type_offset(F1)");
    w.konst("FORGED", "usize", "match type_id_size_of(transmute::<u128, Tid>(0x1234)) { OptUsize::Some(n) => n, OptUsize::None => 0 }");
    w.assert_build();
    let [_, u32_bits, _] = expected()?;

    let held = w.eval("TID_U32").map_err(|e| alloc::format!("{e:?}"))?;
    assert_eq!(held.type_ids.len(), 1, "the one id its bytes hold");
    assert_eq!(held.type_ids[0].bits, u32_bits);
    assert!(matches!(held.type_ids[0].target, crate::TypeIdTarget::Ty(_)));
    let none = w.eval("SIGNED").map_err(|e| alloc::format!("{e:?}"))?;
    assert!(none.type_ids.is_empty(), "an id made but not held is not named");

    assert_eq!(eval_int(&mut w, "U32_SIZE"), Ok(4), "the id read from `TID_U32`'s record");
    assert_eq!(eval_int(&mut w, "F1_OFF"), Ok(8), "a field's id read from `F1`'s record");
    let forged = super::refusal(&mut w, "FORGED");
    assert!(forged.contains("neither made in this constant evaluation nor named by a record it read"), "{forged}");
    Ok(())
}

/// Compile-time reflection intrinsics (`core::mem::type_info` + `field_representing_type_*`) and
/// `write_bytes` in constants.
#[test]
fn type_id_reflection_intrinsics_and_write_bytes_evaluate() {
    let mut w = world();
    w.strukt("Tid", &[("lo", "u64"), ("hi", "u64")]);
    w.strukt("Pair", &[("a", "u64"), ("b", "u32")]);
    w.enum_("E", None, &[("A", &[], None), ("B", &["u32"], None)]);
    w.enum_("OptUsize", None, &[("None", &[], None), ("Some", &["usize"], None)]);
    w.enum_("OptTid", None, &[("None", &[], None), ("Some", &["Tid"], None)]);
    w.enum_(
        "TypeKind",
        None,
        &[
            ("Tuple", &[], None),
            ("Array", &[], None),
            ("Slice", &[], None),
            ("Struct", &[], None),
            ("Enum", &[], None),
            ("Union", &[], None),
            ("Bool", &[], None),
            ("Char", &[], None),
            ("Int", &[], None),
            ("Float", &[], None),
            ("Reference", &[], None),
            ("Pointer", &[], None),
            ("FnPtr", &[], None),
            ("Other", &[], None),
        ],
    );
    w.strukt("Type", &[("kind", "TypeKind")]);
    let tid = w.ty("Tid");
    let usize_ = w.ty("usize");
    let bool_ = w.ty("bool");
    let type_ = w.ty("Type");
    let opt_usize = w.ty("OptUsize");
    let opt_tid = w.ty("OptTid");
    w.intrinsic("type_id", 1, &[], tid, Intrinsic::TypeId);
    w.intrinsic("type_id_type_of", 0, &[tid], type_, Intrinsic::TypeIdTypeOf);
    w.intrinsic("type_id_variants", 0, &[tid], usize_, Intrinsic::TypeIdVariants);
    w.intrinsic("type_id_fields", 0, &[tid, usize_], usize_, Intrinsic::TypeIdFields);
    w.intrinsic("type_id_field_representing_type", 0, &[tid, usize_, usize_], tid, Intrinsic::TypeIdFieldRepresentingType);
    w.intrinsic("field_representing_type_actual_type_id", 0, &[tid], tid, Intrinsic::FieldRepresentingTypeActualTypeId);
    w.intrinsic("field_representing_type_offset", 0, &[tid], usize_, Intrinsic::FieldRepresentingTypeOffset);
    w.intrinsic("type_id_is_signed", 0, &[tid], bool_, Intrinsic::TypeIdIsSigned);
    w.intrinsic("type_id_array_len", 0, &[tid], usize_, Intrinsic::TypeIdArrayLen);
    w.intrinsic("type_id_size_of", 0, &[tid], opt_usize, Intrinsic::TypeIdSizeOf);
    w.intrinsic("type_id_element_ty", 0, &[tid], opt_tid, Intrinsic::TypeIdElementTy);
    w.intrinsic("type_id_points_to", 0, &[tid], opt_tid, Intrinsic::TypeIdPointsTo);
    w.intrinsic("type_id_points_mutably", 0, &[tid], bool_, Intrinsic::TypeIdPointsMutably);
    let unit = w.ty("()");
    let u8_ = w.ty("u8");
    let mut_u8 = w.ty("*mut u8");
    w.intrinsic("write_bytes", 1, &[mut_u8, u8_, usize_], unit, Intrinsic::WriteBytes);
    w.intrinsic("assert_inhabited", 1, &[], unit, Intrinsic::AssertInhabited);
    w.intrinsic("assert_zero_valid", 1, &[], unit, Intrinsic::AssertZeroValid);
    w.enum_("Empty", None, &[]);

    w.konst("PAIR_IS_STRUCT", "bool", "match type_id_type_of(type_id::<Pair>()).kind { TypeKind::Struct => true, TypeKind::Tuple | TypeKind::Array | TypeKind::Slice | TypeKind::Enum | TypeKind::Union | TypeKind::Bool | TypeKind::Char | TypeKind::Int | TypeKind::Float | TypeKind::Reference | TypeKind::Pointer | TypeKind::FnPtr | TypeKind::Other => false }");
    w.konst("E_VARIANTS", "usize", "type_id_variants(type_id::<E>())");
    w.konst("PAIR_FIELDS", "usize", "type_id_fields(type_id::<Pair>(), 0)");
    w.konst("PAIR_F1_OFF", "usize", "field_representing_type_offset(type_id_field_representing_type(type_id::<Pair>(), 0, 1))");
    w.konst(
        "PAIR_F1_IS_U32",
        "bool",
        "transmute::<Tid, u128>(field_representing_type_actual_type_id(type_id_field_representing_type(type_id::<Pair>(), 0, 1))) == transmute::<Tid, u128>(type_id::<u32>())",
    );
    w.konst("I32_SIGNED", "bool", "type_id_is_signed(type_id::<i32>())");
    w.konst("U32_SIGNED", "bool", "type_id_is_signed(type_id::<u32>())");
    w.konst("ARR_LEN", "usize", "type_id_array_len(type_id::<[u16; 7]>())");
    w.konst("PAIR_SZ", "usize", "match type_id_size_of(type_id::<Pair>()) { OptUsize::Some(n) => n, OptUsize::None => 0 }");
    w.konst("MUT_PTR", "bool", "type_id_points_mutably(type_id::<*mut u8>())");
    w.konst(
        "WB",
        "u32",
        "{ let mut buf = [0u8; 4]; write_bytes::<u8>(&raw mut buf[0], 0xAB, 4); (buf[0] as u32) | ((buf[3] as u32) << 8) }",
    );
    w.konst("INHAB_OK", "u32", "{ assert_inhabited::<Pair>(); assert_zero_valid::<u32>(); 42 }");
    w.konst("INHAB_BAD", "u32", "{ assert_inhabited::<Empty>(); 1 }");
    w.assert_build();

    assert_eq!(eval_int(&mut w, "PAIR_IS_STRUCT"), Ok(1));
    assert_eq!(eval_int(&mut w, "E_VARIANTS"), Ok(2));
    assert_eq!(eval_int(&mut w, "PAIR_FIELDS"), Ok(2));
    assert_eq!(eval_int(&mut w, "PAIR_F1_OFF"), Ok(8));
    assert_eq!(eval_int(&mut w, "PAIR_F1_IS_U32"), Ok(1));
    assert_eq!(eval_int(&mut w, "I32_SIGNED"), Ok(1));
    assert_eq!(eval_int(&mut w, "U32_SIGNED"), Ok(0));
    assert_eq!(eval_int(&mut w, "ARR_LEN"), Ok(7));
    assert_eq!(eval_int(&mut w, "PAIR_SZ"), Ok(16));
    assert_eq!(eval_int(&mut w, "MUT_PTR"), Ok(1));
    assert_eq!(eval_int(&mut w, "WB"), Ok(0xABAB));
    assert_eq!(eval_int(&mut w, "INHAB_OK"), Ok(42));
    assert!(eval_int(&mut w, "INHAB_BAD").is_err(), "uninhabited enum must fail assert_inhabited");
}
