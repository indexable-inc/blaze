//! `transmute_unchecked` in constants: evaluated by layout exactly as `transmute`, with the
//! same checks (the sizes agree, the bytes read back are valid for the target type).
//!
//! The pinned core, library/core/src/intrinsics/mod.rs, on `transmute_unchecked`: "Like
//! [`transmute`], but even less checked at compile-time: rather than giving an error for
//! `size_of::<Src>() != size_of::<Dst>()`, it's **Undefined Behavior** at runtime." In a
//! constant that undefined behaviour is refused (`Refusal::TransmuteSize`), never evaluated.
//! core reaches it from `NonZero::new` (library/core/src/num/nonzero.rs: `unsafe {
//! intrinsics::transmute_unchecked(n) }`), so every `NonZero::<T>::MAX`/`MIN` constant calls
//! it (tempo build census 5: 25 fns refused "transmute_unchecked is not evaluated yet").
//!
//! Control: with the `Intrinsic::TransmuteUnchecked` arm taken out of machine.rs `intrinsic`
//! (it falls to `other => unsupported(..)`), `transmute_unchecked_reads_by_layout` fails with
//! left `Err("Unsupported { what: \"transmute_unchecked\" }")`, right `Ok(..)`; the same
//! constants through `transmute` pass either way.

use super::{eval_int, refusal, world};
use crate::record::DataTarget;
use crate::{Intrinsic, Refusal};

/// The world of the suite with `transmute_unchecked<Src, Dst>(src: Src) -> Dst` declared.
fn world_unchecked() -> crate::fixture::World {
    let mut w = world();
    let (p0, p1) = (w.fx.param(0), w.fx.param(1));
    w.intrinsic("transmute_unchecked", 2, &[p0], p1, Intrinsic::TransmuteUnchecked);
    w
}

/// Plain data reinterpreted as `transmute` does it, and through a `const fn` as core's
/// `NonZero::new` calls it.
/// Prints `test tests::transmute_unchecked::transmute_unchecked_reads_by_layout ... ok`.
#[test]
fn transmute_unchecked_reads_by_layout() {
    let mut w = world_unchecked();
    w.const_fn("bits", &[("x", "f32")], "u32", "{ transmute_unchecked::<f32, u32>(x) }");
    w.konst("ARR", "u32", "transmute_unchecked::<[u8; 4], u32>([1, 2, 3, 4])");
    w.konst("ARR_CONTROL", "u32", "transmute::<[u8; 4], u32>([1, 2, 3, 4])");
    w.konst("BITS", "u32", "bits(1.0)");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "ARR"), Ok(0x0403_0201), "the bytes read back as the target type");
    assert_eq!(eval_int(&mut w, "ARR_CONTROL"), Ok(0x0403_0201), "the control: `transmute` gives the same");
    assert_eq!(eval_int(&mut w, "BITS"), Ok(u128::from(1f32.to_bits())), "through a `const fn`");
}

#[test]
fn nan_bits_are_deterministic_after_arithmetic_and_conversion() {
    let mut w = world();
    w.konst("N", "f32", "transmute::<u32, f32>(0xffc0_0123u32)");
    w.konst("SAME", "u32", "transmute::<f32, u32>(N as f32)");
    w.konst("SUM", "u32", "transmute::<f32, u32>(N + 1.0f32)");
    w.konst("WIDE", "u64", "transmute::<f64, u64>(N as f64)");
    w.konst("DIV", "u64", "transmute::<f64, u64>(0.0f64 / 0.0f64)");
    w.assert_build();
    assert_eq!(eval_int(&mut w, "SAME"), Ok(0xffc0_0123));
    assert_eq!(eval_int(&mut w, "SUM"), Ok(0x7fc0_0000));
    for name in ["WIDE", "DIV"] {
        assert_eq!(eval_int(&mut w, name), Ok(0x7ff8_0000_0000_0000));
    }
}

/// The checks are `transmute`'s: different sizes, an invalid `bool`, are refused by name.
/// Prints `test tests::transmute_unchecked::transmute_unchecked_checks_as_transmute ... ok`.
#[test]
fn transmute_unchecked_checks_as_transmute() {
    let mut w = world_unchecked();
    w.konst("TS", "u16", "transmute_unchecked::<u8, u16>(1)");
    w.konst("IB", "bool", "transmute_unchecked::<u8, bool>(2)");
    w.assert_build();
    assert_eq!(refusal(&mut w, "TS"), alloc::format!("{:?}", Refusal::TransmuteSize { from: 1, to: 2 }));
    assert_eq!(refusal(&mut w, "IB"), alloc::format!("{:?}", Refusal::InvalidBool { value: 2 }));
}

/// The invalid results are discarded so publication of the final integer cannot catch them.
#[test]
fn transmute_checks_aggregate_fields_before_returning() -> Result<(), crate::ConstError<'static>> {
    let mut w = world_unchecked();
    w.konst("BAD_ARRAY", "u8", "{ let _a = transmute::<[u8; 1], [bool; 1]>([2]); 7 }");
    w.konst("BAD_PAIR", "u8", "{ let _p = transmute_unchecked::<(u8, u8), (bool, u8)>((2, 1)); 7 }");
    w.konst("FALSE", "[bool; 1]", "transmute::<[u8; 1], [bool; 1]>([0])");
    w.konst("TRUE", "[bool; 1]", "transmute::<[u8; 1], [bool; 1]>([1])");
    w.konst("PAIR", "(bool, u8)", "transmute_unchecked::<(u8, u8), (bool, u8)>((1, 42))");
    w.assert_build();

    for name in ["BAD_ARRAY", "BAD_PAIR"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }), "{name}");
    }
    assert_eq!(eval_int(&mut w, "FALSE"), Ok(0));
    assert_eq!(eval_int(&mut w, "TRUE"), Ok(1));
    assert_eq!(w.eval("PAIR")?.data.allocs[0].bytes.as_slice(), &[1, 42]);
    Ok(())
}

#[test]
fn transmute_skips_padding_but_checks_struct_fields() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.strukt("Source", &[("a", "u8"), ("b", "u16")]);
    w.strukt("Target", &[("flag", "bool"), ("n", "u16")]);
    w.strukt("Letter", &[("c", "char")]);
    w.konst("PAD", "Target", "transmute::<Source, Target>(Source { a: 1, b: 42 })");
    w.konst("BAD", "Target", "transmute::<Source, Target>(Source { a: 2, b: 42 })");
    w.konst("SURROGATE", "Letter", "transmute::<u32, Letter>(0xd800)");
    w.konst("BYTES", "[u8; 4]", "transmute::<Source, [u8; 4]>(Source { a: 1, b: 42 })");
    w.assert_build();

    assert_eq!(&w.eval("PAD")?.data.allocs[0].bytes[..3], &[42, 0, 1]);
    assert_eq!(w.eval("BAD").err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }));
    assert_eq!(w.eval("SURROGATE").err().map(|e| e.refusal), Some(Refusal::InvalidChar { value: 0xd800 }));
    assert_eq!(w.eval("BYTES").err().map(|e| e.refusal), Some(Refusal::Uninit { offset: 3 }));
    Ok(())
}

#[test]
fn transmute_checks_explicit_tags_and_only_the_active_payload() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.enum_("E", Some("u8"), &[("A", &["bool"], Some("5")), ("B", &["u8"], None)]);
    w.konst("BAD_TAG", "E", "transmute::<[u8; 2], E>([0, 1])");
    w.konst("BAD_PAYLOAD", "E", "transmute::<[u8; 2], E>([5, 2])");
    w.konst("GOOD", "E", "transmute::<[u8; 2], E>([6, 2])");
    w.assert_build();

    assert_eq!(w.eval("BAD_TAG").err().map(|e| e.refusal), Some(Refusal::InvalidTag { bits: 0 }));
    assert_eq!(w.eval("BAD_PAYLOAD").err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }));
    let disc = w.eval("E_A_DISC")?.key;
    let good = w.eval("GOOD")?;
    assert_eq!(good.data.allocs[0].bytes.as_slice(), &[6, 2]);
    assert!(good.reads.contains(&disc.0), "B depends on the preceding explicit discriminant");
    Ok(())
}

#[test]
fn niche_tags_select_the_payload_before_validating_it() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.enum_("MaybeFlag", None, &[("Absent", &[], None), ("Flag", &["bool"], None)]);
    w.enum_("MaybeRef", None, &[("Empty", &[], None), ("Borrowed", &["&u8"], None)]);
    w.konst("ABSENT", "MaybeFlag", "transmute::<u8, MaybeFlag>(2)");
    w.konst("BAD", "MaybeFlag", "transmute::<u8, MaybeFlag>(3)");
    w.konst("EMPTY", "MaybeRef", "transmute::<usize, MaybeRef>(0)");
    w.konst("BORROWED", "MaybeRef", "transmute::<&u8, MaybeRef>(&1u8)");
    w.assert_build();

    assert_eq!(eval_int(&mut w, "ABSENT"), Ok(2));
    assert_eq!(w.eval("BAD").err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 3 }));
    assert_eq!(eval_int(&mut w, "EMPTY"), Ok(0));
    assert_eq!(w.eval("BORROWED")?.data.allocs[0].relocs.len(), 1);
    Ok(())
}

#[test]
fn transmute_checks_pointer_data_and_metadata_separately() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.konst("NULL", "&u8", "transmute::<usize, &u8>(0)");
    w.konst("NULL_FN", "fn()", "transmute::<usize, fn()>(0)");
    w.konst("NULL_WIDE", "&[u8]", "transmute::<(usize, usize), &[u8]>((0, 0))");
    w.konst("NULL_RAW", "*const [u8]", "transmute::<(usize, usize), *const [u8]>((0, 0))");
    w.konst("BAD_LEN", "&[u8]", "transmute::<(&u8, &u8), &[u8]>((&1u8, &2u8))");
    w.konst("BAD_RAW_LEN", "*const [u8]", "transmute::<(&u8, &u8), *const [u8]>((&1u8, &2u8))");
    w.konst("WIDE", "&[u8]", r#"transmute::<&str, &[u8]>("ok")"#);
    w.assert_build();

    for name in ["NULL", "NULL_FN", "NULL_WIDE"] {
        assert!(matches!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::InvalidRange { value: 0, .. })), "{name}");
    }
    for name in ["BAD_LEN", "BAD_RAW_LEN"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::PointerAsInt), "{name}");
    }
    assert_eq!(eval_int(&mut w, "NULL_RAW"), Ok(0));
    assert_eq!(w.eval("WIDE")?.data.allocs[1].bytes.as_slice(), b"ok");
    Ok(())
}

#[test]
fn function_pointers_require_function_provenance() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    let f = w.plain_fn("f", &[], "()", "{}");
    w.konst("INTEGER", "fn()", "transmute::<usize, fn()>(1)");
    w.konst("DATA", "fn()", "transmute::<&u8, fn()>(&1u8)");
    w.konst("FUNCTION", "fn()", "f");
    w.konst("LOAD_INTEGER", "u8", "{
        let bits = 1usize;
        let _f = unsafe { *(&raw const bits as *const fn()) };
        7
    }");
    w.konst("LOAD_DATA", "u8", "{
        let ptr = &1u8;
        let _f = unsafe { *(&raw const ptr as *const fn()) };
        7
    }");
    w.assert_build();

    for name in ["INTEGER", "LOAD_INTEGER"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::IntAsPointer), "{name}");
    }
    for name in ["DATA", "LOAD_DATA"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal),
            Some(Refusal::Malformed { what: "a function pointer outside a function allocation" }), "{name}");
    }
    let record = w.eval("FUNCTION")?;
    assert!(matches!(&record.fns[..], [entry] if entry.instance.item == f));
    Ok(())
}

#[test]
fn mutual_static_field_addresses_need_no_initializer_reads() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.strukt("S", &[("n", "u8"), ("p", "&u8")]);
    let a = w.stat("A", "S", "S { n: 1, p: &B.n }");
    let b = w.stat("B", "S", "S { n: 2, p: &A.n }");
    w.konst("BAD", "&bool", "transmute::<&u8, &bool>(&B.n)");
    w.assert_build();

    for (name, target) in [("A", b), ("B", a)] {
        let root = &w.eval(name)?.data.allocs[0];
        assert_eq!(root.relocs[0].target, DataTarget::Static(target));
        assert_eq!(&root.bytes[..8], &8u64.to_le_bytes());
    }
    assert_eq!(w.record_lookups.get(), 0);
    assert_eq!(w.eval("BAD").err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }));
    Ok(())
}

#[test]
fn reading_an_immutable_static_does_not_force_revalidation_on_reborrow() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    let big = w.stat("BIG", "[u8; 4096]", "[1u8; 4096]");
    w.konst("BORROW", "&[u8; 4096]", "{ let _x = BIG[0]; &BIG }");
    let cell = w.strukt("UnsafeCell", &[("value", "u8")]);
    w.unsafe_cell_is(cell);
    w.strukt("Buffer", &[("data", "[u8; 4096]"), ("cell", "UnsafeCell")]);
    w.stat("BUFFER", "Buffer", "Buffer { data: [1u8; 4096], cell: UnsafeCell { value: 0 } }");
    w.konst("RECHECK", "&Buffer", "{ let _x = BUFFER.data[0]; &BUFFER }");
    w.assert_build();
    let key = w.eval("BIG")?.key;
    assert!(w.eval("BUFFER")?.data.allocs[0].mutable);
    // Enough for the read and borrow, too little to validate every element again.
    w.limits.steps = 256;
    let record = w.eval("BORROW")?;
    assert!(record.reads.contains(&key.0));
    assert_eq!(record.data.allocs[0].relocs[0].target, DataTarget::Static(big));
    assert_eq!(w.eval("RECHECK").err().map(|e| e.refusal),
        Some(Refusal::StepLimit { limit: 256 }));
    Ok(())
}

#[test]
fn safe_references_validate_the_referent_even_when_discarded() {
    let mut w = world();
    w.strukt("Flag", &[("value", "bool")]);
    w.konst("BAD", "u8", "{ let _r = transmute::<&u8, &bool>(&2u8); 7 }");
    w.konst("FIELD", "u8", "{ let _r = transmute::<&u8, &Flag>(&2u8); 7 }");
    w.konst("CHAR", "u8", "{ let _r = transmute::<&u32, &char>(&0xd800u32); 7 }");
    w.konst("GOOD", "u8", "{ let _r = transmute::<&u8, &bool>(&1u8); 7 }");
    w.konst("RAW", "u8", "{ let _p = transmute::<&u8, *const bool>(&2u8); 7 }");
    w.assert_build();

    for name in ["BAD", "FIELD"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }), "{name}");
    }
    assert_eq!(w.eval("CHAR").err().map(|e| e.refusal), Some(Refusal::InvalidChar { value: 0xd800 }));
    assert_eq!(eval_int(&mut w, "GOOD"), Ok(7));
    assert_eq!(eval_int(&mut w, "RAW"), Ok(7));
}

#[test]
fn aliases_of_one_address_are_checked_at_each_type_and_length() {
    let mut w = world();
    w.konst("TYPES", "u8", "{
        let b = 2u8;
        let _pair = transmute::<(&u8, &u8), (&u8, &bool)>((&b, &b));
        7
    }");
    w.konst("LENGTHS", "u8", "{
        let a = [1u8, 2];
        let _pair = transmute::<((&[u8; 2], usize), (&[u8; 2], usize)), (&[bool], &[bool])>(((&a, 1), (&a, 2)));
        7
    }");
    w.assert_build();

    for name in ["TYPES", "LENGTHS"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }), "{name}");
    }
}

#[test]
fn shared_borrows_stop_at_unsafe_cell_but_mutable_borrows_and_values_do_not() {
    let mut w = world();
    let cell = w.strukt("UnsafeCell", &[("value", "bool")]);
    w.unsafe_cell_is(cell);
    w.strukt("Outer", &[("cell", "UnsafeCell"), ("flag", "bool")]);
    w.konst("SHARED", "u8", "{ let _r = transmute::<&u8, &UnsafeCell>(&2u8); 7 }");
    w.konst("SIBLING", "u8", "{ let _r = transmute::<&[u8; 2], &Outer>(&[2u8, 2]); 7 }");
    w.konst("MUT", "u8", "{ let mut b = 2u8; let _r = transmute::<&mut u8, &mut UnsafeCell>(&mut b); 7 }");
    w.konst("BOTH", "u8", "{
        let b = 2u8;
        let _pair = transmute::<(&u8, &u8), (&UnsafeCell, &mut UnsafeCell)>((&b, &b));
        7
    }");
    w.konst("DIRECT", "UnsafeCell", "transmute::<u8, UnsafeCell>(2)");
    w.assert_build();

    assert_eq!(eval_int(&mut w, "SHARED"), Ok(7));
    for name in ["SIBLING", "MUT", "BOTH", "DIRECT"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }), "{name}");
    }
}

#[test]
fn wide_references_validate_elements_and_utf8_through_dst_tails() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.strukt("Flags", &[("head", "u8"), ("tail", "[bool]")]);
    w.strukt("Text", &[("head", "u8"), ("tail", "str")]);
    w.konst("SLICE", "&[bool]", "transmute::<(&[u8; 2], usize), &[bool]>((&[1u8, 2], 2))");
    w.konst("FLAGS", "&Flags", "transmute::<(&[u8; 2], usize), &Flags>((&[1u8, 2], 1))");
    w.konst("TUPLE", "&(u8, [bool])", "transmute::<(&[u8; 2], usize), &(u8, [bool])>((&[1u8, 2], 1))");
    w.konst("TEXT", "&Text", "transmute::<(&[u8; 2], usize), &Text>((&[0u8, 255], 1))");
    w.konst("UTF8", "&str", "transmute::<(&u8, usize), &str>((&255u8, 1))");
    w.konst("PTR", "&str", "transmute::<(& &u8, usize), &str>((& &1u8, 8))");
    w.konst("UNINIT", "u8", "{ let mut b: u8; let _s = transmute::<(*mut u8, usize), &str>((&raw mut b, 1)); 7 }");
    w.konst("VALID", "&str", "transmute::<(&[u8; 2], usize), &str>((&[195u8, 169], 2))");
    w.assert_build();

    for name in ["SLICE", "FLAGS", "TUPLE"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }), "{name}");
    }
    for name in ["TEXT", "UTF8"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::Malformed { what: "invalid UTF-8 in a str" }), "{name}");
    }
    assert_eq!(w.eval("PTR").err().map(|e| e.refusal), Some(Refusal::PartialPointer { offset: 0 }));
    assert_eq!(w.eval("UNINIT").err().map(|e| e.refusal), Some(Refusal::Uninit { offset: 0 }));
    w.eval("VALID")?;
    Ok(())
}

#[test]
fn integer_addresses_do_not_make_uninhabited_zero_sized_referents_valid() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.konst("NEVER", "&!", "transmute::<usize, &!>(1)");
    w.konst("ONE", "&[!; 1]", "transmute::<usize, &[!; 1]>(1)");
    w.konst("SLICE", "&[!]", "transmute::<(usize, usize), &[!]>((1, 1))");
    w.konst("EMPTY", "&[bool]", "transmute::<(usize, usize), &[bool]>((1, 0))");
    w.konst("ARRAY", "&[bool; 0]", "transmute::<usize, &[bool; 0]>(1)");
    w.konst("UNIT", "&()", "transmute::<usize, &()>(1)");
    w.assert_build();

    for name in ["NEVER", "ONE", "SLICE"] {
        assert_eq!(w.eval(name).err().map(|e| e.refusal), Some(Refusal::Unreachable), "{name}");
    }
    for name in ["EMPTY", "ARRAY", "UNIT"] {
        w.eval(name)?;
    }
    Ok(())
}

#[test]
fn zero_sized_arrays_need_a_valid_element_only_when_nonempty() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.konst("EMPTY", "[!; 0]", "transmute::<(), [!; 0]>(())");
    w.konst("ONE", "[!; 1]", "transmute::<(), [!; 1]>(())");
    w.konst("MANY", "[(); 1000000]", "transmute::<(), [(); 1000000]>(())");
    w.assert_build();

    w.eval("EMPTY")?;
    assert_eq!(w.eval("ONE").err().map(|e| e.refusal), Some(Refusal::Unreachable));
    w.eval("MANY")?;
    Ok(())
}

/// Copy a whole array through a raw pointer. No transmute or scalar bool load intervenes.
#[test]
fn publishing_an_aggregate_checks_the_copied_bytes() -> Result<(), crate::ConstError<'static>> {
    let mut w = world();
    w.konst("BAD", "[bool; 2]", "{ let a = [1u8, 2]; unsafe { *(&raw const a as *const [bool; 2]) } }");
    w.konst("GOOD", "[bool; 2]", "{ let a = [1u8, 0]; unsafe { *(&raw const a as *const [bool; 2]) } }");
    w.assert_build();

    assert_eq!(w.eval("BAD").err().map(|e| e.refusal), Some(Refusal::InvalidBool { value: 2 }));
    assert_eq!(w.records(), 0, "no record published");
    assert_eq!(w.eval("GOOD")?.data.allocs[0].bytes.as_slice(), &[1, 0]);
    Ok(())
}

/// Supply the union kind, recursive field and scalar ranges at the layout seam.
#[test]
fn raw_union_bytes_are_unrestricted_but_scalar_wrappers_are_checked() -> Result<(), Refusal<'static>> {
    use blaze_ids::ContentId;
    use blaze_own::Alloc;
    use blaze_typeck::{Adt, AdtKind, Fetch, ItemKey, List, PortableTys};

    use crate::layout::{LayoutFacts, Layouts, Missing, ReprAttrs, ValidRange};
    use crate::machine::{Answer, Codes, value_of};
    use crate::record::{ConstRecord, RecordKey};
    use crate::{ConstWorld, FnKind, Limits, Typed};

    struct Facts {
        world: crate::fixture::World,
        shifted: ConstRecord<Alloc<'static>>,
        raw: ItemKey,
        nonzero: ItemKey,
        nonnull: ItemKey,
        bounded: ItemKey,
    }

    impl LayoutFacts for Facts {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
            let mut adt = self.world.fx.adt_of(key)?;
            if key == self.raw {
                adt.kind = AdtKind::Union;
            }
            Some(adt)
        }

        fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
            self.world.repr(key)
        }

        fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
            self.world.discriminant(key, variant)
        }

        fn discriminant_for_target(&self, key: ItemKey, variant: u32, ptr_bytes: u64) -> Result<Option<i128>, Missing> {
            self.world.discriminant_for_target(key, variant, ptr_bytes)
        }

        fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
            if key == self.nonzero || key == self.nonnull {
                return Ok(ValidRange { start: Some(1), end: None });
            }
            if key == self.bounded {
                return Ok(ValidRange { start: Some(1), end: Some(42) });
            }
            self.world.valid_range(key)
        }
    }

    impl ConstWorld for Facts {
        fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>> { self.world.body(item) }
        fn fn_kind(&self, item: ItemKey) -> FnKind { self.world.fn_kind(item) }
        fn code_id(&self, item: ItemKey) -> ContentId { self.world.code_id(item) }
        fn code_signature(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>> { self.world.code_signature(item) }
        fn is_static(&self, item: ItemKey) -> bool { self.world.is_static(item) }
        fn record(&self, key: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>> {
            if key == self.shifted.key { Ok(&self.shifted) } else { self.world.record(key) }
        }
        fn explicit_discriminant(&self, item: ItemKey, variant: u32) -> Option<ItemKey> {
            self.world.explicit_discriminant(item, variant)
        }
    }

    let mut w = world();
    w.plain_fn("f", &[], "()", "{}");
    let function = w.konst("FUNCTION", "fn()", "f");
    let load_shifted = w.konst("LOAD_SHIFTED", "u8", "{ let _f = FUNCTION; 7 }");
    let raw = w.strukt("U", &[("b", "bool"), ("n", "u8")]);
    let nonzero = w.strukt("NonZero", &[("n", "u8")]);
    let nonnull = w.strukt("NonNull", &[("p", "*const [u8]")]);
    let bounded = w.strukt("Bounded", &[("p", "*const u8")]);
    // Name the type before constructing its recursive field in the checker's table.
    let link = w.strukt("Link", &[]);
    let next = w.ty("&Link");
    w.fx.set_struct_fields(link, &[("next", next)]);
    let cycle = w.stat("CYCLE", "Link", "Link { next: &CYCLE }");
    let left = w.stat("LEFT", "Link", "Link { next: &RIGHT }");
    let right = w.stat("RIGHT", "Link", "Link { next: &LEFT }");
    // A local cycle cannot terminate at a separately validated static declaration.
    let local_cycle = w.konst("LOCAL_CYCLE", "u8", "{
        let mut p = 0usize as *const u8;
        p = &raw const p as *const u8;
        let _link = transmute::<&*const u8, &Link>(&p);
        7
    }");
    let arbitrary = w.konst("ARBITRARY", "U", "transmute::<u8, U>(2)");
    let union_ref = w.konst("UNION_REF", "u8", "{ let _r = transmute::<&u8, &U>(&2u8); 7 }");
    let zero_ref = w.konst("ZERO_REF", "u8", "{ let _r = transmute::<&u8, &NonZero>(&0u8); 7 }");
    let good = w.konst("GOOD", "NonZero", "transmute::<u8, NonZero>(1)");
    let bad = w.konst("BAD", "NonZero", "transmute::<u8, NonZero>(0)");
    let null = w.konst("NULL", "NonNull", "transmute::<(usize, usize), NonNull>((0, 1))");
    let pointer = w.konst("PTR", "NonNull", r#"transmute::<&str, NonNull>("ok")"#);
    let unknown = w.konst("UNKNOWN", "Bounded", "transmute::<&u8, Bounded>(&1u8)");
    let past = w.konst("PAST", "Bounded", "transmute::<usize, Bounded>(43)");
    w.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layouts = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    // Function allocations have size zero, so pointer arithmetic would reject the
    // offset before the load. Supply the bad relocation addend at the record seam.
    let Answer::Done(mut shifted) =
        value_of(&w, &mut layouts, &mut codes, function, List::EMPTY, &mut ground, Limits::DEFAULT, alloc)
            .map_err(|e| e.refusal)? else { panic!("unexpected dependency") };
    assert!(matches!(shifted.data.allocs[0].relocs[0].target, DataTarget::Fn(_)));
    shifted.data.allocs[0].bytes[0] = 1;
    let facts = Facts { world: w, shifted, raw, nonzero, nonnull, bounded };
    let mut record = |item| {
        match value_of(&facts, &mut layouts, &mut codes, item, List::EMPTY, &mut ground, Limits::DEFAULT, alloc) {
            Ok(Answer::Done(record)) => Ok(record),
            Ok(Answer::Need(need)) => panic!("unexpected need {need:?}"),
            Err(e) => Err(e.refusal),
        }
    };
    for (item, target) in [(cycle, cycle), (left, right), (right, left)] {
        let result = record(item)?;
        let root = &result.data.allocs[0];
        assert_eq!(root.relocs.len(), 1);
        assert_eq!(root.relocs[0].target, DataTarget::Static(target));
        assert_eq!(root.bytes.as_slice(), &0u64.to_le_bytes());
    }
    let mut eval = |item| record(item).and_then(|r| crate::fixture::int_of(&r));
    assert_eq!(eval(load_shifted), Err(Refusal::Malformed { what: "a function pointer with a nonzero offset" }));
    assert_eq!(eval(arbitrary), Ok(2));
    assert_eq!(eval(union_ref), Ok(7), "a MaybeUninit-like union need not hold a bool");
    assert!(matches!(eval(zero_ref), Err(Refusal::InvalidRange { value: 0, .. })));
    assert_eq!(eval(local_cycle), Ok(7), "a cycle through a loaded allocation terminates");
    assert_eq!(eval(good), Ok(1));
    assert!(matches!(eval(bad), Err(Refusal::InvalidRange { value: 0, .. })));
    assert!(matches!(eval(null), Err(Refusal::InvalidRange { value: 0, .. })));
    eval(pointer)?;
    assert_eq!(eval(unknown), Err(Refusal::PointerAsInt));
    assert_eq!(eval(past), Err(Refusal::InvalidRange { value: 43, start: 1, end: 42 }));
    Ok(())
}
