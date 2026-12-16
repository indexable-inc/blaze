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
    w.build();
    assert_eq!(eval_int(&mut w, "ARR"), Ok(0x0403_0201), "the bytes read back as the target type");
    assert_eq!(eval_int(&mut w, "ARR_CONTROL"), Ok(0x0403_0201), "the control: `transmute` gives the same");
    assert_eq!(eval_int(&mut w, "BITS"), Ok(u128::from(1f32.to_bits())), "through a `const fn`");
}

/// The checks are `transmute`'s: different sizes, an invalid `bool`, are refused by name.
/// Prints `test tests::transmute_unchecked::transmute_unchecked_checks_as_transmute ... ok`.
#[test]
fn transmute_unchecked_checks_as_transmute() {
    let mut w = world_unchecked();
    w.konst("TS", "u16", "transmute_unchecked::<u8, u16>(1)");
    w.konst("IB", "bool", "transmute_unchecked::<u8, bool>(2)");
    w.build();
    assert_eq!(refusal(&mut w, "TS"), std::format!("{:?}", Refusal::TransmuteSize { from: 1, to: 2 }));
    assert_eq!(refusal(&mut w, "IB"), std::format!("{:?}", Refusal::InvalidBool { value: 2 }));
}

/// The invalid results are discarded so publication of the final integer cannot catch them.
#[test]
fn transmute_checks_aggregate_fields_before_returning() {
    let mut w = world_unchecked();
    w.konst("BAD_ARRAY", "u8", "{ let _a = transmute::<[u8; 1], [bool; 1]>([2]); 7 }");
    w.konst("BAD_PAIR", "u8", "{ let _p = transmute_unchecked::<(u8, u8), (bool, u8)>((2, 1)); 7 }");
    w.konst("FALSE", "[bool; 1]", "transmute::<[u8; 1], [bool; 1]>([0])");
    w.konst("TRUE", "[bool; 1]", "transmute::<[u8; 1], [bool; 1]>([1])");
    w.konst("PAIR", "(bool, u8)", "transmute_unchecked::<(u8, u8), (bool, u8)>((1, 42))");
    w.build();

    for name in ["BAD_ARRAY", "BAD_PAIR"] {
        assert_eq!(w.eval(name).expect_err(name).refusal, Refusal::InvalidBool { value: 2 });
    }
    assert_eq!(eval_int(&mut w, "FALSE"), Ok(0));
    assert_eq!(eval_int(&mut w, "TRUE"), Ok(1));
    assert_eq!(w.eval("PAIR").expect("pair").data.allocs[0].bytes.as_slice(), &[1, 42]);
}

#[test]
fn transmute_skips_padding_but_checks_struct_fields() {
    let mut w = world();
    w.strukt("Source", &[("a", "u8"), ("b", "u16")]);
    w.strukt("Target", &[("flag", "bool"), ("n", "u16")]);
    w.strukt("Letter", &[("c", "char")]);
    w.konst("PAD", "Target", "transmute::<Source, Target>(Source { a: 1, b: 42 })");
    w.konst("BAD", "Target", "transmute::<Source, Target>(Source { a: 2, b: 42 })");
    w.konst("SURROGATE", "Letter", "transmute::<u32, Letter>(0xd800)");
    w.konst("BYTES", "[u8; 4]", "transmute::<Source, [u8; 4]>(Source { a: 1, b: 42 })");
    w.build();

    assert_eq!(&w.eval("PAD").expect("shared padding").data.allocs[0].bytes[..3], &[42, 0, 1]);
    assert_eq!(w.eval("BAD").expect_err("flag").refusal, Refusal::InvalidBool { value: 2 });
    assert_eq!(w.eval("SURROGATE").expect_err("char").refusal, Refusal::InvalidChar { value: 0xd800 });
    assert_eq!(w.eval("BYTES").expect_err("padding became data").refusal, Refusal::Uninit { offset: 3 });
}

#[test]
fn transmute_checks_explicit_tags_and_only_the_active_payload() {
    let mut w = world();
    w.enum_("E", Some("u8"), &[("A", &["bool"], Some("5")), ("B", &["u8"], None)]);
    w.konst("BAD_TAG", "E", "transmute::<[u8; 2], E>([0, 1])");
    w.konst("BAD_PAYLOAD", "E", "transmute::<[u8; 2], E>([5, 2])");
    w.konst("GOOD", "E", "transmute::<[u8; 2], E>([6, 2])");
    w.build();

    assert_eq!(w.eval("BAD_TAG").expect_err("tag").refusal, Refusal::InvalidTag { bits: 0 });
    assert_eq!(w.eval("BAD_PAYLOAD").expect_err("A").refusal, Refusal::InvalidBool { value: 2 });
    let disc = w.eval("E_A_DISC").expect("explicit discriminant").key;
    let good = w.eval("GOOD").expect("B");
    assert_eq!(good.data.allocs[0].bytes.as_slice(), &[6, 2]);
    assert!(good.reads.contains(&disc.0), "B depends on the preceding explicit discriminant");
}

#[test]
fn niche_tags_select_the_payload_before_validating_it() {
    let mut w = world();
    w.enum_("MaybeFlag", None, &[("Absent", &[], None), ("Flag", &["bool"], None)]);
    w.enum_("MaybeRef", None, &[("Empty", &[], None), ("Borrowed", &["&u8"], None)]);
    w.konst("ABSENT", "MaybeFlag", "transmute::<u8, MaybeFlag>(2)");
    w.konst("BAD", "MaybeFlag", "transmute::<u8, MaybeFlag>(3)");
    w.konst("EMPTY", "MaybeRef", "transmute::<usize, MaybeRef>(0)");
    w.konst("BORROWED", "MaybeRef", "transmute::<&u8, MaybeRef>(&1u8)");
    w.build();

    assert_eq!(eval_int(&mut w, "ABSENT"), Ok(2));
    assert_eq!(w.eval("BAD").expect_err("invalid payload").refusal, Refusal::InvalidBool { value: 3 });
    assert_eq!(eval_int(&mut w, "EMPTY"), Ok(0));
    assert_eq!(w.eval("BORROWED").expect("pointer niche").data.allocs[0].relocs.len(), 1);
}

#[test]
fn transmute_checks_pointer_data_and_metadata_separately() {
    let mut w = world();
    w.konst("NULL", "&u8", "transmute::<usize, &u8>(0)");
    w.konst("NULL_FN", "fn()", "transmute::<usize, fn()>(0)");
    w.konst("NULL_WIDE", "&[u8]", "transmute::<(usize, usize), &[u8]>((0, 0))");
    w.konst("NULL_RAW", "*const [u8]", "transmute::<(usize, usize), *const [u8]>((0, 0))");
    w.konst("BAD_LEN", "&[u8]", "transmute::<(&u8, &u8), &[u8]>((&1u8, &2u8))");
    w.konst("BAD_RAW_LEN", "*const [u8]", "transmute::<(&u8, &u8), *const [u8]>((&1u8, &2u8))");
    w.konst("WIDE", "&[u8]", r#"transmute::<&str, &[u8]>("ok")"#);
    w.build();

    for name in ["NULL", "NULL_FN", "NULL_WIDE"] {
        assert!(matches!(w.eval(name).expect_err(name).refusal, Refusal::InvalidRange { value: 0, .. }), "{name}");
    }
    for name in ["BAD_LEN", "BAD_RAW_LEN"] {
        assert_eq!(w.eval(name).expect_err(name).refusal, Refusal::PointerAsInt);
    }
    assert_eq!(eval_int(&mut w, "NULL_RAW"), Ok(0));
    assert_eq!(w.eval("WIDE").expect("slice").data.allocs[1].bytes.as_slice(), b"ok");
}

#[test]
fn zero_sized_arrays_need_a_valid_element_only_when_nonempty() {
    let mut w = world();
    w.konst("EMPTY", "[!; 0]", "transmute::<(), [!; 0]>(())");
    w.konst("ONE", "[!; 1]", "transmute::<(), [!; 1]>(())");
    w.konst("MANY", "[(); 1000000]", "transmute::<(), [(); 1000000]>(())");
    w.build();

    w.eval("EMPTY").expect("no element");
    assert_eq!(w.eval("ONE").expect_err("uninhabited element").refusal, Refusal::Unreachable);
    w.eval("MANY").expect("one check for identical zero-sized elements");
}

/// Copy a whole array through a raw pointer. No transmute or scalar bool load intervenes.
#[test]
fn publishing_an_aggregate_checks_the_copied_bytes() {
    let mut w = world();
    w.konst("BAD", "[bool; 2]", "{ let a = [1u8, 2]; unsafe { *(&raw const a as *const [bool; 2]) } }");
    w.konst("GOOD", "[bool; 2]", "{ let a = [1u8, 0]; unsafe { *(&raw const a as *const [bool; 2]) } }");
    w.build();

    assert_eq!(w.eval("BAD").expect_err("invalid second element").refusal, Refusal::InvalidBool { value: 2 });
    assert_eq!(w.records(), 0, "no record published");
    assert_eq!(w.eval("GOOD").expect("valid array").data.allocs[0].bytes.as_slice(), &[1, 0]);
}

/// The text fixture declares nominal types as structs or enums. Supply the union kind and
/// scalar range at the layout seam. The bodies only name these types as transmute targets.
#[test]
fn raw_union_bytes_are_unrestricted_but_scalar_wrappers_are_checked() {
    use blaze_ids::ContentId;
    use blaze_own::Alloc;
    use blaze_typeck::{Adt, AdtKind, Fetch, ItemKey, List, PortableTys};

    use crate::layout::{LayoutFacts, Layouts, Missing, ReprAttrs, ValidRange};
    use crate::machine::{Answer, Codes, value_of};
    use crate::record::{ConstRecord, RecordKey};
    use crate::{ConstWorld, FnKind, Limits, Typed};

    struct Facts {
        world: crate::fixture::World,
        raw: ItemKey,
        nonzero: ItemKey,
        nonnull: ItemKey,
        bounded: ItemKey,
    }

    impl LayoutFacts for Facts {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
            let mut adt = self.world.adt(key)?;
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
        fn record(&self, key: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>> { self.world.record(key) }
        fn explicit_discriminant(&self, item: ItemKey, variant: u32) -> Option<ItemKey> {
            self.world.explicit_discriminant(item, variant)
        }
    }

    let mut w = world();
    let raw = w.strukt("U", &[("b", "bool"), ("n", "u8")]);
    let nonzero = w.strukt("NonZero", &[("n", "u8")]);
    let nonnull = w.strukt("NonNull", &[("p", "*const [u8]")]);
    let bounded = w.strukt("Bounded", &[("p", "*const u8")]);
    let arbitrary = w.konst("ARBITRARY", "U", "transmute::<u8, U>(2)");
    let good = w.konst("GOOD", "NonZero", "transmute::<u8, NonZero>(1)");
    let bad = w.konst("BAD", "NonZero", "transmute::<u8, NonZero>(0)");
    let null = w.konst("NULL", "NonNull", "transmute::<(usize, usize), NonNull>((0, 1))");
    let pointer = w.konst("PTR", "NonNull", r#"transmute::<&str, NonNull>("ok")"#);
    let unknown = w.konst("UNKNOWN", "Bounded", "transmute::<&u8, Bounded>(&1u8)");
    let past = w.konst("PAST", "Bounded", "transmute::<usize, Bounded>(43)");
    w.build();
    let facts = Facts { world: w, raw, nonzero, nonnull, bounded };
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layouts = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    let mut eval = |item| {
        match value_of(&facts, &mut layouts, &mut codes, item, List::EMPTY, &mut ground, Limits::DEFAULT, alloc) {
            Ok(Answer::Done(record)) => Ok(crate::fixture::int_of(&record)),
            Ok(Answer::Need(need)) => panic!("unexpected need {need:?}"),
            Err(e) => Err(e.refusal),
        }
    };
    assert_eq!(eval(arbitrary), Ok(2));
    assert_eq!(eval(good), Ok(1));
    assert!(matches!(eval(bad), Err(Refusal::InvalidRange { value: 0, .. })));
    assert!(matches!(eval(null), Err(Refusal::InvalidRange { value: 0, .. })));
    eval(pointer).expect("a relocation is non-null even when its offset is zero");
    assert_eq!(eval(unknown), Err(Refusal::PointerAsInt));
    assert_eq!(eval(past), Err(Refusal::InvalidRange { value: 43, start: 1, end: 42 }));
}
