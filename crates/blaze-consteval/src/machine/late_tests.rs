//! A refusal met while compiling a body that names something a later step supplies is
//! PENDING (machine/late.rs): the body's code is not complete, and the next evaluation that
//! asks for it compiles that body again, with no reset from outside; every other body is
//! compiled once.
//!
//! The case: `const C: i32 = mk() + one();` where `const fn mk` builds a `P { x: 3, y: 4 }`.
//! The first evaluation runs in a world that does not hold `P`'s definition yet (as the front
//! end's store before it makes the row: blaze-ladder front2/consts.rs `adt_row`): compiling
//! `mk` meets `Refusal::Missing { what: "ADT definition", item: P }`, which is compiled in and
//! reached. The second evaluation, on the SAME `Codes`, runs in the world that holds `P`: it
//! must give 3 * 10 + 4 + 1 = 35 (the Reference, "Constant evaluation": a `const fn` call in a
//! constant is evaluated at compile time; "Struct expressions" for `P { .. }`).
//!
//! The control flips the old behaviour (`Plant::KeepPendingCode`: a pending refusal kept as if
//! final, so `mk`'s code stays "complete"); the second evaluation then raises the OLD refusal,
//! `Missing { what: "ADT definition", item: P }`, and `mk` is compiled once. To see the main
//! test fail that way, pass `Plant::KeepPendingCode` in its `retry` call.

use alloc::format;
use alloc::string::String;

use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_typeck::{Adt, Fetch, ItemKey, PortableTys};

use super::{Answer, Codes, Plant, value_of_planted};
use crate::fixture::{World, int_of};
use crate::record::{ConstRecord, RecordKey};
use crate::{ConstError, ConstWorld, FnKind, LayoutFacts, Layouts, ReprAttrs, Typed, ValidRange};

/// `World` with one ADT's definition not made yet.
struct Withheld<'w> {
    w: &'w World,
    adt: ItemKey,
}

impl LayoutFacts for Withheld<'_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        if key == self.adt { None } else { self.w.adt(key) }
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, blaze_build::layout::Missing> {
        self.w.repr(key)
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, blaze_build::layout::Missing> {
        self.w.discriminant(key, variant)
    }

    fn discriminant_for_target(&self, key: ItemKey, variant: u32, ptr_bytes: u64) -> Result<Option<i128>, blaze_build::layout::Missing> {
        self.w.discriminant_for_target(key, variant, ptr_bytes)
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, blaze_build::layout::Missing> {
        self.w.valid_range(key)
    }
}

impl ConstWorld for Withheld<'_> {
    fn code_signature(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
        self.w.code_signature(item)
    }

    fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>> {
        self.w.body(item)
    }

    fn fn_kind(&self, item: ItemKey) -> FnKind {
        self.w.fn_kind(item)
    }

    fn code_id(&self, item: ItemKey) -> ContentId {
        self.w.code_id(item)
    }

    fn is_static(&self, item: ItemKey) -> bool {
        self.w.is_static(item)
    }

    fn record(&self, key: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>> {
        self.w.record(key)
    }

    fn explicit_discriminant(&self, adt: ItemKey, variant: u32) -> Option<ItemKey> {
        self.w.explicit_discriminant(adt, variant)
    }
}

/// What the two evaluations gave, and each body's compile count after them.
struct Retried {
    first: Result<u128, String>,
    waits_after_first: usize,
    second: Result<u128, String>,
    waits_after_second: usize,
    compiles: (u32, u32, u32),
    p: ItemKey,
}

fn answer(out: Result<super::Outcome<'_>, ConstError<'_>>) -> Result<u128, String> {
    match out {
        Ok(Answer::Done(r)) => int_of(&r).map_err(|e| format!("{e:?}")),
        Ok(Answer::Need(n)) => Err(format!("need {n:?}")),
        Err(ConstError { refusal, .. }) => Err(format!("{refusal:?}")),
    }
}

/// `C` evaluated twice on one `Codes`: first without `P`'s definition, then with it.
fn retry(plant: Plant, rollover: bool) -> Retried {
    let mut w = World::new();
    w.strukt("P", &[("x", "i32"), ("y", "i32")]);
    w.const_fn("mk", &[], "i32", "{ let p = P { x: 3, y: 4 }; p.x * 10 + p.y }");
    w.const_fn("one", &[], "i32", "{ 1 }");
    let c = w.konst("C", "i32", "mk() + one()");
    w.assert_build();
    let (p, mk, one) = (w.key("P"), w.key("mk"), w.key("one"));
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layout = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    let withheld = Withheld { w: &w, adt: p };
    let first = answer(value_of_planted(&withheld, &mut layout, &mut codes, c, &mut ground, plant, alloc));
    let waits_after_first = codes.waits(mk);
    let Some((&key, &slot)) = codes.table.by.iter()
        .find(|&(_, &i)| codes.table.list[crate::host_index(i)].item == mk)
        else { panic!("mk should compile before its missing ADT is reached") };
    if rollover {
        // Age the pending slot without revisiting it. The next evaluation will
        // reuse its original generation number and must still recompile it.
        assert_eq!(codes.table.list[crate::host_index(slot)].compiled_in, 1);
        codes.table.evaluation = u64::MAX;
    }
    let second = answer(value_of_planted(&w, &mut layout, &mut codes, c, &mut ground, plant, alloc));
    assert_eq!(codes.table.evaluation, if rollover { 1 } else { 2 });
    assert_eq!(codes.table.by.get(&key), Some(&slot), "call links keep the original mono key and code slot");
    assert_eq!(codes.table.list[crate::host_index(slot)].item, mk);
    assert_eq!(codes.table.list.iter().filter(|code| code.item == mk).count(), 1);
    let waits_after_second = codes.waits(mk);
    let compiles = (codes.compiles(mk), codes.compiles(c), codes.compiles(one));
    Retried { first, waits_after_first, second, waits_after_second, compiles, p }
}

#[test]
fn repeated_evaluations_rebuild_literal_provenance_and_reads() -> Result<(), ConstError<'static>> {
    let mut world = World::new();
    let text = world.konst("TEXT", "&str", "\"abcde\"");
    let number = world.konst("N", "i32", "37");
    world.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layout = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    for item in [text, number, text, text] {
        let out = super::value_of(&world, &mut layout, &mut codes, item, super::List::EMPTY, &mut ground, super::Limits::DEFAULT, alloc);
        let Answer::Done(record) = out? else { panic!("missing fixture body") };
        let Ok(Some(body)) = world.body(item) else { panic!("missing fixture body") };
        assert_eq!(record.reads.as_slice(), &[body.hash]);
        if item == text {
            assert_eq!(record.data.allocs.len(), 2);
            assert_eq!(record.data.allocs[1].bytes.as_slice(), b"abcde");
        } else {
            assert_eq!(record.data.allocs.len(), 1);
            assert_eq!(int_of(&record), Ok(37));
        }
    }
    assert_eq!(codes.compiles(text), 1);
    Ok(())
}

#[test]
fn named_fields_share_a_value_in_declaration_order() {
    let mut world = World::new();
    world.strukt("P", &[("x", "i32"), ("y", "i32")]);
    let a = world.konst("A", "i32", "{ let p = P { x: 3, y: 4 }; p.x * 10 + p.y }");
    let b = world.konst("B", "i32", "{ let p = P { y: 4, x: 3 }; p.x * 10 + p.y }");
    world.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layout = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    for item in [a, b] {
        let out = super::value_of(&world, &mut layout, &mut codes, item, super::List::EMPTY, &mut ground, super::Limits::DEFAULT, alloc);
        assert_eq!(answer(out), Ok(34));
    }
    let Some(first) = codes.table.list[0].builds[0].value else { panic!("expected pooled P") };
    assert_eq!(codes.table.list[1].builds[0].value, Some(first));
}

#[test]
fn mixed_instances_keep_their_order_and_wide_bits_in_the_live_pool() -> Result<(), blaze_typeck::CheckError> {
    use blaze_ty::unified::{ConstValId, ConstValRef, InternPool, InternPoolView, MonoKeyId};
    use blaze_typeck::{PNode, UintTy};

    let mut world = World::new();
    // The body ignores its arguments so only instance identity can distinguish the slots.
    let item = world.konst("C", "i32", "37");
    world.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layout = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    let t = ground.intern(PNode::Bool)?;
    let ty = ground.intern(PNode::Uint(UintTy::U128))?;
    let wide = (1_u128 << 127) | 9;
    let n = ground.intern(PNode::ConstValue { ty, bits: wide })?;
    let low = ground.intern(PNode::ConstValue { ty, bits: 9 })?;
    let tn = ground.intern_list(&[t, n])?;
    let nt = ground.intern_list(&[n, t])?;
    let tl = ground.intern_list(&[t, low])?;
    for (args, expected) in [(tn, 1), (nt, 2), (tl, 3), (nt, 3), (tn, 3)] {
        let out = super::value_of(&world, &mut layout, &mut codes, item, args, &mut ground, super::Limits::DEFAULT, alloc);
        assert_eq!(answer(out), Ok(37));
        assert_eq!(codes.len(), expected);
        assert_eq!(codes.table.by.len(), expected);
    }
    assert_eq!(codes.compiles(item), 3);

    let pool = &codes.table.pool;
    let (bytes, remap) = pool.encode_snapshot_with_remap(alloc);
    let Ok(view) = InternPoolView::from_bytes(&bytes) else { panic!("invalid pool snapshot") };
    assert_eq!(view.len(), pool.len());
    for (&key, &slot) in codes.table.by.iter() {
        let mono = view.mono_key(MonoKeyId::from_raw(remap[key.index()].raw()));
        assert_eq!(mono.item, pool.mono_key(key).item);
        assert_eq!(mono.arg_order_bits.get(0), if slot == 1 { Some(1) } else { None });
        assert_eq!(view.ty_list(mono.ty_list).len(), 1);
        let args = view.const_list(mono.const_list);
        assert_eq!(args.len(), 1);
        let Some(raw) = args.get(0) else { panic!("missing pooled argument") };
        let ConstValRef::Int { bits, .. } = view.const_val(ConstValId::from_raw(raw)) else {
            panic!("expected a pooled u128 argument");
        };
        assert_eq!(bits, if slot == 2 { 9 } else { wide });
    }
    let restored = InternPool::from_snapshot(view, alloc);
    assert_eq!(restored.encode_snapshot(alloc).as_slice(), bytes.as_slice());
    Ok(())
}

fn missing_p(p: ItemKey) -> String {
    format!("{:?}", crate::Refusal::Missing { what: "ADT definition", item: p })
}

#[test]
fn pending_refusal_is_compiled_again_without_a_reset() {
    let r = retry(Plant::None, false);
    assert_eq!(r.first, Err(missing_p(r.p)), "the first evaluation reaches the refusal compiled into `mk`");
    assert!(r.waits_after_first >= 1, "`mk`'s code lists what it waited for");
    assert_eq!(r.second, Ok(35), "the second evaluation compiles `mk` again against the world that holds `P`");
    assert_eq!(r.waits_after_second, 0, "`mk`'s new code waits for nothing: it is complete");
    assert_eq!(r.compiles, (2, 1, 1), "(mk, C, one): only the body that waited is compiled twice");
}

#[test]
fn generation_rollover_retries_pending_code_in_place() {
    let r = retry(Plant::None, true);
    assert_eq!(r.first, Err(missing_p(r.p)));
    assert_eq!(r.second, Ok(35));
    assert_eq!(r.waits_after_second, 0);
    assert_eq!(r.compiles, (2, 1, 1));
}

/// The old behaviour (a pending refusal kept as final) is caught: the second evaluation
/// raises the first one's refusal from the kept code, and `mk` is compiled only once.
#[test]
fn control_pending_refusal_kept_as_final_is_caught() {
    let r = retry(Plant::KeepPendingCode, false);
    assert_eq!(r.first, Err(missing_p(r.p)));
    assert_eq!(r.second, Err(missing_p(r.p)), "the planted bug re-raises the old refusal");
    assert_eq!(r.compiles, (1, 1, 0), "(mk, C, one): the kept code is never compiled again");
}

/// Which refusals are pending is said by the type (machine/late.rs `Wait::of`): a projection
/// no impl answered and a missing definition wait; the program's own fault and an unhandled
/// form do not.
#[test]
fn pending_and_final_refusals_are_told_apart() {
    use super::late::Wait;
    use crate::Refusal;
    use blaze_typeck::Name;
    let (t, n) = (ItemKey(0x77), Name(5));
    assert!(Wait::of(&Refusal::Projection { trait_: t, name: n }).is_some());
    assert!(Wait::of(&Refusal::Missing { what: "impl for an associated item", item: t }).is_some());
    assert!(Wait::of(&Refusal::FieldGround { adt: t, field: 1, name: n, projection: Some((t, n)) }).is_some());
    assert!(Wait::of(&Refusal::FieldGround { adt: t, field: 1, name: n, projection: None }).is_none());
    assert!(Wait::of(&Refusal::Unsupported { what: "a type with no ground form (an alias, an opaque type, a closure)" }).is_none());
    assert!(Wait::of(&Refusal::DivByZero).is_none());
}
