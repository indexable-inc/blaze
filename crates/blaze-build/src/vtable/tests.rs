//! The vtable's shape, bytes and key against a hand-written fixture of the facts the checker
//! gives (codegen.md, "Trait objects: vtables and dynamic calls").

use alloc::alloc::Global;
use blaze_own::blaze_int::{Cast, idx};

use blaze_ids::{ContentId, Hasher};
use blaze_typeck::{ItemKey, List, Mutbl, PNode, PTy, PTys, PortableTys, UintTy};

use super::{HEADER_WORDS, MethodDispatch, ObjectMethod, ObjectSuper, ObjectTrait, Shape, TraitArgs, Upcast, Vtable, VtableError, VtableRef, VtableTarget, Word, vtable_key};
use crate::Instance;
use crate::test_fixtures::Fixture;

const Z: ItemKey = ItemKey(0x10);
const A: ItemKey = ItemKey(0x20);
const B: ItemKey = ItemKey(0x30);
const C: ItemKey = ItemKey(0x40);

#[test]
fn relocation_limits_count_header_bytes_before_allocation() {
    let max_size = match usize::try_from(isize::MAX) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let limit = idx(u32::MAX).min(max_size) / 8;
    for header in [HEADER_WORDS, super::WITNESS_HEADER_WORDS] {
        let body = limit - idx(header);
        assert_eq!(super::table_bytes(body, header), Ok(limit * 8));
        assert_eq!(super::table_bytes(body + 1, header), Err(VtableError::TooLarge));
        assert_eq!(super::table_bytes(usize::MAX, header), Err(VtableError::TooLarge));
    }
}

#[test]
fn repeated_supers_keep_first_visit_order_across_index_growth() {
    let alloc = blaze_own::testing::heap().alloc();
    let supers: Vec<_> = (100u128..200).chain(100..200)
        .map(|i| ObjectSuper::plain(ItemKey(i))).collect();
    let facts = |t: ItemKey| Some(ObjectTrait {
        supers: if t == C { supers.as_slice() } else { &[] },
        tys: PTys::EMPTY, methods: &[], shape: id("empty"),
    });
    let shape = match Shape::of(C, facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(&shape.prefix[..], &[ItemKey(100), C]);
    assert_eq!(shape.words.len(), 99);
    for (i, w) in shape.words.iter().enumerate() {
        assert_eq!(*w, Word::Super { trait_: ItemKey(101 + Cast::<usize, u128>::widen(i)), args: TraitArgs::At(List::EMPTY) });
    }
    let events = blaze_own::testing::every_failure(&blaze_own::testing::TestHeap, |failing| {
        let erased = blaze_own::Erased::new(failing);
        let result = Shape::of(C, facts, erased.handle()).map(drop);
        if let Err(error) = result {
            assert!(matches!(error, VtableError::Allocation(_)), "{error}");
        }
        result
    });
    assert!(matches!(events, Ok(n) if n > 0), "{events:?}");
}

fn m(item: u128, dispatch: bool) -> ObjectMethod {
    ObjectMethod { item: ItemKey(item), dispatch: if dispatch { MethodDispatch::Direct } else { MethodDispatch::None } }
}

fn id(text: &str) -> ContentId {
    Hasher::new("vtable test shape").update(text.as_bytes()).finish()
}

/// The fixture: `trait Z { fn z1(&self); }`, `trait A: Z { fn a1(&self); fn a2<U>(&self); }`,
/// `trait B: Z { fn b1(&self); fn b2(self) where Self: Sized; }`,
/// `trait C: A + B { fn c1(&self); [fn c2(&self);] }` (a diamond through `Z`).
struct TraitGraph {
    z: [ObjectMethod; 1],
    a: [ObjectMethod; 2],
    b: [ObjectMethod; 2],
    c: Vec<ObjectMethod>,
}

impl TraitGraph {
    fn new(c2: bool) -> TraitGraph {
        let mut c = vec![m(0x41, true)];
        if c2 {
            c.push(m(0x42, true));
        }
        TraitGraph { z: [m(0x11, true)], a: [m(0x21, true), m(0x22, false)], b: [m(0x31, true), m(0x32, false)], c }
    }
    fn facts(&self, t: ItemKey) -> Option<ObjectTrait<'_>> {
        const SZ: [ObjectSuper; 1] = [ObjectSuper::plain(Z)];
        const SAB: [ObjectSuper; 2] = [ObjectSuper::plain(A), ObjectSuper::plain(B)];
        Some(match t {
            Z => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &self.z, shape: id("z1") },
            A => ObjectTrait { supers: &SZ, tys: PTys::EMPTY, methods: &self.a, shape: id("a1 a2<U>; z1") },
            B => ObjectTrait { supers: &SZ, tys: PTys::EMPTY, methods: &self.b, shape: id("b1 b2:Sized; z1") },
            C => ObjectTrait { supers: &SAB, tys: PTys::EMPTY, methods: &self.c, shape: id(if self.c.len() == 2 { "c1 c2; a; b" } else { "c1; a; b" }) },
            _ => return None,
        })
    }
}

/// `words` with each word's arguments normalized to `Principal`: what two shapes of one tree
/// seen from different principals agree on (the trait and item of every word).
fn items(words: &[Word]) -> Vec<Word> {
    words
        .iter()
        .map(|w| match *w {
            Word::Method { trait_, item, by_value, .. } => Word::Method { trait_, item, args: TraitArgs::Principal, by_value },
            Word::Super { trait_, .. } => Word::Super { trait_, args: TraitArgs::Principal },
        })
        .collect()
}

/// Method words of `item` in trait `trait_`, at the principal's arguments.
fn method(trait_: ItemKey, item: u128) -> Word {
    Word::Method { trait_, item: ItemKey(item), args: TraitArgs::Principal, by_value: false }
}

fn super_word(trait_: ItemKey) -> Word {
    Word::Super { trait_, args: TraitArgs::Principal }
}

/// The order: supertraits depth first in declaration order, the principal last, a trait
/// reached twice once (`Z` through `B`), no slot for a generic method (`a2`) or one with
/// `where Self: Sized` (`b2`) (the Reference, "Traits", dyn compatibility); `C`'s first chain
/// `C, A, Z` is the prefix, and `B` (off it) gets one word after its methods.
#[test]
fn the_shape_follows_the_traits_text() {
    let alloc = blaze_own::testing::heap().alloc();
    let f = TraitGraph::new(false);
    let s = match Shape::of(C, |t| f.facts(t), alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(items(&s.words), [method(Z, 0x11), method(A, 0x21), method(B, 0x31), super_word(B), method(C, 0x41)]);
    assert_eq!(s.words[4], method(C, 0x41), "the principal's own methods are at its whole argument list");
    assert_eq!((s.slot(ItemKey(0x11)), s.slot(ItemKey(0x21)), s.slot(ItemKey(0x31)), s.slot(ItemKey(0x41))), (Some(0), Some(1), Some(2), Some(4)));
    assert_eq!((s.slot(ItemKey(0x22)), s.slot(ItemKey(0x32))), (None, None), "no slot without dispatch");
    assert_eq!((s.upcast(A), s.upcast(Z), s.upcast(C)), (Some(Upcast::Prefix), Some(Upcast::Prefix), Some(Upcast::Prefix)));
    assert_eq!(s.upcast(B), Some(Upcast::Load(3)), "B is off the first chain: one load");
    assert_eq!(s.upcast(ItemKey(0x99)), None);
    // `A`'s own table is a prefix of `C`'s: an upcast keeps the pointer.
    let sa = match Shape::of(A, |t| f.facts(t), alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(items(&s.words[..sa.words.len()]), items(&sa.words));
    assert!(Shape::of(ItemKey(0x99), |t| f.facts(t), alloc).is_err(), "a trait with no facts is refused by name");
}

/// The record of `(u32, C)`: size 4 and alignment 4 in words 1 and 2, every function and
/// supertrait word a relocation (no address in the bytes); the same pair built twice gives
/// equal bytes, relocations and key; a type that needs drop gets its glue at word 0. Appending
/// `c2` to `C` adds one word at `C`'s end and changes `C`'s key (its shape), not `B`'s table.
#[test]
fn the_record_is_bytes_and_relocations_and_its_key_covers_the_shape() {
    let alloc = blaze_own::testing::heap().alloc();
    let f = TraitGraph::new(false);
    let s = match Shape::of(C, |t| f.facts(t), alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut g = PortableTys::new_in(alloc);
    let Ok(u32_) = g.intern(PNode::Uint(UintTy::U32)) else { panic!("failed to intern u32_") };
    let Ok(alone) = g.intern_list(&[u32_]) else { panic!("failed to intern alone") };
    let build = |g: &mut PortableTys<'_>, drop: Option<Instance>| {
        match Vtable::build(&s, u32_, &[], 4, 4, drop, None, g, &Fixture::missing(()), alloc, alloc) {
            Ok(table) => table,
            Err(err) => panic!("building vtable: {err:?}"),
        }
    };
    let t1 = build(&mut g, None);
    let t2 = build(&mut g, None);
    assert_eq!(t1.bytes.len(), 8 * (idx(HEADER_WORDS) + 5));
    let mut want = vec![0u8; 64];
    want[8] = 4;
    want[16] = 4;
    assert_eq!(&t1.bytes[..], &want[..], "only the size and alignment are bytes");
    assert_eq!(&t1.bytes[..], &t2.bytes[..]);
    let relocs: Vec<(u32, VtableTarget)> = t1.relocs.iter().copied().collect();
    let at = |item: u128| VtableTarget::Fn(Instance { item: ItemKey(item), args: alone });
    let sup_b = VtableTarget::Super(VtableRef { concrete: u32_, principal: B, args: List::EMPTY, slot_mask: None });
    assert_eq!(relocs, [(24, at(0x11)), (32, at(0x21)), (40, at(0x31)), (48, sup_b), (56, at(0x41))]);
    assert_eq!(&t1.relocs[..], &t2.relocs[..]);
    let glue = Instance { item: ItemKey(0x5), args: alone };
    let t3 = build(&mut g, Some(glue));
    assert_eq!(t3.relocs[0], (0, VtableTarget::Fn(glue)), "drop glue at word 0");
    assert_eq!(&t3.bytes[..], &t1.bytes[..], "the glue is a relocation, not bytes");

    let key = |g: &mut PortableTys<'_>, f: &TraitGraph, t| {
        let Some(facts) = f.facts(t) else { panic!("missing trait facts for {t:?}") };
        match vtable_key(u32_, t, &[], facts.shape, g, alloc) {
            Ok(key) => key,
            Err(err) => panic!("computing vtable key: {err:?}"),
        }
    };
    let (kc, kb) = (key(&mut g, &f, C), key(&mut g, &f, B));
    assert_eq!(kc, key(&mut g, &f, C), "one pair, one key");
    assert_ne!(kc, kb);
    let f2 = TraitGraph::new(true);
    let s2 = match Shape::of(C, |t| f2.facts(t), alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(&s2.words[..5], &s.words[..], "an appended method only adds a word at the end");
    assert_eq!(s2.words.len(), 6);
    assert_ne!(key(&mut g, &f2, C), kc, "C's tables change key");
    assert_eq!(key(&mut g, &f2, B), kb, "B's tables do not");
    let sb = match Shape::of(B, |t| f.facts(t), alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let sb2 = match Shape::of(B, |t| f2.facts(t), alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(&sb.words[..], &sb2.words[..]);
}

const ONCE: ItemKey = ItemKey(0x50);
const MUT: ItemKey = ItemKey(0x60);
const FN: ItemKey = ItemKey(0x70);
const PLAIN: ItemKey = ItemKey(0x80);
const TWICE: ItemKey = ItemKey(0x90);
const OFF: ItemKey = ItemKey(0xa0);
const PAST: ItemKey = ItemKey(0xb0);

/// core's Fn traits, which `Box<dyn FnMut()>`'s drop reaches (`Layout::for_value_raw::<dyn
/// FnMut<()>>` asks the shape): `trait Once<Args> { fn once(self, a: Args); }` (no slot: `self`
/// by value), `trait Mut<Args>: Once<Args> { fn call_mut(&mut self, a: Args); }`,
/// `trait Fn_<Args>: Mut<Args> { fn call(&self, a: Args); }`; plus `Off<P>: Plain + Mut<P>`
/// (generic supertrait off the first chain), `Twice<P, Q>: Mut<P> + Mut<Q>` (refused), and
/// `Past`, whose facts name a supertrait argument list past its table.
fn fn_facts(t: ItemKey) -> Option<ObjectTrait<'static>> {
    const ONCE_M: [ObjectMethod; 1] = [ObjectMethod { item: ItemKey(0x51), dispatch: MethodDispatch::None }];
    const MUT_M: [ObjectMethod; 1] = [ObjectMethod { item: ItemKey(0x61), dispatch: MethodDispatch::Direct }];
    const FN_M: [ObjectMethod; 1] = [ObjectMethod { item: ItemKey(0x71), dispatch: MethodDispatch::Direct }];
    const PLAIN_M: [ObjectMethod; 1] = [ObjectMethod { item: ItemKey(0x81), dispatch: MethodDispatch::Direct }];
    const NODES: [PNode; 2] = [PNode::Param(1), PNode::Param(2)];
    const LISTS: [PTy; 2] = [PTy(0), PTy(1)];
    const TYS: PTys<'static> = PTys::flat(&NODES, &LISTS);
    const ARG1: List = List { start: 0, len: 1 };
    const ARG2: List = List { start: 1, len: 1 };
    const S_ONCE: [ObjectSuper; 1] = [ObjectSuper { trait_: ONCE, args: ARG1 }];
    const S_MUT: [ObjectSuper; 1] = [ObjectSuper { trait_: MUT, args: ARG1 }];
    const S_TWICE: [ObjectSuper; 2] = [ObjectSuper { trait_: MUT, args: ARG1 }, ObjectSuper { trait_: MUT, args: ARG2 }];
    const S_OFF: [ObjectSuper; 2] = [ObjectSuper::plain(PLAIN), ObjectSuper { trait_: MUT, args: ARG1 }];
    const S_PAST: [ObjectSuper; 1] = [ObjectSuper { trait_: MUT, args: List { start: 5, len: 1 } }];
    Some(match t {
        ONCE => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &ONCE_M, shape: id("once") },
        MUT => ObjectTrait { supers: &S_ONCE, tys: TYS, methods: &MUT_M, shape: id("mut; once") },
        FN => ObjectTrait { supers: &S_MUT, tys: TYS, methods: &FN_M, shape: id("fn; mut; once") },
        PLAIN => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &PLAIN_M, shape: id("plain") },
        TWICE => ObjectTrait { supers: &S_TWICE, tys: TYS, methods: &[], shape: id("twice") },
        OFF => ObjectTrait { supers: &S_OFF, tys: TYS, methods: &[], shape: id("off") },
        PAST => ObjectTrait { supers: &S_PAST, tys: TYS, methods: &[], shape: id("past") },
        _ => return None,
    })
}

/// A supertrait with generic arguments (`Fn_<Args>: Mut<Args>: Once<Args>`) has a table: the
/// first chain `Fn_, Mut, Once` is the prefix, `once` has no slot, and `call_mut`'s word is the
/// instance at `[concrete, Args]` (the Reference, "Trait objects": the table holds T's
/// implementation of each supertrait method, here `<T as Mut<Args>>::call_mut`), the same list
/// as the principal's `call`; never at `[concrete]` alone, which names no impl of a generic
/// trait. A generic supertrait off the first chain (`Off<P>: Plain + Mut<P>`) carries its
/// composed arguments on `Word::Super` and grounds them into `VtableTarget::Super`.
/// Prints `fn traits: words [Method(0x61 at [u32, u64]), Method(0x71 at [u32, u64])]`.
#[test]
fn a_generic_supertrait_is_laid_out_at_the_principals_arguments() {
    let alloc = blaze_own::testing::heap().alloc();
    let s = match Shape::of(FN, fn_facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Fn_'s shape: {err:?}"),
    };
    assert_eq!(items(&s.words), [method(MUT, 0x61), method(FN, 0x71)]);
    assert_eq!(&s.prefix[..], &[ONCE, MUT, FN], "the whole tree is the first chain");
    assert_eq!((s.upcast(MUT), s.upcast(ONCE)), (Some(Upcast::Prefix), Some(Upcast::Prefix)));
    let mut g = PortableTys::new_in(alloc);
    let Ok(u32_) = g.intern(PNode::Uint(UintTy::U32)) else { panic!("failed to intern u32_") };
    let Ok(u64_) = g.intern(PNode::Uint(UintTy::U64)) else { panic!("failed to intern u64_") };
    let Ok(at_args) = g.intern_list(&[u32_, u64_]) else { panic!("failed to intern at_args") };
    let table = match Vtable::build(&s, u32_, &[u64_], 4, 4, None, None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Fn_'s table at (u32, u64): {err:?}"),
    };
    let relocs: Vec<(u32, VtableTarget)> = table.relocs.iter().copied().collect();
    let shown: Vec<String> = relocs
        .iter()
        .map(|(_, to)| match *to {
            VtableTarget::Fn(i) if i.args == at_args => format!("Method({:#x} at [u32, u64])", i.item.0),
            other => format!("{other:?}"),
        })
        .collect();
    let line = format!("fn traits: words [{}]", shown.join(", "));
    println!("{line}");
    assert_eq!(line, "fn traits: words [Method(0x61 at [u32, u64]), Method(0x71 at [u32, u64])]");

    assert_eq!(Shape::of(TWICE, fn_facts, alloc).err(), Some(VtableError::TwiceAtOtherArgs(MUT)));
    // `Off<P>: Plain + Mut<P>`: `Once<P>` and `Mut<P>` are off the first chain, each carrying `[P]`.
    let off = match Shape::of(OFF, fn_facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Off's shape: {err:?}"),
    };
    assert_eq!(off.upcast(PLAIN), Some(Upcast::Prefix));
    assert_eq!(off.upcast(ONCE), Some(Upcast::Load(1)));
    assert_eq!(off.upcast(MUT), Some(Upcast::Load(3)));
    let off_table = match Vtable::build(&off, u32_, &[u64_], 4, 4, None, None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Off's table: {err:?}"),
    };
    let Ok(just_u64) = g.intern_list(&[u64_]) else { panic!("failed to intern just_u64") };
    let Ok(just_u32) = g.intern_list(&[u32_]) else { panic!("failed to intern just_u32") };
    assert_eq!(
        &off_table.relocs[..],
        &[
            (24, VtableTarget::Fn(Instance { item: ItemKey(0x81), args: just_u32 })),
            (32, VtableTarget::Super(VtableRef { concrete: u32_, principal: ONCE, args: just_u64, slot_mask: None })),
            (40, VtableTarget::Fn(Instance { item: ItemKey(0x61), args: at_args })),
            (48, VtableTarget::Super(VtableRef { concrete: u32_, principal: MUT, args: just_u64, slot_mask: None })),
        ]
    );
    assert!(matches!(
        Shape::of(PAST, fn_facts, alloc),
        Err(VtableError::SuperType { trait_: PAST, super_: MUT, cause: blaze_typeck::CheckError::Malformed(_) })
    ));
}

/// Concrete and compound supertrait arguments:
/// - `Buffer: AsRef<[u8]> + AsMut<[u8]>` (concrete `[u8]` on first chain and off-chain)
/// - `Sub<T>: Super<Option<T>>` (parameterized compound arg, instantiated at `u32` and `u64`)
/// - Transitive compound args: `Top: Mid<[u8]>` with `Mid<X>: Leaf<&X>` and `Leaf2<Option<X>>`
/// - Diamond at equal compound args succeeds; diamond at distinct compound args returns `TwiceAtOtherArgs`.
#[test]
fn concrete_compound_and_transitive_supertrait_args() {
    let alloc = blaze_own::testing::heap().alloc();
    const AS_REF: ItemKey = ItemKey(0x100);
    const AS_MUT: ItemKey = ItemKey(0x101);
    const BUFFER: ItemKey = ItemKey(0x102);
    const SUPER_OPT: ItemKey = ItemKey(0x110);
    const SUB_OPT: ItemKey = ItemKey(0x111);
    const LEAF_REF: ItemKey = ItemKey(0x120);
    const LEAF_OPT: ItemKey = ItemKey(0x121);
    const MID: ItemKey = ItemKey(0x122);
    const TOP: ItemKey = ItemKey(0x123);
    const LEFT: ItemKey = ItemKey(0x130);
    const RIGHT: ItemKey = ItemKey(0x131);
    const DIAMOND_OK: ItemKey = ItemKey(0x132);
    const DIAMOND_BAD: ItemKey = ItemKey(0x133);
    const OPT_ADT: ItemKey = ItemKey(0x900);

    let mut tys_buf = PortableTys::new_in(alloc);
    let Ok(u8_) = tys_buf.intern(PNode::Uint(UintTy::U8)) else { panic!("failed to intern u8_") };
    let Ok(slice_u8) = tys_buf.intern(PNode::Slice(u8_)) else { panic!("failed to intern slice_u8") };
    let Ok(list_slice_u8) = tys_buf.intern_list(&[slice_u8]) else { panic!("failed to intern list_slice_u8") };

    let mut tys_sub = PortableTys::new_in(alloc);
    let Ok(p1_sub) = tys_sub.intern(PNode::Param(1)) else { panic!("failed to intern p1_sub") };
    let Ok(p1_list) = tys_sub.intern_list(&[p1_sub]) else { panic!("failed to intern p1_list") };
    let Ok(opt_p1) = tys_sub.intern(PNode::Adt(OPT_ADT, p1_list)) else { panic!("failed to intern opt_p1") };
    let Ok(list_opt_p1) = tys_sub.intern_list(&[opt_p1]) else { panic!("failed to intern list_opt_p1") };

    let mut tys_mid = PortableTys::new_in(alloc);
    let Ok(p1_mid) = tys_mid.intern(PNode::Param(1)) else { panic!("failed to intern p1_mid") };
    let Ok(ref_p1) = tys_mid.intern(PNode::Ref(Mutbl::Not, p1_mid)) else { panic!("failed to intern ref_p1") };
    let Ok(list_ref_p1) = tys_mid.intern_list(&[ref_p1]) else { panic!("failed to intern list_ref_p1") };
    let Ok(p1_mid_list) = tys_mid.intern_list(&[p1_mid]) else { panic!("failed to intern p1_mid_list") };
    let Ok(opt_p1_mid) = tys_mid.intern(PNode::Adt(OPT_ADT, p1_mid_list)) else { panic!("failed to intern opt_p1_mid") };
    let Ok(list_opt_p1_mid) = tys_mid.intern_list(&[opt_p1_mid]) else { panic!("failed to intern list_opt_p1_mid") };

    let mut tys_diamond = PortableTys::new_in(alloc);
    let Ok(du8) = tys_diamond.intern(PNode::Uint(UintTy::U8)) else { panic!("failed to intern du8") };
    let Ok(du16) = tys_diamond.intern(PNode::Uint(UintTy::U16)) else { panic!("failed to intern du16") };
    let Ok(du8_l) = tys_diamond.intern_list(&[du8]) else { panic!("failed to intern du8_l") };
    let Ok(opt_u8) = tys_diamond.intern(PNode::Adt(OPT_ADT, du8_l)) else { panic!("failed to intern opt_u8") };
    let Ok(list_opt_u8) = tys_diamond.intern_list(&[opt_u8]) else { panic!("failed to intern list_opt_u8") };
    let Ok(list_u8) = tys_diamond.intern_list(&[du8]) else { panic!("failed to intern list_u8") };
    let Ok(list_u16) = tys_diamond.intern_list(&[du16]) else { panic!("failed to intern list_u16") };

    let m_as_ref = [m(0x1001, true)];
    let m_as_mut = [m(0x1002, true)];
    let m_buf = [m(0x1003, true)];
    let m_super = [m(0x1101, true)];
    let m_sub = [m(0x1102, true)];
    let m_leaf_ref = [m(0x1201, true)];
    let m_leaf_opt = [m(0x1202, true)];
    let m_mid = [m(0x1203, true)];
    let m_top = [m(0x1204, true)];

    let s_buf = [ObjectSuper { trait_: AS_REF, args: list_slice_u8 }, ObjectSuper { trait_: AS_MUT, args: list_slice_u8 }];
    let s_sub = [ObjectSuper { trait_: SUPER_OPT, args: list_opt_p1 }];
    let s_mid = [ObjectSuper { trait_: LEAF_REF, args: list_ref_p1 }, ObjectSuper { trait_: LEAF_OPT, args: list_opt_p1_mid }];
    let s_top = [ObjectSuper { trait_: MID, args: list_slice_u8 }];
    let s_left = [ObjectSuper { trait_: SUPER_OPT, args: list_opt_u8 }];
    let s_right = [ObjectSuper { trait_: SUPER_OPT, args: list_opt_p1 }];
    let s_dia_ok = [ObjectSuper::plain(LEFT), ObjectSuper { trait_: RIGHT, args: list_u8 }];
    let s_dia_bad = [ObjectSuper::plain(LEFT), ObjectSuper { trait_: RIGHT, args: list_u16 }];

    let facts = |t: ItemKey| -> Option<ObjectTrait<'_>> {
        Some(match t {
            AS_REF => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &m_as_ref, shape: id("as_ref") },
            AS_MUT => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &m_as_mut, shape: id("as_mut") },
            BUFFER => ObjectTrait { supers: &s_buf, tys: tys_buf.view(), methods: &m_buf, shape: id("buffer") },
            SUPER_OPT => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &m_super, shape: id("super_opt") },
            SUB_OPT => ObjectTrait { supers: &s_sub, tys: tys_sub.view(), methods: &m_sub, shape: id("sub_opt") },
            LEAF_REF => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &m_leaf_ref, shape: id("leaf_ref") },
            LEAF_OPT => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &m_leaf_opt, shape: id("leaf_opt") },
            MID => ObjectTrait { supers: &s_mid, tys: tys_mid.view(), methods: &m_mid, shape: id("mid") },
            TOP => ObjectTrait { supers: &s_top, tys: tys_buf.view(), methods: &m_top, shape: id("top") },
            LEFT => ObjectTrait { supers: &s_left, tys: tys_diamond.view(), methods: &[], shape: id("left") },
            RIGHT => ObjectTrait { supers: &s_right, tys: tys_sub.view(), methods: &[], shape: id("right") },
            DIAMOND_OK => ObjectTrait { supers: &s_dia_ok, tys: tys_diamond.view(), methods: &[], shape: id("dia_ok") },
            DIAMOND_BAD => ObjectTrait { supers: &s_dia_bad, tys: tys_diamond.view(), methods: &[], shape: id("dia_bad") },
            _ => return None,
        })
    };

    let mut g = PortableTys::new_in(alloc);
    let Ok(conc) = g.intern(PNode::Uint(UintTy::U32)) else { panic!("failed to intern conc") };
    let Ok(gu8) = g.intern(PNode::Uint(UintTy::U8)) else { panic!("failed to intern gu8") };
    let Ok(g_slice_u8) = g.intern(PNode::Slice(gu8)) else { panic!("failed to intern g_slice_u8") };
    let Ok(g_conc_only) = g.intern_list(&[conc]) else { panic!("failed to intern g_conc_only") };
    let Ok(g_conc_slice) = g.intern_list(&[conc, g_slice_u8]) else { panic!("failed to intern g_conc_slice") };
    let Ok(g_just_slice) = g.intern_list(&[g_slice_u8]) else { panic!("failed to intern g_just_slice") };

    // 1. Buffer: AsRef<[u8]> + AsMut<[u8]>
    let buf_shape = match Shape::of(BUFFER, facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Buffer shape: {err:?}"),
    };
    assert_eq!(buf_shape.upcast(AS_REF), Some(Upcast::Prefix));
    assert_eq!(buf_shape.upcast(AS_MUT), Some(Upcast::Load(2)));
    let buf_vt = match Vtable::build(&buf_shape, conc, &[], 4, 4, None, None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Buffer vtable: {err:?}"),
    };
    assert_eq!(
        &buf_vt.relocs[..],
        &[
            (24, VtableTarget::Fn(Instance { item: ItemKey(0x1001), args: g_conc_slice })),
            (32, VtableTarget::Fn(Instance { item: ItemKey(0x1002), args: g_conc_slice })),
            (40, VtableTarget::Super(VtableRef { concrete: conc, principal: AS_MUT, args: g_just_slice, slot_mask: None })),
            (48, VtableTarget::Fn(Instance { item: ItemKey(0x1003), args: g_conc_only })),
        ]
    );

    // 2. Sub<T>: Super<Option<T>>, instantiated at u32 and u64
    let sub_shape = match Shape::of(SUB_OPT, facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Sub shape: {err:?}"),
    };
    let Ok(gu64) = g.intern(PNode::Uint(UintTy::U64)) else { panic!("failed to intern gu64") };
    let Ok(g_u32_l) = g.intern_list(&[conc]) else { panic!("failed to intern g_u32_l") };
    let Ok(g_opt_u32) = g.intern(PNode::Adt(OPT_ADT, g_u32_l)) else { panic!("failed to intern g_opt_u32") };
    let Ok(g_u64_l) = g.intern_list(&[gu64]) else { panic!("failed to intern g_u64_l") };
    let Ok(g_opt_u64) = g.intern(PNode::Adt(OPT_ADT, g_u64_l)) else { panic!("failed to intern g_opt_u64") };
    let sub_vt_32 = match Vtable::build(&sub_shape, conc, &[conc], 4, 4, None, None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Sub<u32>: {err:?}"),
    };
    let sub_vt_64 = match Vtable::build(&sub_shape, conc, &[gu64], 4, 4, None, None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Sub<u64>: {err:?}"),
    };
    let Ok(g_opt_u32_args) = g.intern_list(&[conc, g_opt_u32]) else { panic!("failed to intern g_opt_u32 arguments") };
    let Ok(g_opt_u64_args) = g.intern_list(&[conc, g_opt_u64]) else { panic!("failed to intern g_opt_u64 arguments") };
    assert_eq!(sub_vt_32.relocs[0].1, VtableTarget::Fn(Instance { item: ItemKey(0x1101), args: g_opt_u32_args }));
    assert_eq!(sub_vt_64.relocs[0].1, VtableTarget::Fn(Instance { item: ItemKey(0x1101), args: g_opt_u64_args }));

    // 3. Transitive: Top: Mid<[u8]>, Mid<X>: LeafRef<&X> + LeafOpt<Option<X>>
    let top_shape = match Shape::of(TOP, facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Top shape: {err:?}"),
    };
    assert_eq!(top_shape.upcast(LEAF_REF), Some(Upcast::Prefix));
    assert_eq!(top_shape.upcast(MID), Some(Upcast::Prefix));
    assert_eq!(top_shape.upcast(LEAF_OPT), Some(Upcast::Load(2)));
    let top_vt = match Vtable::build(&top_shape, conc, &[], 4, 4, None, None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Top vtable: {err:?}"),
    };
    let Ok(g_ref_slice) = g.intern(PNode::Ref(Mutbl::Not, g_slice_u8)) else { panic!("failed to intern g_ref_slice") };
    let Ok(g_opt_slice) = g.intern(PNode::Adt(OPT_ADT, g_just_slice)) else { panic!("failed to intern g_opt_slice") };
    let Ok(g_just_opt_slice) = g.intern_list(&[g_opt_slice]) else { panic!("failed to intern g_just_opt_slice") };
    let Ok(g_ref_slice_args) = g.intern_list(&[conc, g_ref_slice]) else { panic!("failed to intern g_ref_slice arguments") };
    let Ok(g_opt_slice_args) = g.intern_list(&[conc, g_opt_slice]) else { panic!("failed to intern g_opt_slice arguments") };
    assert_eq!(
        &top_vt.relocs[..],
        &[
            (24, VtableTarget::Fn(Instance { item: ItemKey(0x1201), args: g_ref_slice_args })),
            (32, VtableTarget::Fn(Instance { item: ItemKey(0x1202), args: g_opt_slice_args })),
            (40, VtableTarget::Super(VtableRef { concrete: conc, principal: LEAF_OPT, args: g_just_opt_slice, slot_mask: None })),
            (48, VtableTarget::Fn(Instance { item: ItemKey(0x1203), args: g_conc_slice })),
            (56, VtableTarget::Fn(Instance { item: ItemKey(0x1204), args: g_conc_only })),
        ]
    );

    // 4. Diamond: equal compound args deduplicate; distinct compound args return TwiceAtOtherArgs.
    let dia_ok = match Shape::of(DIAMOND_OK, facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Diamond at equal Option<u8>: {err:?}"),
    };
    assert_eq!(dia_ok.words.iter().filter(|w| matches!(w, Word::Method { item, .. } if *item == ItemKey(0x1101))).count(), 1);
    assert_eq!(Shape::of(DIAMOND_BAD, facts, alloc).err(), Some(VtableError::TwiceAtOtherArgs(SUPER_OPT)));
}

/// Places `(concrete, t)`'s table for the native run: the bytes as words, each method word a
/// stand-in address (`0x1000 + item`: nothing is called), each supertrait word the address of
/// that supertrait's own placed table. The tables live for the test (leaked).
#[cfg(target_arch = "aarch64")]
fn place_table(f: &TraitGraph, t: ItemKey, concrete: blaze_typeck::PTy, size: u64, align: u64, g: &mut PortableTys<'_>) -> u64 {
    let alloc = blaze_own::testing::heap().alloc();
    let shape = match Shape::of(t, |x| f.facts(x), alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let table = match Vtable::build(&shape, concrete, &[], size, align, None, None, g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let words: Vec<u64> = table.bytes.chunks(8).map(|c| {
        let Ok(bytes) = <[u8; 8]>::try_from(c) else { panic!("incomplete vtable word") };
        u64::from_le_bytes(bytes)
    }).collect();
    let words: &'static mut [u64] = Vec::leak(words);
    for &(offset, to) in table.relocs.iter() {
        words[idx(offset) / 8] = match to {
            VtableTarget::Fn(i) | VtableTarget::ByValueShim(i) => {
                let Ok(item) = u64::try_from(i.item.0) else { panic!("item does not fit in a vtable word") };
                0x1000 + item
            }
            VtableTarget::Super(sup) => place_table(f, sup.principal, concrete, size, align, g),
        };
    }
    Cast::<usize, u64>::widen(words.as_ptr().expose_provenance())
}

/// The address of a vtable in generated code (codegen.md, "Trait objects": "A wide pointer ...
/// the vtable address at 8"; the Reference, "Trait objects": a pointer to a trait object
/// carries the vtable): `f() = data_addr(vtable place 0)`, emitted, its `RelocTo::Vtable(0)`
/// word filled with the placed table of `(24-byte T, C)`, run natively: the returned address
/// is the table's, and words 1 and 2 there are T's size and alignment; word 6 (`B`'s, off the
/// first chain) is the address of `(T, B)`'s table, whose words 1 and 2 agree.
#[test]
#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "invoke the mapped function and inspect its placed vtable words")]
fn a_vtable_address_in_code_is_a_relocation_to_the_placed_table() {
    use blaze_emit::{Code, Isa, Os, RelocTo, emit};
    use blaze_launch_rt::exec::Executable;
    use blaze_lir::builder::{Param, Variadic};
    use blaze_lir::func::{BlockKind, Conv, RefKind};
    use blaze_lir::{Builder, Full, Ty};

    let alloc = blaze_own::testing::heap().alloc();
    let f = TraitGraph::new(false);
    let mut g = PortableTys::new_in(alloc);
    let Ok(concrete) = g.intern(PNode::Uint(UintTy::U64)) else { panic!("failed to intern concrete") };
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
    b.set_signature(sig);
    let vt = b.reference(RefKind::Vtable, 0);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let at = b.data_addr(vt);
    b.ret(&[at]);
    let func = match b.finish_checked() {
        Ok(value) => value,
        Err(err) => panic!("builds: {err:?}"),
    };
    assert!(blaze_lir::print(func.view()).contains("= vtable 0"), "{}", blaze_lir::print(func.view()));
    let mut code = Code::new_in(Global);
    let verified = match blaze_lir::verify(func.view()) {
        Ok(verified) => verified,
        Err(err) => panic!("the test's function is LIR: {err:?}"),
    };
    if let Err(err) = emit(verified, &[], Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs }, &mut code) {
        panic!("emits: {err:?}");
    }
    let named: Vec<RelocTo> = code.relocs.iter().map(|r| r.to).collect();
    assert_eq!(named, [RelocTo::Vtable(0)], "one literal word, the table's");
    let table = place_table(&f, C, concrete, 24, 8, &mut g);
    let exec = match Executable::written(code.bytes.len(), 0, |out, _| {
        let base = Cast::<usize, u64>::widen(out.as_ptr().expose_provenance());
        out.copy_from_slice(&code.bytes);
        for r in code.relocs.iter() {
            let to = match r.to {
                RelocTo::Vtable(0) => table,
                RelocTo::Code(off) => base + u64::from(off),
                other => panic!("no {other:?} here"),
            };
            let at = idx(r.at);
            out[at..at + 8].copy_from_slice(&to.wrapping_add_signed(r.addend).to_le_bytes());
        }
    }) {
        Ok(exec) => exec,
        Err(err) => panic!("the code maps: {err:?}"),
    };
    // SAFETY: the code is `fn() -> ptr` of the C convention, mapped and held by `exec`.
    let run: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
    let got = run();
    assert_eq!(got, table);
    let table_addr = match usize::try_from(got) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let table_ptr = core::ptr::with_exposed_provenance::<u64>(table_addr);
    // SAFETY: `got` is the leaked 8-word table `place_table` made (header 3 + 5 words).
    let words = unsafe { core::slice::from_raw_parts(table_ptr, 8) };
    assert_eq!((words[0], words[1], words[2]), (0, 24, 8), "no glue; size 24; alignment 8");
    assert_eq!(words[3], 0x1000 + 0x11, "z1 first: the first chain's root");
    let b_addr = match usize::try_from(words[6]) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let b_ptr = core::ptr::with_exposed_provenance::<u64>(b_addr);
    // SAFETY: word 6 is the address of `(u64, B)`'s leaked table (header 3 + b1, z1 is shared: 2 words).
    let b_words = unsafe { core::slice::from_raw_parts(b_ptr, 5) };
    assert_eq!((b_words[1], b_words[2]), (24, 8));
}

/// `MethodDispatch::ByValueShim` (`FnOnce::call_once`): gets slot 0 on `Once`, `Mut: Once`, and
/// `Fn: Mut`, reports `by_value == true` from `Shape::slot_info`, and emits
/// `VtableTarget::ByValueShim` in `Vtable::build` while `call_mut`/`call` emit `VtableTarget::Fn`.
#[test]
fn by_value_shim_method_gets_slot_and_by_value_target() {
    const ONCE_BV: [ObjectMethod; 1] = [ObjectMethod { item: ItemKey(0x51), dispatch: MethodDispatch::ByValueShim }];
    const MUT_M: [ObjectMethod; 1] = [ObjectMethod { item: ItemKey(0x61), dispatch: MethodDispatch::Direct }];
    const FN_M: [ObjectMethod; 1] = [ObjectMethod { item: ItemKey(0x71), dispatch: MethodDispatch::Direct }];
    const NODES: [PNode; 1] = [PNode::Param(1)];
    const LISTS: [PTy; 1] = [PTy(0)];
    const TYS: PTys<'static> = PTys::flat(&NODES, &LISTS);
    const ARG1: List = List { start: 0, len: 1 };
    const S_ONCE: [ObjectSuper; 1] = [ObjectSuper { trait_: ONCE, args: ARG1 }];
    const S_MUT: [ObjectSuper; 1] = [ObjectSuper { trait_: MUT, args: ARG1 }];
    let facts = |t: ItemKey| -> Option<ObjectTrait<'static>> {
        Some(match t {
            ONCE => ObjectTrait { supers: &[], tys: PTys::EMPTY, methods: &ONCE_BV, shape: id("once_bv") },
            MUT => ObjectTrait { supers: &S_ONCE, tys: TYS, methods: &MUT_M, shape: id("mut; once_bv") },
            FN => ObjectTrait { supers: &S_MUT, tys: TYS, methods: &FN_M, shape: id("fn; mut; once_bv") },
            _ => return None,
        })
    };
    let alloc = blaze_own::testing::heap().alloc();
    let s_once = match Shape::of(ONCE, facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Once shape: {err:?}"),
    };
    assert_eq!(s_once.slot_info(ItemKey(0x51)), Some((0, true)));
    let s_fn = match Shape::of(FN, facts, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Fn shape: {err:?}"),
    };
    assert_eq!(s_fn.slot_info(ItemKey(0x51)), Some((0, true)));
    assert_eq!(s_fn.slot_info(ItemKey(0x61)), Some((1, false)));
    assert_eq!(s_fn.slot_info(ItemKey(0x71)), Some((2, false)));
    assert_eq!(s_fn.upcast(ONCE), Some(Upcast::Prefix));
    let mut g = PortableTys::new_in(alloc);
    let Ok(u32_) = g.intern(PNode::Uint(UintTy::U32)) else { panic!("failed to intern u32_") };
    let Ok(u64_) = g.intern(PNode::Uint(UintTy::U64)) else { panic!("failed to intern u64_") };
    let Ok(at_args) = g.intern_list(&[u32_, u64_]) else { panic!("failed to intern at_args") };
    let vt = match Vtable::build(&s_fn, u32_, &[u64_], 4, 4, None, None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("Fn vtable: {err:?}"),
    };
    assert_eq!(
        &vt.relocs[..],
        &[
            (24, VtableTarget::ByValueShim(Instance { item: ItemKey(0x51), args: at_args })),
            (32, VtableTarget::Fn(Instance { item: ItemKey(0x61), args: at_args })),
            (40, VtableTarget::Fn(Instance { item: ItemKey(0x71), args: at_args })),
        ]
    );
}

/// Auto-trait-only trait objects (`dyn Send + Sync`, `AUTO_ONLY_PRINCIPAL`) have a header-only
/// 3-word vtable `[drop_in_place, size, align]` with zero methods and zero supertrait slots.
#[test]
fn auto_only_principal_builds_header_only_vtable() {
    let alloc = blaze_own::testing::heap().alloc();
    let shape = match Shape::of(super::AUTO_ONLY_PRINCIPAL, |_| None, alloc) {
        Ok(value) => value,
        Err(err) => panic!("auto-only shape: {err:?}"),
    };
    assert!(shape.words.is_empty());
    assert!(shape.prefix.is_empty());
    let mut g = PortableTys::new_in(alloc);
    let Ok(u32_) = g.intern(PNode::Uint(UintTy::U32)) else { panic!("failed to intern u32_") };
    let drop_args = match g.intern_list(&[u32_]) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let drop_fn = Instance { item: ItemKey(0xdd), args: drop_args };
    let vt = match Vtable::build(&shape, u32_, &[], 16, 8, Some(drop_fn), None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("auto-only vtable: {err:?}"),
    };
    assert_eq!(vt.bytes.len(), 24);
    let size = match <[u8; 8]>::try_from(&vt.bytes[8..16]) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(u64::from_le_bytes(size), 16);
    let align = match <[u8; 8]>::try_from(&vt.bytes[16..24]) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(u64::from_le_bytes(align), 8);
    assert_eq!(&vt.relocs[..], &[(0, VtableTarget::Fn(drop_fn))]);
    for (size, align) in [(0, 0), (12, 3), (12, 8)] {
        assert!(Vtable::build(&shape, u32_, &[], size, align, None, None, &mut g, &Fixture::missing(()), alloc, alloc).is_err());
    }
}

#[test]
fn poly_witness_descriptor_matches_header_words_and_keys_slot_mask() {
    use super::{
        PolyWitness, PolyWitnessBound, SinglePayloadTagSpec, VwtEnumTag, WITNESS_ALIGN_OFFSET,
        WITNESS_DROP_OFFSET, WITNESS_EXTRA_INHABITANTS_OFFSET, WITNESS_GET_TAG_OFFSET,
        WITNESS_HEADER_WORDS, WITNESS_SIZE_OFFSET, WITNESS_STORE_TAG_OFFSET, poly_witness_key,
    };
    use crate::layout::{LayoutCx, Layouts};

    let alloc = blaze_own::testing::heap().alloc();
    let f = TraitGraph::new(false);
    let shape = match Shape::of(C, |t| f.facts(t), alloc) {
        Ok(value) => value,
        Err(err) => panic!("C shape: {err:?}"),
    };
    let Some(facts) = f.facts(C) else { panic!("missing C facts") };
    let desc = match PolyWitness::of_shape(&shape, facts.shape) {
        Ok(desc) => desc,
        Err(err) => panic!("PolyWitness descriptor: {err:?}"),
    };
    assert_eq!(HEADER_WORDS, 3);
    assert_eq!(WITNESS_HEADER_WORDS, 6);
    assert_eq!(WITNESS_DROP_OFFSET, 0);
    assert_eq!(WITNESS_SIZE_OFFSET, 8);
    assert_eq!(WITNESS_ALIGN_OFFSET, 16);
    assert_eq!(WITNESS_EXTRA_INHABITANTS_OFFSET, 24);
    assert_eq!(WITNESS_GET_TAG_OFFSET, 32);
    assert_eq!(WITNESS_STORE_TAG_OFFSET, 40);
    assert_eq!(desc.header_words, 6);
    assert_eq!(idx(desc.body_words), shape.words.len());
    assert_eq!(desc.byte_len(), 8 * (6 + Cast::<usize, u64>::widen(shape.words.len())));
    let first = match PolyWitness::method_offset(0) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(first, 48);
    let second = match PolyWitness::method_offset(1) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(second, 56);

    let mut g = PortableTys::new_in(alloc);
    let Ok(u32_) = g.intern(PNode::Uint(UintTy::U32)) else { panic!("failed to intern u32_") };
    let Ok(u64_) = g.intern(PNode::Uint(UintTy::U64)) else { panic!("failed to intern u64_") };
    let bound = PolyWitnessBound { param_index: 1, principal: C, args: List::EMPTY };
    let vref = match PolyWitness::vtable_ref_for(bound, Some(0b1), &[u32_, u64_]) {
        Ok(value) => value,
        Err(err) => panic!("vtable ref for param 1: {err:?}"),
    };
    assert_eq!(vref, VtableRef { concrete: u64_, principal: C, args: List::EMPTY, slot_mask: Some(0b1) });
    let k_witness = match poly_witness_key(u64_, C, &[], desc.shape, 1, &mut g, alloc) {
        Ok(value) => value,
        Err(err) => panic!("witness key: {err:?}"),
    };
    let k_vtable = match vtable_key(u64_, C, &[], desc.shape, &mut g, alloc) {
        Ok(value) => value,
        Err(err) => panic!("vtable key: {err:?}"),
    };
    assert_ne!(k_witness, k_vtable);
    let unmasked = match poly_witness_key(u64_, C, &[], desc.shape, 0, &mut g, alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_ne!(k_witness, unmasked);

    let full_vt = match Vtable::build(&shape, u64_, &[], 8, 8, None, None, &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(value) => value,
        Err(err) => panic!("full C vtable: {err:?}"),
    };
    let mut layouts = Layouts::new_in(alloc);
    let id = match layouts.of(u64_, &mut LayoutCx { ground: &mut g, facts: &Fixture::missing(()), scratch: alloc }) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let masked_vt = match Vtable::build(&shape, u64_, &[], 8, 8, None, Some((1, *layouts.get(id))), &mut g, &Fixture::missing(()), alloc, alloc) {
        Ok(table) => table,
        Err(err) => panic!("masked C vtable: {err:?}"),
    };
    assert_eq!(masked_vt.bytes.len(), full_vt.bytes.len() + 24);
    assert_eq!(full_vt.relocs[0].0, 24);
    let [(32, VtableTarget::Fn(get)), (40, VtableTarget::Fn(store)), (48, _)] = &masked_vt.relocs[..] else {
        panic!("unexpected witness relocations {:?}", masked_vt.relocs);
    };
    let spec = SinglePayloadTagSpec::Direct { tag_bytes: 8 };
    assert_eq!(VwtEnumTag::of(*get, g.view()), Some(VwtEnumTag { is_store: false, ptr_bytes: 8, spec }));
    assert_eq!(VwtEnumTag::of(*store, g.view()), Some(VwtEnumTag { is_store: true, ptr_bytes: 8, spec }));
}

#[test]
fn poly_witness_tag_functions_follow_layout_niche_and_tag_width() {
    use super::{SinglePayloadTagSpec::{self, Direct, Niche}, VwtEnumTag, WITNESS_LAYOUT_PRINCIPAL};
    use crate::layout::{LayoutCx, Layouts};

    let alloc = blaze_own::testing::heap().alloc();
    let mut g = PortableTys::new_in(alloc);
    let Ok(u8_) = g.intern(PNode::Uint(UintTy::U8)) else { panic!("failed to intern u8_") };
    let Ok(u64_) = g.intern(PNode::Uint(UintTy::U64)) else { panic!("failed to intern u64_") };
    let Ok(align16) = g.intern(PNode::Uint(UintTy::U128)) else { panic!("failed to intern align16") };
    let Ok(zst) = g.intern(PNode::Tuple(List::EMPTY)) else { panic!("failed to intern zst") };
    let Ok(ref_u64) = g.intern(PNode::Ref(Mutbl::Not, u64_)) else { panic!("failed to intern ref_u64") };
    let Ok(ref_u8) = g.intern(PNode::Ref(Mutbl::Not, u8_)) else { panic!("failed to intern ref_u8") };
    let Ok(bool_) = g.intern(PNode::Bool) else { panic!("failed to intern bool_") };
    let Ok(char_) = g.intern(PNode::Char) else { panic!("failed to intern char_") };
    let Ok(slice) = g.intern(PNode::Slice(u8_)) else { panic!("failed to intern [u8]") };
    let Ok(ref_slice) = g.intern(PNode::Ref(Mutbl::Not, slice)) else { panic!("failed to intern &[u8]") };
    let mut wasm32 = Layouts::with_ptr_bytes_in(4, alloc);
    let null = SinglePayloadTagSpec::Pointer { offset: 0, start: 0 };
    let mut layouts = Layouts::new_in(alloc);
    let shape = match Shape::of(WITNESS_LAYOUT_PRINCIPAL, |_| None, alloc) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut pointer_tag = None;
    for (ty, expected, extra) in [
        (ref_u64, null, 1),
        (ref_u8, null, 1),
        (ref_slice, null, 1),
        (bool_, Niche { offset: 0, prim_bytes: 1, start: 2 }, 254),
        (char_, Niche { offset: 0, prim_bytes: 4, start: 0xFFFF_FFFF }, 0xFFEF_0000),
        (zst, Direct { tag_bytes: 1 }, 0),
        (u8_, Direct { tag_bytes: 1 }, 0),
        (u64_, Direct { tag_bytes: 8 }, 0),
        (align16, Direct { tag_bytes: 16 }, 0),
    ] {
        let (layouts, ptr_bytes) = if ty == ref_slice { (&mut wasm32, 4) } else { (&mut layouts, 8) };
        let id = match layouts.of(ty, &mut LayoutCx { ground: &mut g, facts: &Fixture::missing(()), scratch: alloc }) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        let layout = *layouts.get(id);
        if ty == ref_slice {
            // The adjacent length makes an erroneous eight-byte pointer access fit.
            assert_eq!(layout.size, 8);
            let Some(niche) = layout.niche else { panic!("missing slice address niche") };
            assert_eq!(niche.offset, 0);
            assert_eq!(niche.scalar.prim, crate::layout::Prim::Ptr);
            assert_eq!(niche.scalar.valid.end, u128::from(u32::MAX));
        }
        let spec = match SinglePayloadTagSpec::of(&layout) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        assert_eq!(spec, expected);
        if ty == ref_u64 {
            let mut short = layout;
            short.size -= 1;
            assert!(SinglePayloadTagSpec::of(&short).is_err());
            assert!(Vtable::build(&shape, ty, &[], 8, 4, None, Some((0, layout)), &mut g, &Fixture::missing(()), alloc, alloc).is_err());
        }
        let table = match Vtable::build(&shape, ty, &[], layout.size, layout.align_bytes(), None, Some((0, layout)), &mut g, &Fixture::missing(()), alloc, alloc) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        let extra_bytes = match <[u8; 8]>::try_from(&table.bytes[24..32]) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        assert_eq!(u64::from_le_bytes(extra_bytes), extra);
        let [(32, VtableTarget::Fn(get)), (40, VtableTarget::Fn(store))] = &table.relocs[..] else {
            panic!("unexpected value-only witness relocations {:?}", table.relocs);
        };
        for (f, is_store) in [(*get, false), (*store, true)] {
            let Some(tag) = VwtEnumTag::of(f, g.view()) else { panic!("missing enum tag") };
            assert_eq!(tag, VwtEnumTag { is_store, ptr_bytes, spec: expected });
            let built = match tag.build(alloc) {
                Ok(built) => built,
                Err(err) => panic!("verified tag LIR: {err:?}"),
            };
            assert_eq!(built.func.view().head.ptr_bits, u32::from(ptr_bytes) * 8);
            if expected == null {
                if ty == ref_slice {
                    assert_ne!(tag.key(), VwtEnumTag { ptr_bytes: 8, ..tag }.key());
                    let mut changed = tag;
                    changed.spec = SinglePayloadTagSpec::Pointer { offset: 0, start: 1u64 << 32 };
                    assert!(matches!(changed.build(alloc), Err(crate::BuildError::Malformed { .. })));
                    changed.spec = Niche { offset: u32::MAX - 8, prim_bytes: 16, start: 0 };
                    assert!(matches!(changed.build(alloc), Err(crate::BuildError::Malformed { .. })));
                    assert!(matches!(changed.instance(&mut g), Err(crate::BuildError::Malformed { .. })));
                    let Ok(fake) = g.intern(PNode::ConstValue { ty: u64_, bits: 0 }) else { panic!("fixture word") };
                    let Ok([kind, _]) = g.view().list(f.args) else { panic!("fixture tag args") };
                    let Ok(args) = g.intern_list(&[*kind, fake]) else { panic!("fixture list") };
                    assert_eq!(VwtEnumTag::of(Instance { args, ..f }, g.view()), None);
                }
                let integer = VwtEnumTag { is_store, ptr_bytes, spec: Niche { offset: 0, prim_bytes: ptr_bytes, start: 0 } };
                assert_ne!(tag.key(), integer.key());
                if !is_store {
                    let view = built.func.view();
                    assert!((0..view.len()).any(|i| {
                        let Ok(index) = u32::try_from(i) else { panic!("fixture index") };
                        view.op(i) == blaze_lir::Op::Load && view.ty(blaze_lir::Value(index)) == blaze_lir::Ty::PTR
                    }));
                }
            }
        }
        if ty == ref_u64 {
            pointer_tag = Some((*get, *store));
        } else if ty == ref_u8 {
            assert_eq!(pointer_tag, Some((*get, *store)), "references share the same tag functions");
        }
    }
}
