//! Fast crate-local integration test for `blaze_ladder::hot_meta` and `#[blaze::hot_state]`
//! attribute parsing (`blaze_ladder::front2::heads::is_hot_state_attr`).

use crate::test_assert::Must;
use blaze_code::record::Symbol;
use blaze_ids::ContentId;
use blaze_ladder::front2::heads::is_hot_state_attr;
use blaze_ladder::hot_meta::{CompiledHotMeta, HotMetaDecodeError, HotSwapVerdict};
use blaze_lir::{
    BlockKind, Builder, Flags, Op, Ty,
    builder::{Full, Param, Variadic},
    func::Conv,
    verify_in,
};
use blaze_own::testing::heap;

#[test]
fn hot_meta_round_trips_and_decides_hot_swap_vs_abi_refusal() {
    let h = heap();
    let a = h.alloc();
    let sym = Symbol::of_name("app::tick");

    let mut b1 = Builder::<_, Full>::new_in(64, a);
    let s1 = b1.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
    b1.set_signature(s1);
    let e1 = b1.create_block(BlockKind::Normal);
    b1.begin(e1);
    let p1 = b1.param(Ty::I32);
    let one = b1.iconst(Ty::I32, 1);
    let r1 = b1.binary(Op::Add, Flags::NONE, p1, one);
    b1.ret(&[r1]);
    let f1 = b1.finish().must("finish function");

    // Body-only edit: +1 -> *3
    let mut b2 = Builder::<_, Full>::new_in(64, a);
    let s2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
    b2.set_signature(s2);
    let e2 = b2.create_block(BlockKind::Normal);
    b2.begin(e2);
    let p2 = b2.param(Ty::I32);
    let three = b2.iconst(Ty::I32, 3);
    let r2 = b2.binary(Op::Mul, Flags::NONE, p2, three);
    b2.ret(&[r2]);
    let f2 = b2.finish().must("finish function");

    // Signature edit: i32 -> i64 param
    let mut b3 = Builder::<_, Full>::new_in(64, a);
    let s3 = b3.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I32)]);
    b3.set_signature(s3);
    let e3 = b3.create_block(BlockKind::Normal);
    b3.begin(e3);
    let _p3 = b3.param(Ty::I64);
    let z = b3.iconst(Ty::I32, 0);
    b3.ret(&[z]);
    let f3 = b3.finish().must("finish function");

    let m1 = CompiledHotMeta::from_lir(sym, verify_in(f1.view(), a).must("verify LIR"), ContentId([1; 32]), 64).must("compiled metadata");
    let m2 = CompiledHotMeta::from_lir(sym, verify_in(f2.view(), a).must("verify LIR"), ContentId([2; 32]), 72).must("compiled metadata");
    let m3 = CompiledHotMeta::from_lir(sym, verify_in(f3.view(), a).must("verify LIR"), ContentId([3; 32]), 48).must("compiled metadata");

    assert_eq!(m1.can_hot_swap_to(&m1), HotSwapVerdict::Unchanged);
    assert_eq!(m1.can_hot_swap_to(&m2), HotSwapVerdict::HotSwapCodeOnly);
    assert!(matches!(m1.can_hot_swap_to(&m3), HotSwapVerdict::RefuseAbiChanged { .. }));

    let encoded = m2.encode();
    let decoded = CompiledHotMeta::decode(&encoded).must("round-trip decode");
    assert_eq!(decoded, m2);

    let mut bad = encoded;
    bad[0] = b'X';
    assert!(matches!(CompiledHotMeta::decode(&bad), Err(HotMetaDecodeError::BadMagic(_))));
}

#[test]
fn hot_state_attr_matches_blaze_and_bare_spellings() {
    assert!(is_hot_state_attr("blaze::hot_state"));
    assert!(is_hot_state_attr(" blaze :: hot_state "));
    assert!(is_hot_state_attr("hot_state"));
    assert!(!is_hot_state_attr("blaze::linear"));
    assert!(!is_hot_state_attr("clippy::hot_state"));
}
