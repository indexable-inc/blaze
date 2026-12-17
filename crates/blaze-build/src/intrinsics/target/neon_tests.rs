//! The NEON integer intrinsics (target/neon.rs): their names as the one set `target::named`
//! asks, and their build, legalized as the Reference and Fast tiers take it (blaze-lir
//! `legalize`), then run by blaze-lir's reference evaluator.
//!
//! The rules are the Arm A64 instructions' (target/neon.rs's module doc): `TBL` gives 0 for an
//! index past the 16-byte table; `USHL`/`SSHL` shift by the signed low byte of each lane, right
//! for a negative amount, and an amount past the lane's width shifts every bit out.
//!
//! `every_neon_name_round_trips` prints "42 NEON names, each its own; llvm.aarch64.neon.tbl1.v4i16
//! refused"; `table_lookup_and_register_shifts` prints "tbl1.v16i8 = [10, 25, 0, 0, 13, 11, 12, 0,
//! 17, 17, 17, 17, 17, 17, 17, 25]; ushl.v2i64 by -1 and 4 = 0x4000000000000000 0xff000; by 64 and
//! -64 = 0 0; sshl.v2i64 by -1 and -100 = 0xc000000000000000 0xffffffffffffffff".

use alloc::alloc::Global;

use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::eval::{Outcome, Val, run_in};
use blaze_lir::func::{BlockKind, Conv, Func, RefId, SlotKind};
use blaze_lir::legalize::{QuadRoutines, SoftFloat, legalize};
use blaze_lir::{Builder, Flags, Full, Op, Ty};

use super::neon::{IntShape, NeonCall, NeonFn, NeonShape, ShiftImmRefused, all, shift_amount};
use super::{Target, named};

/// No `f128` routine is bound: these functions have no `f128` operation.
struct NoRoutines;

impl QuadRoutines for NoRoutines {
    fn routine(&self, _: SoftFloat) -> Option<RefId> {
        None
    }
}

/// The call named `name`, which must be in the set.
fn call(name: &str) -> NeonCall {
    match named(name) {
        Ok(Target::Neon(call)) => call,
        other => panic!("{name} is not a NEON call of the set: {other:?}"),
    }
}

/// The result of `call` of the 16-byte operands `ops` (an 8-byte operand reads its first 8) with
/// immediate `imm`, as its 16 bytes (an 8-byte result: its first 8, the rest 0).
fn run_ops_imm(call: NeonCall, ops: &[[u8; 16]], imm: u32) -> [u8; 16] {
    let mut out = [0u8; 16];
    let Some(shape) = call.vec_shape() else {
        panic!("vector NEON call");
    };
    let Ok(words) = usize::try_from(shape.bytes() / 8) else {
        panic!("word count");
    };
    for word in 0..words {
        let Ok(offset) = i32::try_from(word * 8) else { panic!("word offset") };
        let bits = word_of_ops(call, ops, imm, offset);
        out[word * 8..word * 8 + 8].copy_from_slice(&bits.to_le_bytes());
    }
    out
}

/// The result of `call` of the 16-byte operands `ops` (an 8-byte operand reads its first 8),
/// as its 16 bytes (an 8-byte result: its first 8, the rest 0).
fn run_ops(call: NeonCall, ops: &[[u8; 16]]) -> [u8; 16] {
    run_ops_imm(call, ops, 0)
}

/// The result of `call` of the 16 bytes `a` and `x` (an 8-byte operand reads their first 8),
/// as its 16 bytes (an 8-byte result: its first 8, the rest 0).
fn run(call: NeonCall, a: [u8; 16], x: [u8; 16]) -> [u8; 16] {
    run_ops(call, &[a, x])
}

/// The 8 bytes at `at` of the result of `call` of `ops` with immediate `imm`.
fn word_of_ops(call: NeonCall, ops: &[[u8; 16]], imm: u32, at: i32) -> u64 {
    let heap = blaze_own::testing::heap();
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let mut operands = Vec::new();
    for (bytes, &shape) in ops.iter().zip(call.operands()) {
        // 16 bytes at a 16-byte alignment (log2 4): every shape's load is aligned.
        let slot = b.slot(16, 4, SlotKind::Temp);
        let addr = b.slot_addr(slot);
        for (i, &byte) in bytes.iter().enumerate() {
            let v = b.iconst(Ty::I8, u128::from(byte));
            let Ok(offset) = i32::try_from(i) else { panic!("byte offset") };
            b.store(Flags::NONE, v, addr, offset, MemAttrs::aligned(0));
        }
        operands.push(b.load(shape.ty(), Flags::NONE, addr, 0, MemAttrs::aligned(4)));
    }
    let Some(r) = super::neon::build(&mut b, call, &operands, imm) else {
        panic!("matching operand count");
    };
    let slot = b.slot(16, 4, SlotKind::Temp);
    let addr = b.slot_addr(slot);
    b.store(Flags::NONE, r, addr, 0, MemAttrs::aligned(4));
    let w = b.load(Ty::I64, Flags::NONE, addr, at, MemAttrs::aligned(3));
    b.ret(&[w]);
    let f: Func<Global> = match b.finish_checked() {
        Ok(func) => func,
        Err(e) => panic!("{}: the built function verifies: {e:?}", call.link_name()),
    };

    let alloc = heap.alloc();
    let mut legal = f.view().to_func_in(alloc);
    if let Err(e) = legalize(&mut legal, &NoRoutines, alloc) {
        panic!("{}: the vector operations legalize: {e:?}", call.link_name());
    }
    let outcome = match run_in(legal.view(), &[], 1_000_000, Global) {
        Ok(outcome) => outcome,
        Err(err) => panic!("{}: {err:?}", "the evaluator models it"),
    };
    match outcome {
        Outcome::Returned(v) => match v.first() {
            Some(Val::Int(i)) => match u64::try_from(*i) {
                Ok(value) => value,
                Err(err) => panic!("{}: {err:?}", "an i64's bits"),
            },
            other => panic!("a non-integer result {other:?}"),
        },
        other => panic!("the run did not return: {other:?}"),
    }
}

/// Runs a scalar `.i32` NEON narrowing-shift call on 64-bit input `a` with immediate `imm`.
fn run_scalar_i32(call: NeonCall, a: u64, imm: u32) -> u32 {
    let heap = blaze_own::testing::heap();
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let val = b.iconst(Ty::I64, u128::from(a));
    let Some(r) = super::neon::build(&mut b, call, &[val], imm) else {
        panic!("scalar narrowing shift builds");
    };
    b.ret(&[r]);
    let f: Func<Global> = match b.finish_checked() {
        Ok(func) => func,
        Err(e) => panic!("{}: verifies: {e:?}", call.link_name()),
    };
    let alloc = heap.alloc();
    let mut legal = f.view().to_func_in(alloc);
    if let Err(e) = legalize(&mut legal, &NoRoutines, alloc) {
        panic!("{}: legalizes: {e:?}", call.link_name());
    }
    let outcome = match run_in(legal.view(), &[], 1_000_000, Global) {
        Ok(outcome) => outcome,
        Err(err) => panic!("{}: {err:?}", "the evaluator models it"),
    };
    match outcome {
        Outcome::Returned(v) => match v.first() {
            Some(Val::Int(i)) => match u32::try_from(*i) {
                Ok(value) => value,
                Err(err) => panic!("{}: {err:?}", "an i32's bits"),
            },
            other => panic!("a non-integer result {other:?}"),
        },
        other => panic!("the run did not return: {other:?}"),
    }
}

/// Two 64-bit lanes as 16 bytes, lane 0 first.
fn lanes64(lo: u64, hi: u64) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[..8].copy_from_slice(&lo.to_le_bytes());
    out[8..].copy_from_slice(&hi.to_le_bytes());
    out
}

fn lane_index(i: usize) -> u8 {
    let Ok(index) = u8::try_from(i) else { panic!("lane index") };
    index
}

/// The two 64-bit lanes of 16 bytes.
fn words(bytes: [u8; 16]) -> (u64, u64) {
    let (lo, hi) = bytes.split_at(8);
    let (Ok(lo), Ok(hi)) = (<[u8; 8]>::try_from(lo), <[u8; 8]>::try_from(hi)) else { panic!("8 bytes") };
    (u64::from_le_bytes(lo), u64::from_le_bytes(hi))
}

/// Every row of the set is found by its own link name and no other; a shape the library does
/// not declare `tbl1` at is refused by name. Without `named` asking target/neon.rs, the first
/// name is refused ("`llvm.aarch64.neon.tbl1.v8i8` is not a target intrinsic blaze knows").
#[test]
fn every_neon_name_round_trips() {
    let mut seen = 0;
    for c in all() {
        let name = c.link_name();
        assert_eq!(named(name), Ok(Target::Neon(c)), "{name}");
        assert_eq!(Target::Neon(c).link_name(), name);
        for &op in c.operands() {
            assert!(op.bytes() == 8 || op.bytes() == 16, "{name}");
        }
        seen += 1;
    }
    assert_eq!(seen, 87);
    let tbl = call("llvm.aarch64.neon.tbl1.v16i8");
    assert_eq!((tbl.func(), tbl.vec_shape()), (NeonFn::Tbl1, Some(IntShape::V16I8)));
    let tbx = call("llvm.aarch64.neon.tbx1.v16i8");
    assert_eq!((tbx.func(), tbx.vec_shape()), (NeonFn::Tbx1, Some(IntShape::V16I8)));
    let tbl2 = call("llvm.aarch64.neon.tbl2.v16i8");
    assert_eq!((tbl2.func(), tbl2.vec_shape()), (NeonFn::Tbl2, Some(IntShape::V16I8)));
    let tbl3 = call("llvm.aarch64.neon.tbl3.v16i8");
    assert_eq!((tbl3.func(), tbl3.vec_shape()), (NeonFn::Tbl3, Some(IntShape::V16I8)));
    let tbl4 = call("llvm.aarch64.neon.tbl4.v16i8");
    assert_eq!((tbl4.func(), tbl4.vec_shape()), (NeonFn::Tbl4, Some(IntShape::V16I8)));
    let tbx4 = call("llvm.aarch64.neon.tbx4.v16i8");
    assert_eq!((tbx4.func(), tbx4.vec_shape()), (NeonFn::Tbx4, Some(IntShape::V16I8)));
    let ushl = call("llvm.aarch64.neon.ushl.v2i64");
    let Some(ushl_shape) = ushl.vec_shape() else {
        panic!("vector");
    };
    assert_eq!((ushl.func(), ushl_shape, ushl_shape.lanes(), ushl_shape.width()), (NeonFn::Ushl, IntShape::V2I64, 2, 64));
    let sqshrun = call("llvm.aarch64.neon.sqshrun.v4i16");
    assert_eq!((sqshrun.func(), sqshrun.result_shape(), sqshrun.operands(), sqshrun.shift_imm_max()), (NeonFn::Sqshrun, NeonShape::Vec(IntShape::V4I16), &[IntShape::V4I32][..], Some(16)));
    let sqshrn_scalar = call("llvm.aarch64.neon.sqshrn.i32");
    assert_eq!((sqshrn_scalar.func(), sqshrn_scalar.result_shape(), sqshrn_scalar.is_scalar(), sqshrn_scalar.shift_imm_max()), (NeonFn::Sqshrn, NeonShape::ScalarI32, true, Some(32)));
    let Err(refused) = named("llvm.aarch64.neon.tbl1.v4i16") else {
        panic!("tbl1 is declared at v8i8 and v16i8 only");
    };
    assert_eq!(refused.to_string(), "`llvm.aarch64.neon.tbl1.v4i16` is not a target intrinsic blaze knows");
    assert!(named("llvm.aarch64.neon.tbl5.v16i8").is_err(), "A64 has no five-register table lookup");
    assert!(named("llvm.aarch64.neon.sqshrun.v16i8").is_err(), "sqshrun narrows into 64-bit D vectors only");
    assert!(named("llvm.aarch64.neon.sqshrun.v2i64").is_err(), "A64 has no 128-bit lane narrowing shift");
    println!("{seen} NEON names, each its own; llvm.aarch64.neon.tbl1.v4i16 refused");
}

#[test]
fn tbl3_tbl4_and_tbx2_to_tbx4_lookup_every_slice_and_boundary() {
    let t0: [u8; 16] = core::array::from_fn(|i| 10 + lane_index(i));
    let t1: [u8; 16] = core::array::from_fn(|i| 30 + lane_index(i));
    let t2: [u8; 16] = core::array::from_fn(|i| 50 + lane_index(i));
    let t3: [u8; 16] = core::array::from_fn(|i| 70 + lane_index(i));
    let def: [u8; 16] = [0xAA; 16];
    let idx: [u8; 16] = [0, 15, 16, 31, 32, 47, 48, 63, 64, 65, 128, 200, 240, 254, 255, 5];

    let got_tbl3 = run_ops(call("llvm.aarch64.neon.tbl3.v16i8"), &[t0, t1, t2, idx]);
    assert_eq!(got_tbl3, [10, 25, 30, 45, 50, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15]);

    let got_tbl4 = run_ops(call("llvm.aarch64.neon.tbl4.v16i8"), &[t0, t1, t2, t3, idx]);
    assert_eq!(got_tbl4, [10, 25, 30, 45, 50, 65, 70, 85, 0, 0, 0, 0, 0, 0, 0, 15]);

    let got_tbx2 = run_ops(call("llvm.aarch64.neon.tbx2.v16i8"), &[def, t0, t1, idx]);
    assert_eq!(got_tbx2, [10, 25, 30, 45, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 15]);

    let got_tbx3 = run_ops(call("llvm.aarch64.neon.tbx3.v16i8"), &[def, t0, t1, t2, idx]);
    assert_eq!(got_tbx3, [10, 25, 30, 45, 50, 65, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 15]);

    let got_tbx4 = run_ops(call("llvm.aarch64.neon.tbx4.v16i8"), &[def, t0, t1, t2, t3, idx]);
    assert_eq!(got_tbx4, [10, 25, 30, 45, 50, 65, 70, 85, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 15]);

    let got_tbl4_8 = run_ops(call("llvm.aarch64.neon.tbl4.v8i8"), &[t0, t1, t2, t3, idx]);
    assert_eq!(got_tbl4_8, [10, 25, 30, 45, 50, 65, 70, 85, 0, 0, 0, 0, 0, 0, 0, 0]);
}

/// `tbl1` gives 0 for indices 16, 255 and 128 (a build that masks the index to the table, as
/// a shift masks its amount, gives 10 for 16); `ushl` by -1 is a logical right shift (an
/// arithmetic one gives 0xc000..), by a lane of 0x104 shifts by its low byte 4 (one reading the
/// whole lane shifts 260 bits out and gives 0), by 64 and by -64 gives 0 (one masking the
/// amount gives 1 1); `sshl` by -100 fills with the sign.
#[test]
fn table_lookup_and_register_shifts() {
    let table: [u8; 16] = core::array::from_fn(|i| 10 + lane_index(i));
    let index: [u8; 16] = [0, 15, 16, 255, 3, 1, 2, 128, 7, 7, 7, 7, 7, 7, 7, 15];
    let looked = run(call("llvm.aarch64.neon.tbl1.v16i8"), table, index);
    assert_eq!(looked, [10, 25, 0, 0, 13, 11, 12, 0, 17, 17, 17, 17, 17, 17, 17, 25]);

    // Eight indices: the same lookup, lanes 8.. of the result 0 (the result is 8 bytes).
    let eight = run(call("llvm.aarch64.neon.tbl1.v8i8"), table, index);
    assert_eq!(eight, [10, 25, 0, 0, 13, 11, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

    let ushl = call("llvm.aarch64.neon.ushl.v2i64");
    let by_low_byte = words(run(ushl, lanes64(0x8000_0000_0000_0001, 0xff00), lanes64(u64::MAX, 0x0104)));
    assert_eq!(by_low_byte, (0x4000_0000_0000_0000, 0xff000));
    let past = words(run(ushl, lanes64(1, 1), lanes64(64, (-64i64).cast_unsigned())));
    assert_eq!(past, (0, 0));

    let sshl = call("llvm.aarch64.neon.sshl.v2i64");
    let signed = words(run(sshl, lanes64(1 << 63, 1 << 63), lanes64(u64::MAX, (-100i64).cast_unsigned())));
    assert_eq!(signed, (0xc000_0000_0000_0000, u64::MAX));

    // Byte lanes: an amount of -128 is past the width (its negation wraps in an `i8`), 7 is not.
    let bytes = run(call("llvm.aarch64.neon.ushl.v16i8"), [0x80; 16], {
        let mut by = [7u8; 16];
        by[0] = 0x80;
        by[1] = 8;
        by[2] = 0xf9; // -7
        by
    });
    assert_eq!(&bytes[..4], &[0, 0, 0x01, 0]);
    assert_eq!(bytes[4], 0, "0x80 << 7 is truncated to the lane");

    // The op count: `tbl1.v16i8` is one `swizzle`.
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let slot = b.slot(16, 4, SlotKind::Temp);
    let addr = b.slot_addr(slot);
    let v = b.load(IntShape::V16I8.ty(), Flags::NONE, addr, 0, MemAttrs::aligned(4));
    let Some(r) = super::neon::build(&mut b, call("llvm.aarch64.neon.tbl1.v16i8"), &[v, v], 0) else {
        panic!("two operands");
    };
    b.store(Flags::NONE, r, addr, 0, MemAttrs::aligned(4));
    b.ret(&[]);
    let f: Func<Global> = match b.finish_checked() {
        Ok(value) => value,
        Err(err) => panic!("{}: {err:?}", "the built function verifies"),
    };
    let view = f.view();
    assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Swizzle).count(), 1);

    println!(
        "tbl1.v16i8 = {looked:?}; ushl.v2i64 by -1 and 4 = {:#x} {:#x}; by 64 and -64 = {} {}; sshl.v2i64 by -1 and -100 = {:#x} {:#x}",
        by_low_byte.0, by_low_byte.1, past.0, past.1, signed.0, signed.1
    );
}

/// The pairwise maximum and minimum against Arm's rule computed here: lane `e` of the result is
/// `max`/`min` of lanes `2e` and `2e + 1` of `a`'s lanes then `x`'s, unsigned or signed by the
/// name. 0x80 is the unsigned larger and the signed smaller of 0x80 and 0x7f, so a build that
/// compares with the other signedness fails; one taking `x`'s pairs first fails at lane 0.
#[test]
fn pairwise_maximum_and_minimum() {
    let a: [u8; 16] = [0x80, 0x7f, 1, 2, 0xff, 0, 9, 9, 3, 200, 100, 50, 0x81, 0x01, 7, 8];
    let x: [u8; 16] = core::array::from_fn(|i| lane_index(i).wrapping_mul(37));
    for (prefix, signed, max) in [("umaxp", false, true), ("uminp", false, false), ("smaxp", true, true), ("sminp", true, false)] {
        for shape in ["v16i8", "v8i8", "v8i16", "v4i32", "v2i32"] {
            let name = format!("llvm.aarch64.neon.{prefix}.{shape}");
            let c = call(&name);
            let Some(shape_val) = c.vec_shape() else {
                panic!("vector");
            };
            let Ok(width) = usize::try_from(shape_val.width() / 8) else {
                panic!("lane width");
            };
            let Ok(lanes) = usize::try_from(shape_val.lanes()) else {
                panic!("lane count");
            };
            let lane = |bytes: &[u8], k: usize| -> i128 {
                let mut v = 0i128;
                for i in 0..width {
                    v |= i128::from(bytes[k * width + i]) << (8 * i);
                }
                let bits = shape_val.width();
                if signed && v >> (bits - 1) == 1 { v - (1i128 << bits) } else { v }
            };
            let concat = |k: usize| if k < lanes { lane(&a, k) } else { lane(&x, k - lanes) };
            let got = run(c, a, x);
            for e in 0..lanes {
                let (p, q) = (concat(2 * e), concat(2 * e + 1));
                let want = if max { p.max(q) } else { p.min(q) };
                assert_eq!(lane(&got, e), want, "{name} lane {e}");
            }
        }
    }
    let u = run(call("llvm.aarch64.neon.umaxp.v16i8"), a, x);
    let s = run(call("llvm.aarch64.neon.sminp.v16i8"), a, x);
    assert_eq!((u[0], s[0], u[8]), (0x80, 0x80, 37));
    println!("umaxp.v16i8 = {u:?}; sminp.v16i8 = {s:?}");
}

/// `tbx1` keeps the corresponding lane of `default` for out-of-range indices (`>= 16`), and
/// `tbl2` indexes a 32-byte table across two registers (`0..16` in `table0`, `16..32` in `table1`,
/// `>= 32` -> 0).
#[test]
fn table_lookup_ext_and_two_register_table() {
    let default: [u8; 16] = core::array::from_fn(|i| 0xa0 + lane_index(i));
    let table0: [u8; 16] = core::array::from_fn(|i| 10 + lane_index(i));
    let table1: [u8; 16] = core::array::from_fn(|i| 50 + lane_index(i));
    let index: [u8; 16] = [0, 15, 16, 255, 3, 17, 31, 32, 128, 7, 20, 0, 16, 31, 32, 15];

    let tbx16 = run_ops(call("llvm.aarch64.neon.tbx1.v16i8"), &[default, table0, index]);
    assert_eq!(tbx16, [10, 25, 0xa2, 0xa3, 13, 0xa5, 0xa6, 0xa7, 0xa8, 17, 0xaa, 10, 0xac, 0xad, 0xae, 25]);

    let tbx8 = run_ops(call("llvm.aarch64.neon.tbx1.v8i8"), &[default, table0, index]);
    assert_eq!(tbx8, [10, 25, 0xa2, 0xa3, 13, 0xa5, 0xa6, 0xa7, 0, 0, 0, 0, 0, 0, 0, 0]);

    let tbl2_16 = run_ops(call("llvm.aarch64.neon.tbl2.v16i8"), &[table0, table1, index]);
    assert_eq!(tbl2_16, [10, 25, 50, 0, 13, 51, 65, 0, 0, 17, 54, 10, 50, 65, 0, 25]);

    let tbl2_8 = run_ops(call("llvm.aarch64.neon.tbl2.v8i8"), &[table0, table1, index]);
    assert_eq!(tbl2_8, [10, 25, 50, 0, 13, 51, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
}

#[test]
fn sqdmulh_and_sqrdmulh_match_arm_saturation_and_rounding() {
    let ref_op = |a: i128, b: i128, bits: u32, round: bool| -> i128 {
        let mut prod = 2 * a * b;
        if round {
            prod += 1i128 << (bits - 1);
        }
        let shifted = prod.div_euclid(1i128 << bits);
        let max = (1i128 << (bits - 1)) - 1;
        let min = -(1i128 << (bits - 1));
        shifted.clamp(min, max)
    };

    // 32-bit lanes (`v2i32`, `v4i32`), including `i32::MIN * i32::MIN` saturation and rounding ties.
    let a32: [i32; 4] = [i32::MIN, i32::MIN, i32::MAX, -1];
    let b32: [i32; 4] = [i32::MIN, i32::MAX, i32::MAX, 0x4000_0000];
    let mut a32_b = [0u8; 16];
    let mut b32_b = [0u8; 16];
    for i in 0..4 {
        a32_b[i * 4..i * 4 + 4].copy_from_slice(&a32[i].to_le_bytes());
        b32_b[i * 4..i * 4 + 4].copy_from_slice(&b32[i].to_le_bytes());
    }
    for (prefix, round) in [("sqdmulh", false), ("sqrdmulh", true)] {
        for (shape, lanes) in [("v2i32", 2usize), ("v4i32", 4usize)] {
            let name = format!("llvm.aarch64.neon.{prefix}.{shape}");
            let got = run(call(&name), a32_b, b32_b);
            for i in 0..lanes {
                let Ok(bytes) = <[u8; 4]>::try_from(&got[i * 4..i * 4 + 4]) else { panic!("invalid lane bytes") };
                let g = i32::from_le_bytes(bytes);
                let Ok(w) = i32::try_from(ref_op(i128::from(a32[i]), i128::from(b32[i]), 32, round)) else {
                    panic!("saturated lane");
                };
                assert_eq!(g, w, "{name} lane {i}");
            }
        }
    }

    // 16-bit lanes (`v4i16`, `v8i16`).
    let a16: [i16; 8] = [i16::MIN, i16::MIN, i16::MAX, -1, 12345, -23456, 0, 16384];
    let b16: [i16; 8] = [i16::MIN, i16::MAX, i16::MAX, 16384, -9876, -11111, 32767, 16384];
    let mut a16_b = [0u8; 16];
    let mut b16_b = [0u8; 16];
    for i in 0..8 {
        a16_b[i * 2..i * 2 + 2].copy_from_slice(&a16[i].to_le_bytes());
        b16_b[i * 2..i * 2 + 2].copy_from_slice(&b16[i].to_le_bytes());
    }
    for (prefix, round) in [("sqdmulh", false), ("sqrdmulh", true)] {
        for (shape, lanes) in [("v4i16", 4usize), ("v8i16", 8usize)] {
            let name = format!("llvm.aarch64.neon.{prefix}.{shape}");
            let got = run(call(&name), a16_b, b16_b);
            for i in 0..lanes {
                let Ok(bytes) = <[u8; 2]>::try_from(&got[i * 2..i * 2 + 2]) else { panic!("invalid lane bytes") };
                let g = i16::from_le_bytes(bytes);
                let Ok(w) = i16::try_from(ref_op(i128::from(a16[i]), i128::from(b16[i]), 16, round)) else {
                    panic!("saturated lane");
                };
                assert_eq!(g, w, "{name} lane {i}");
            }
        }
    }
}

/// Arm A64 infinite-precision reference oracle for the entire NEON narrowing-shift family
/// (`sqshrn`, `uqshrn`, `sqshrun`, `sqrshrn`, `uqrshrn`, `sqrshrun`, `rshrn`) across every
/// narrow shape (`v8i8`, `v4i16`, `v2i32`, plus scalar `.i32`), covering `MIN`/`MAX`, rounding
/// ties (`-0.5 -> 0`, `MAX + 2^(n-1)` overflow prevention), shift = 1 and shift = max lane width,
/// and Issue #1260's concrete `vqshrun_n_s32::<4>` repro vector.
#[test]
fn narrowing_shifts_match_arm_saturation_and_rounding() {
    #[derive(Clone, Copy)]
    enum OutKind {
        SignedSat,
        UnsignedSat,
        Wrap,
    }

    let oracle = |raw: u64, wide_bits: u32, narrow_bits: u32, signed_in: bool, rounding: bool, out: OutKind, shift: u32| -> u64 {
        let elem: i128 = if signed_in {
            let mask = if wide_bits == 64 { u64::MAX } else { (1u64 << wide_bits) - 1 };
            let masked = raw & mask;
            let sign = 1u64 << (wide_bits - 1);
            if masked & sign != 0 { i128::from(masked) - (1i128 << wide_bits) } else { i128::from(masked) }
        } else {
            i128::from(raw)
        };
        let bias = if rounding { 1i128 << (shift - 1) } else { 0 };
        let shifted = (elem + bias).div_euclid(1i128 << shift);
        let mask = (1i128 << narrow_bits) - 1;
        let clamped = match out {
            OutKind::SignedSat => {
                let min = -(1i128 << (narrow_bits - 1));
                let max = (1i128 << (narrow_bits - 1)) - 1;
                shifted.clamp(min, max)
            }
            OutKind::UnsignedSat => shifted.clamp(0, mask),
            OutKind::Wrap => shifted,
        };
        match u64::try_from(clamped & mask) {
            Ok(value) => value,
            Err(err) => panic!("{}: {err:?}", "masked lane"),
        }
    };

    // Issue #1260 concrete repro: vqshrun_n_s32::<4>([100_000, -5, 70_000, 1 << 20]) == [6250, 0, 4375, 65535].
    let repro_in: [i32; 4] = [100_000, -5, 70_000, 1 << 20];
    let mut repro_bytes = [0u8; 16];
    for i in 0..4 {
        repro_bytes[i * 4..i * 4 + 4].copy_from_slice(&repro_in[i].to_le_bytes());
    }
    let repro_got = run_ops_imm(call("llvm.aarch64.neon.sqshrun.v4i16"), &[repro_bytes], 4);
    let repro_lanes: [u16; 4] = core::array::from_fn(|i| {
        let Ok(bytes) = <[u8; 2]>::try_from(&repro_got[i * 2..i * 2 + 2]) else { panic!("invalid lane bytes") };
        u16::from_le_bytes(bytes)
    });
    assert_eq!(repro_lanes, [6250, 0, 4375, 65535]);
    assert_eq!(&repro_got[8..], &[0u8; 8], "8-byte D result leaves upper 8 bytes zero");

    let families: [(&str, bool, bool, OutKind); 7] = [
        ("sqshrn", true, false, OutKind::SignedSat),
        ("sqrshrn", true, true, OutKind::SignedSat),
        ("sqshrun", true, false, OutKind::UnsignedSat),
        ("sqrshrun", true, true, OutKind::UnsignedSat),
        ("uqshrn", false, false, OutKind::UnsignedSat),
        ("uqrshrn", false, true, OutKind::UnsignedSat),
        ("rshrn", false, true, OutKind::Wrap),
    ];

    // v8i8 (8 lanes of i16/u16 -> i8/u8), shifts 1, 4, 7, 8.
    let v16_sets: [[u16; 8]; 2] = [
        [i16::MIN.cast_unsigned(), i16::MAX.cast_unsigned(), u16::MAX, 0, 1, (-1i16).cast_unsigned(), (-2i16).cast_unsigned(), 127],
        [128, (-128i16).cast_unsigned(), (-129i16).cast_unsigned(), 0xFF7F, 0xFF80, 0x7F80, 0x8001, 0x0101],
    ];
    for (prefix, signed_in, rounding, out_kind) in families {
        let c = call(&format!("llvm.aarch64.neon.{prefix}.v8i8"));
        for &lanes in &v16_sets {
            let mut bytes = [0u8; 16];
            for i in 0..8 {
                bytes[i * 2..i * 2 + 2].copy_from_slice(&lanes[i].to_le_bytes());
            }
            for shift in [1u32, 4, 7, 8] {
                let got = run_ops_imm(c, &[bytes], shift);
                for i in 0..8 {
                    let Ok(want) = u8::try_from(oracle(u64::from(lanes[i]), 16, 8, signed_in, rounding, out_kind, shift)) else {
                        panic!("narrow lane");
                    };
                    assert_eq!(got[i], want, "{prefix}.v8i8 shift={shift} lane={i} in={:#06x}", lanes[i]);
                }
            }
        }
    }

    // v4i16 (4 lanes of i32/u32 -> i16/u16), shifts 1, 4, 15, 16.
    let v32_sets: [[u32; 4]; 3] = [
        [i32::MIN.cast_unsigned(), i32::MAX.cast_unsigned(), u32::MAX, 0],
        [1, (-1i32).cast_unsigned(), (-2i32).cast_unsigned(), 0x7FFF_8000],
        [0xFFFF_7FFF, 0xFFFF_8000, (-32768i32).cast_unsigned(), (-32769i32).cast_unsigned()],
    ];
    for (prefix, signed_in, rounding, out_kind) in families {
        let c = call(&format!("llvm.aarch64.neon.{prefix}.v4i16"));
        for &lanes in &v32_sets {
            let mut bytes = [0u8; 16];
            for i in 0..4 {
                bytes[i * 4..i * 4 + 4].copy_from_slice(&lanes[i].to_le_bytes());
            }
            for shift in [1u32, 4, 15, 16] {
                let got = run_ops_imm(c, &[bytes], shift);
                for i in 0..4 {
                    let Ok(bytes) = <[u8; 2]>::try_from(&got[i * 2..i * 2 + 2]) else { panic!("invalid lane bytes") };
                    let g = u16::from_le_bytes(bytes);
                    let Ok(want) = u16::try_from(oracle(u64::from(lanes[i]), 32, 16, signed_in, rounding, out_kind, shift)) else {
                        panic!("narrow lane");
                    };
                    assert_eq!(g, want, "{prefix}.v4i16 shift={shift} lane={i} in={:#010x}", lanes[i]);
                }
            }
        }
    }

    // v2i32 (2 lanes of i64/u64 -> i32/u32), shifts 1, 16, 31, 32.
    let v64_sets: [[u64; 2]; 4] = [
        [i64::MIN.cast_unsigned(), i64::MAX.cast_unsigned()],
        [u64::MAX, 0],
        [(-1i64).cast_unsigned(), (-2i64).cast_unsigned()],
        [0xFFFF_FFFF_8000_0000, 0x7FFF_FFFF_8000_0000],
    ];
    for (prefix, signed_in, rounding, out_kind) in families {
        let c = call(&format!("llvm.aarch64.neon.{prefix}.v2i32"));
        for &lanes in &v64_sets {
            let bytes = lanes64(lanes[0], lanes[1]);
            for shift in [1u32, 16, 31, 32] {
                let got = run_ops_imm(c, &[bytes], shift);
                for i in 0..2 {
                    let Ok(bytes) = <[u8; 4]>::try_from(&got[i * 4..i * 4 + 4]) else { panic!("invalid lane bytes") };
                    let g = u32::from_le_bytes(bytes);
                    let Ok(want) = u32::try_from(oracle(lanes[i], 64, 32, signed_in, rounding, out_kind, shift)) else {
                        panic!("narrow lane");
                    };
                    assert_eq!(g, want, "{prefix}.v2i32 shift={shift} lane={i} in={:#018x}", lanes[i]);
                }
            }
        }
    }

    // Scalar `.i32` narrowing shifts (`vqshrnd_n_s64` / `vqshrnd_n_u64`).
    let scalar_inputs: [u64; 8] = [
        i64::MIN.cast_unsigned(),
        i64::MAX.cast_unsigned(),
        u64::MAX,
        0,
        1,
        (-1i64).cast_unsigned(),
        (1u64 << 48),
        (-(1i64 << 48)).cast_unsigned(),
    ];
    for (name, signed_in, out_kind) in [
        ("llvm.aarch64.neon.sqshrn.i32", true, OutKind::SignedSat),
        ("llvm.aarch64.neon.uqshrn.i32", false, OutKind::UnsignedSat),
    ] {
        let c = call(name);
        for &x in &scalar_inputs {
            for shift in [1u32, 16, 31, 32] {
                let g = run_scalar_i32(c, x, shift);
                let Ok(want) = u32::try_from(oracle(x, 64, 32, signed_in, false, out_kind, shift)) else {
                    panic!("narrow lane");
                };
                assert_eq!(g, want, "{name} shift={shift} in={x:#018x}");
            }
        }
    }
}

/// Narrowing-shift immediates must be constant `i32` values in `1..=result_lane_width`; out-of-range,
/// wrong-type, or non-constant values are refused cleanly.
#[test]
fn narrowing_shift_immediate_validation() {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let param = b.param(Ty::I32);

    let one = b.iconst(Ty::I32, 1);
    let max16 = b.iconst(Ty::I32, 16);
    let zero = b.iconst(Ty::I32, 0);
    let too_big = b.iconst(Ty::I32, 17);
    let neg = b.iconst(Ty::I32, u128::from(u32::MAX));
    let wide_i64 = b.iconst(Ty::I64, 4);
    let byte4 = b.iconst(Ty::I8, 4);
    let sext4 = b.convert(Op::Sext, Flags::NONE, Ty::I32, byte4);

    assert_eq!(shift_amount(&b, one, 16), Ok(1));
    assert_eq!(shift_amount(&b, max16, 16), Ok(16));
    assert_eq!(shift_amount(&b, sext4, 16), Ok(4));
    assert_eq!(shift_amount(&b, zero, 16), Err(ShiftImmRefused::OutOfRange));
    assert_eq!(shift_amount(&b, too_big, 16), Err(ShiftImmRefused::OutOfRange));
    assert_eq!(shift_amount(&b, neg, 16), Err(ShiftImmRefused::OutOfRange));
    assert_eq!(shift_amount(&b, wide_i64, 16), Err(ShiftImmRefused::NotConstant));
    assert_eq!(shift_amount(&b, param, 16), Err(ShiftImmRefused::NotConstant));

    // `neon::build` also refuses out-of-range immediates directly.
    let slot = b.slot(16, 4, SlotKind::Temp);
    let addr = b.slot_addr(slot);
    let v = b.load(IntShape::V4I32.ty(), Flags::NONE, addr, 0, MemAttrs::aligned(4));
    let sqshrun = call("llvm.aarch64.neon.sqshrun.v4i16");
    assert!(super::neon::build(&mut b, sqshrun, &[v], 0).is_none());
    assert!(super::neon::build(&mut b, sqshrun, &[v], 17).is_none());
    assert!(super::neon::build(&mut b, sqshrun, &[v], 1).is_some());
    assert!(super::neon::build(&mut b, sqshrun, &[v], 16).is_some());
    b.ret(&[]);
    let _: Func<Global> = match b.finish_checked() {
        Ok(value) => value,
        Err(err) => panic!("{}: {err:?}", "validation builder function verifies"),
    };
}
