//! `read_via_copy` in constants (`core::intrinsics::read_via_copy::<T>(ptr: *const T) -> T`):
//! the implementation detail of `core::ptr::read`, reading a bitwise copy of `*ptr` of type `T`.
//!
//! Covers scalars, wide pointers, aggregates (with pointer provenance preserved), zero-sized
//! types (including non-null aligned integer pointers like `NonNull::dangling()`), lazy statics,
//! and undefined-behaviour refusals (null/unaligned integer pointers, dangling allocations,
//! out-of-bounds reads, uninitialized scalars, and invalid `bool` bit patterns).
//!
//! Control: with the `Intrinsic::ReadViaCopy` arm removed from `machine.rs::intrinsic`, every
//! constant here is refused with `Unsupported { what: "read_via_copy" }`.

use blaze_typeck::{Mutbl, PNode};

use super::{eval_int, world};
use crate::{Intrinsic, Refusal};

#[test]
fn relocations_follow_the_target_pointer_width() {
    use crate::mem::{Memory, Origin, Pointer, Scalar};
    let mut mem = Memory::new_in(8, blaze_own::testing::heap().alloc());
    mem.ptr_bytes = 4;
    let id = mem.allocate(8, 2, true, Origin::Local).unwrap();
    let p = Pointer { alloc: id, offset: 0 };
    let ptr = Scalar::Ptr(p.at(7));
    mem.write(p, 4, ptr).unwrap();
    mem.write(p.at(2), 0, Scalar::Int(0)).unwrap();
    mem.copy(p, p.at(4), 4).unwrap();
    assert_eq!(mem.read(p, 4), Ok(ptr));
    assert_eq!(mem.read(p.at(4), 4), Ok(ptr));
    assert_eq!(mem.read(p, 8), Err(Refusal::PartialPointer { offset: 0 }));
    mem.memset(p.at(3), 1, 0).unwrap();
    assert_eq!(mem.read(p, 1), Err(Refusal::Uninit { offset: 0 }));
    assert_eq!(mem.read(p.at(4), 4), Ok(ptr));
    mem.fill(id, &[0; 8], &[(0, id), (4, id)]).unwrap();
    assert_eq!(mem.read(p.at(4), 4), Ok(Scalar::Ptr(p)));
}

#[test]
fn empty_memory_ranges_require_live_in_bounds_endpoints() {
    use crate::mem::{Memory, Origin, Pointer};
    let mut mem = Memory::new_in(8, blaze_own::testing::heap().alloc());
    let id = mem.allocate(8, 3, true, Origin::Local).unwrap();
    let p = Pointer { alloc: id, offset: 0 };
    let end = p.at(8);
    mem.copy(end, end, 0).unwrap();
    mem.memset(end, 0, 0).unwrap();
    mem.deinit(end, 0).unwrap();
    let beyond = end.at(1);
    let oob = || Refusal::OutOfBounds { offset: 9, size: 0, len: 8 };
    assert_eq!(mem.copy(beyond, p, 0), Err(oob()));
    assert_eq!(mem.copy(p, beyond, 0), Err(oob()));
    assert_eq!(mem.memset(beyond, 0, 0), Err(oob()));
    assert_eq!(mem.deinit(beyond, 0), Err(oob()));
    mem.kill(id);
    assert_eq!(mem.copy(p, p, 0), Err(Refusal::Dangling));
    assert_eq!(mem.memset(p, 0, 0), Err(Refusal::Dangling));
    assert_eq!(mem.deinit(p, 0), Err(Refusal::Dangling));
}

/// The suite's world with `read_via_copy<T>(ptr: *const T) -> T` declared.
fn world_read_via_copy() -> crate::fixture::World {
    let mut w = world();
    let p0 = w.fx.param(0);
    let ptr = w.fx.ty(PNode::Ptr(Mutbl::Not, p0));
    w.intrinsic("read_via_copy", 1, &[ptr], p0, Intrinsic::ReadViaCopy);
    w
}

/// Scalars, aggregates, wide pointers, lazy statics, and ZSTs read through `read_via_copy`.
#[test]
fn read_via_copy_reads_values_and_preserves_provenance() {
    let mut w = world_read_via_copy();
    w.strukt("Pair", &[("a", "u32"), ("b", "u32")]);
    w.strukt("Holder", &[("p", "&u32"), ("tag", "u32")]);
    w.strukt("Unit", &[]);
    w.const_fn("ptr_read_u32", &[("p", "*const u32")], "u32", "{ unsafe { read_via_copy::<u32>(p) } }");
    w.stat("TARGET", "u32", "0xdead_beef");
    w.konst("SCALAR", "u32", "{ let x = 0x1234_5678u32; ptr_read_u32(&raw const x) }");
    w.konst("FROM_STATIC", "u32", "unsafe { read_via_copy::<u32>(&raw const TARGET) }");
    w.konst("AGG", "u32", "{ let p = Pair { a: 10, b: 32 }; let q = unsafe { read_via_copy::<Pair>(&raw const p) }; q.a + q.b }");
    w.konst("WIDE", "u8", "{ let a = [10u8, 20, 30]; let s: &[u8] = &a; let s2 = unsafe { read_via_copy::<&[u8]>(&raw const s) }; s2[1] }");
    w.konst(
        "PROV",
        "u32",
        "{ let x = 77u32; let h = Holder { p: &x, tag: 5 }; let h2 = unsafe { read_via_copy::<Holder>(&raw const h) }; *h2.p + h2.tag }",
    );
    w.konst("ZST_LIVE", "u32", "{ let u = Unit {}; let _u2 = unsafe { read_via_copy::<Unit>(&raw const u) }; 9 }");
    w.konst("ZST_DANGLING_INT", "u32", "{ let _u = unsafe { read_via_copy::<Unit>(1usize as *const Unit) }; 11 }");
    w.build();

    assert_eq!(eval_int(&mut w, "SCALAR"), Ok(0x1234_5678));
    assert_eq!(eval_int(&mut w, "FROM_STATIC"), Ok(0xdead_beef));
    assert_eq!(eval_int(&mut w, "AGG"), Ok(42));
    assert_eq!(eval_int(&mut w, "WIDE"), Ok(20));
    assert_eq!(eval_int(&mut w, "PROV"), Ok(82));
    assert_eq!(eval_int(&mut w, "ZST_LIVE"), Ok(9));
    assert_eq!(eval_int(&mut w, "ZST_DANGLING_INT"), Ok(11));
}

/// Invalid pointer reads are refused by name: null, dangling, out-of-bounds, uninit scalar,
/// invalid bool bit pattern, and null ZST pointer.
#[test]
fn read_via_copy_refuses_ub() {
    let mut w = world_read_via_copy();
    w.strukt("Unit", &[]);
    w.enum_("Never", None, &[]);
    w.const_fn("dangle", &[], "*const u32", "{ let x = 5u32; &raw const x }");
    w.konst("NULL_U32", "u32", "unsafe { read_via_copy::<u32>(0usize as *const u32) }");
    w.konst("NULL_ZST", "u32", "{ let _ = unsafe { read_via_copy::<Unit>(0usize as *const Unit) }; 1 }");
    w.konst("DANGLE", "u32", "unsafe { read_via_copy::<u32>(dangle()) }");
    w.konst("OOB", "u32", "{ let b = 1u8; unsafe { read_via_copy::<u32>(&raw const b as *const u32) } }");
    w.konst("UNINIT", "u32", "{ let x: u32; unsafe { read_via_copy::<u32>(&raw const x) } }");
    w.konst("DEREF_ARRAY", "u32", "{ let x: [u8; 2]; let p = &raw const x; let _v = unsafe { *p }; 1 }");
    w.konst("UNINIT_ARRAY", "u32", "{ let x: [u8; 2]; let _v = unsafe { read_via_copy::<[u8; 2]>(&raw const x) }; 1 }");
    w.konst("BAD_BOOL", "bool", "{ let b = 2u8; unsafe { read_via_copy::<bool>(&raw const b as *const bool) } }");
    w.konst("BAD_REF", "u32", "{ let b = 2u8; let p = &b; let _r = unsafe { read_via_copy::<&bool>(&raw const p as *const &bool) }; 1 }");
    w.konst("EMPTY_ENUM", "u32", "{ let _n = unsafe { read_via_copy::<Never>(1usize as *const Never) }; 1 }");
    w.build();

    assert_eq!(w.eval("NULL_U32").expect_err("NULL_U32").refusal, Refusal::IntAsPointer);
    assert_eq!(w.eval("NULL_ZST").expect_err("NULL_ZST").refusal, Refusal::IntAsPointer);
    assert_eq!(w.eval("DANGLE").expect_err("DANGLE").refusal, Refusal::Dangling);
    assert_eq!(w.eval("OOB").expect_err("OOB").refusal, Refusal::OutOfBounds { offset: 0, size: 4, len: 1 });
    assert_eq!(w.eval("UNINIT").expect_err("UNINIT").refusal, Refusal::Uninit { offset: 0 });
    assert!(matches!(w.eval("DEREF_ARRAY").expect_err("discarded dereference").refusal, Refusal::Uninit { .. }));
    assert!(matches!(w.eval("UNINIT_ARRAY").expect_err("discarded array").refusal, Refusal::Uninit { .. }));
    assert_eq!(w.eval("BAD_BOOL").expect_err("BAD_BOOL").refusal, Refusal::InvalidBool { value: 2 });
    assert_eq!(w.eval("BAD_REF").expect_err("discarded reference").refusal, Refusal::InvalidBool { value: 2 });
    assert_eq!(w.eval("EMPTY_ENUM").expect_err("discarded empty enum").refusal, Refusal::Unreachable);
}

#[test]
fn typed_access_checks_both_base_and_offset_even_for_zero_bytes() {
    let mut w = world_read_via_copy();
    let p = w.fx.param(0);
    let src = w.fx.ty(PNode::Ptr(Mutbl::Not, p));
    let dst = w.fx.ty(PNode::Ptr(Mutbl::Mut, p));
    let unit = w.ty("()");
    let byte = w.ty("u8");
    let count = w.fx.usize();
    w.intrinsic("write_via_move", 1, &[dst, p], unit, Intrinsic::WriteViaMove);
    w.intrinsic("write_bytes", 1, &[dst, byte, count], unit, Intrinsic::WriteBytes);
    w.intrinsic("copy", 1, &[src, dst, count], unit, Intrinsic::Copy);
    w.intrinsic("copy_nonoverlapping", 1, &[src, dst, count], unit, Intrinsic::CopyNonoverlapping);
    w.konst("BASE", "u32", "{ let a = [1u8; 4]; unsafe { read_via_copy::<u32>(&raw const a as *const u32) } }");
    w.konst("OFFSET", "u16", "{ let a = 1u32; let b = unsafe { &*(&raw const a as *const [u8; 4]) }; unsafe { read_via_copy::<u16>(&raw const b[1] as *const u16) } }");
    w.konst("LOAD", "u32", "{ let a = [1u8; 4]; unsafe { *(&raw const a as *const u32) } }");
    w.konst("STORE", "()", "{ let mut a = [1u8; 4]; unsafe { *(&raw mut a as *mut u32) = 0; } }");
    w.konst("MOVE", "()", "{ let mut a = [1u8; 4]; unsafe { write_via_move::<u32>(&raw mut a as *mut u32, 0) } }");
    w.konst("FILL", "()", "{ let mut a = [1u8; 4]; unsafe { write_bytes::<u32>(&raw mut a as *mut u32, 0, 0) } }");
    w.konst("SRC", "()", "{ let a = [1u8; 4]; let mut b = 0u32; unsafe { copy::<u32>(&raw const a as *const u32, &raw mut b, 1) } }");
    w.konst("DST", "()", "{ let a = 0u32; let mut b = [1u8; 4]; unsafe { copy_nonoverlapping::<u32>(&raw const a, &raw mut b as *mut u32, 0) } }");
    w.konst("ZREAD", "[u64; 0]", "{ let a = 1u8; unsafe { read_via_copy::<[u64; 0]>(&raw const a as *const [u64; 0]) } }");
    w.konst("ZWRITE", "()", "{ let mut a = 1u8; unsafe { write_via_move::<[u64; 0]>(&raw mut a as *mut [u64; 0], [0u64; 0]) } }");
    w.const_fn("dead", &[], "*mut u64", "{ let mut a = 0u64; &raw mut a }");
    w.konst("ZDEAD", "()", "unsafe { write_via_move::<[u64; 0]>(dead() as *mut [u64; 0], [0u64; 0]) }");
    w.konst("ZGOOD", "[u64; 0]", "{ let a = [0u64; 0]; unsafe { read_via_copy::<[u64; 0]>(&raw const a) } }");
    w.konst("BYTES", "u32", "{ let a = [42u8, 0, 0, 0]; let mut b = 0u32; unsafe { copy_nonoverlapping::<u8>(&raw const a[0], &raw mut b as *mut u8, 4); } b }");
    w.build();
    for name in ["BASE", "OFFSET", "LOAD", "STORE", "MOVE", "FILL", "SRC", "DST", "ZREAD", "ZWRITE"] {
        let why = w.eval(name).expect_err(name).refusal;
        assert!(matches!(why, Refusal::Misaligned { actual_log2: 0, .. }), "{name}: {why:?}");
    }
    assert_eq!(w.eval("ZDEAD").expect_err("dead allocation").refusal, Refusal::Dangling);
    w.eval("ZGOOD").expect("aligned zero-sized local");
    assert_eq!(eval_int(&mut w, "BYTES"), Ok(42));
}

#[test]
fn packed_field_access_uses_the_wrapper_alignment() {
    let mut w = world_read_via_copy();
    let packed = w.strukt("Unaligned", &[("value", "u32")]);
    w.packed_is(packed);
    w.konst("DIRECT", "u32", "{
        let mut buf = [0u8; 4];
        let p = &raw mut buf as *mut Unaligned;
        unsafe { (*p).value = 42; (*p).value }
    }");
    w.konst("TYPED", "u32", "{
        let buf = [0u8; 4];
        let p = &raw const buf as *const Unaligned;
        unsafe { read_via_copy::<u32>(&raw const (*p).value) }
    }");
    w.build();
    assert_eq!(eval_int(&mut w, "DIRECT"), Ok(42));
    assert_eq!(w.eval("TYPED").expect_err("typed field pointer").refusal,
        Refusal::Misaligned { required_log2: 2, actual_log2: 0 });
}

/// Default-binding-mode destructuring of a reference in a `const fn` parameter or `let`
/// (metrics' `const fn hash_label(Label(key, value): &Label) -> u64`): `typeck` records
/// `pat_ty` at the peeled type `Label`, while the argument/initializer arrives as `&Label`.
#[test]
fn peeled_ref_pattern_in_const_fn_param_and_let() {
    let mut w = world();
    w.strukt("Pair", &[("a", "u32"), ("b", "u32")]);
    w.const_fn("sum_ref", &[("Pair { a, b }", "&Pair")], "u32", "{ *a + *b }");
    w.konst("PARAM", "u32", "{ let p = Pair { a: 19, b: 23 }; sum_ref(&p) }");
    w.konst("LET", "u32", "{ let p = Pair { a: 30, b: 12 }; let Pair { a, b } = &p; *a + *b }");
    w.build();

    assert_eq!(eval_int(&mut w, "PARAM"), Ok(42));
    assert_eq!(eval_int(&mut w, "LET"), Ok(42));
}
