//! The program's data and functions in the evaluator ([`super::data`]): a string datum read
//! by byte, a static whose relocation points at a second datum, read-only data refused a write
//! and a mutable static keeping one, a table of function pointers called through, a signature
//! mismatch, and function pointer equality. Each expectation is from LIR's own semantics
//! (docs/plan/design/lir.md), quoted at the test.

use blaze_own::testing::TestHeap;

use super::{Bodies, BodyId, EvalError, Outcome, Val, run_calls_in, run_in};
use crate::tests::must_ok_msg;
use crate::{
    View,
    body::{Datum, DatumId, DatumReloc, Target},
    builder::{Builder, Full, MemAttrs, Param, Variadic},
    flags::{Flags, IntCond},
    func::{BlockKind, Conv, Func, MemAttrsRec, RefId, RefKind, SigId, Value},
    ty::Ty,
};

const FUEL: u64 = 100_000;
const F: BodyId = BodyId([1; 32]);
const G1: BodyId = BodyId([2; 32]);
const G2: BodyId = BodyId([3; 32]);
/// A static whose 8 bytes are a pointer to `T` plus 1.
const S: DatumId = DatumId([4; 32]);
/// The bytes `xyz`.
const T: DatumId = DatumId([5; 32]);
/// A mutable static `i32` holding 1.
const M: DatumId = DatumId([6; 32]);
/// A table of two function pointers, `G1`'s then `G2`'s.
const V: DatumId = DatumId([7; 32]);

const MALFORMED: DatumId = DatumId([8; 32]);
const PAST_END: DatumId = DatumId([9; 32]);
const BAD_RELOCS: [DatumReloc; 3] = [
    DatumReloc { offset: 0, target: Target::Datum(T), addend: 0 },
    DatumReloc { offset: 1, target: Target::Datum(T), addend: 0 },
    DatumReloc { offset: u32::MAX, target: Target::Datum(T), addend: 0 },
];

const S_RELOCS: [DatumReloc; 1] = [DatumReloc { offset: 0, target: Target::Datum(T), addend: 1 }];
const V_RELOCS: [DatumReloc; 2] = [
    DatumReloc { offset: 0, target: Target::Func(G1), addend: 0 },
    DatumReloc { offset: 8, target: Target::Func(G2), addend: 0 },
];

/// A builder of a function taking `params` and returning `rets`, its entry block begun.
fn start(params: &[Ty], rets: &[Ty]) -> Builder<TestHeap, Full> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = signature(&mut b, params, rets);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    b
}

fn signature(b: &mut Builder<TestHeap, Full>, params: &[Ty], rets: &[Ty]) -> SigId {
    let params: Vec<Param> = params.iter().map(|&it| Param::of(it)).collect();
    let rets: Vec<Param> = rets.iter().map(|&it| Param::of(it)).collect();
    b.sig(Conv::C, Variadic::No, &params, &rets)
}

/// `fn() -> i32 { n }`.
fn returning(n: u128) -> Func<TestHeap> {
    let mut b = start(&[], &[Ty::I32]);
    let n = b.iconst(Ty::I32, n);
    b.ret(&[n]);
    must_ok_msg(b.finish_checked(), "the callee builds")
}

/// The program: `f`'s references by what they name, the data above, `G1` returning 10 and `G2`
/// returning 20.
struct Prog {
    refs: Vec<(RefId, Target)>,
    g1: Func<TestHeap>,
    g2: Func<TestHeap>,
}

impl Prog {
    fn new(refs: Vec<(RefId, Target)>) -> Prog {
        Prog { refs, g1: returning(10), g2: returning(20) }
    }
}

impl Bodies for Prog {
    fn callee(&self, _from: BodyId, _reference: RefId) -> Option<(BodyId, View<'_>)> {
        None
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        let found = self.refs.iter().find(|it| it.0 == reference)?;
        (from == F).then_some(found.1)
    }

    fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
        let (bytes, align, relocs, writable): (&[u8], u8, &[DatumReloc], bool) = match id {
            S => (&[0; 8], 3, &S_RELOCS, false),
            T => (b"xyz", 0, &[], false),
            M => (&[1, 0, 0, 0], 2, &[], true),
            V => (&[0; 16], 3, &V_RELOCS, false),
            MALFORMED => (&[0; 16], 3, &BAD_RELOCS[..2], false),
            PAST_END => (&[0; 16], 3, &BAD_RELOCS[2..], false),
            _ => return None,
        };
        Some(Datum { bytes, align, relocs, writable })
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        match id {
            G1 => Some(self.g1.view()),
            G2 => Some(self.g2.view()),
            _ => None,
        }
    }
}

fn undefined(inst: Value, why: &'static str) -> Outcome<TestHeap> {
    Outcome::Undefined { inst: inst.index(), why }
}

/// `b"hello"[2]` from the function's own data. lir.md: "`func_addr`, `data_addr` and
/// `tls_addr` of a reference", and the tables hold "the function's data and its relocations":
/// `data_addr` of the data row points at its first byte, so the byte at offset 2 is `l`.
/// Expected: `test eval::data_tests::a_string_datums_third_byte_loads ... ok`.
#[test]
fn a_string_datums_third_byte_loads() {
    let mut b = start(&[], &[Ty::I8]);
    let hello = b.data(b"hello", 0, &[]);
    let p = b.data_addr(hello);
    let third = b.load(Ty::I8, Flags::NONE, p, 2, MemAttrs::aligned(0));
    b.ret(&[third]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    let outcome = must_ok_msg(run_in(f.view(), &[], FUEL, TestHeap), "the evaluator runs it");
    assert_eq!(outcome, Outcome::<TestHeap>::Returned([Val::Int(u128::from(b'l'))].to_vec_in(TestHeap)));
}

/// A static whose word is the address of a second datum plus 1, read through. lir.md: "the
/// function's data and its relocations"; blaze-build's form (data.rs): "an 8-byte
/// little-endian word ... becomes the address of the target plus that addend": the pointer
/// loaded from the static reaches `xyz` at 1, so the byte read is `y`.
/// Expected: `test eval::data_tests::a_statics_relocation_reaches_a_second_datum ... ok`.
#[test]
fn a_statics_relocation_reaches_a_second_datum() {
    let mut b = start(&[], &[Ty::I8]);
    let s = b.reference(RefKind::Static, 0);
    let p = b.data_addr(s);
    let q = b.load(Ty::PTR, Flags::NONE, p, 0, MemAttrs::aligned(3));
    let y = b.load(Ty::I8, Flags::NONE, q, 0, MemAttrs::aligned(0));
    b.ret(&[y]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    let prog = Prog::new(vec![(s, Target::Datum(S))]);
    let outcome = must_ok_msg(run_calls_in(f.view(), F, &[], FUEL, &prog, TestHeap), "the evaluator runs it");
    assert_eq!(outcome, Outcome::<TestHeap>::Returned([Val::Int(u128::from(b'y'))].to_vec_in(TestHeap)));
}

/// A write to the function's own data is undefined; a mutable static keeps a write, and a
/// second `data_addr` of it is the same datum (placed once per run). lir.md: "`data_addr` ...
/// of a reference"; the Reference's undefined behaviour list: "Mutating immutable bytes";
/// blaze-build's form: a datum says "whether it may be written (a `static mut`, ...)".
/// Expected: `test eval::data_tests::read_only_data_refuses_a_write_and_a_mutable_static_keeps_one ... ok`.
#[test]
fn read_only_data_refuses_a_write_and_a_mutable_static_keeps_one() {
    let mut b = start(&[], &[]);
    let ab = b.data(b"ab", 0, &[]);
    let p = b.data_addr(ab);
    let seven = b.iconst(Ty::I8, 7);
    b.store(Flags::NONE, seven, p, 0, MemAttrs::aligned(0));
    b.ret(&[]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    let outcome = must_ok_msg(run_in(f.view(), &[], FUEL, TestHeap), "the evaluator runs it");
    let store = Value(seven.0 + 1);
    assert_eq!(outcome, undefined(store, "a write to read-only data"));

    let mut b = start(&[], &[Ty::I32]);
    let m = b.reference(RefKind::Static, 0);
    let p = b.data_addr(m);
    let v = b.iconst(Ty::I32, 41);
    b.store(Flags::NONE, v, p, 0, MemAttrs::aligned(2));
    let again = b.data_addr(m);
    let x = b.load(Ty::I32, Flags::NONE, again, 0, MemAttrs::aligned(2));
    b.ret(&[x]);
    let g = must_ok_msg(b.finish_checked(), "g builds");
    let prog = Prog::new(vec![(m, Target::Datum(M))]);
    let outcome = must_ok_msg(run_calls_in(g.view(), F, &[], FUEL, &prog, TestHeap), "the evaluator runs it");
    assert_eq!(outcome, Outcome::<TestHeap>::Returned([Val::Int(41)].to_vec_in(TestHeap)));
}

/// The vtable shape: a read-only table of two function pointers, each loaded (`invariant`,
/// `nonnull`, as blaze-build's vtable loads are) and called through. lir.md: "`call`,
/// `call_indirect`": the call runs the function the pointer is, so the two give 10 and 20.
/// Expected: `test eval::data_tests::a_table_of_function_pointers_calls_each_callee ... ok`.
#[test]
fn a_table_of_function_pointers_calls_each_callee() {
    let mut b = start(&[], &[Ty::I32, Ty::I32]);
    let sig = signature(&mut b, &[], &[Ty::I32]);
    let v = b.reference(RefKind::Vtable, 0);
    let table = b.data_addr(v);
    let attrs = MemAttrs { bits: MemAttrsRec::INVARIANT | MemAttrsRec::NONNULL, ..MemAttrs::aligned(3) };
    let first = b.load(Ty::PTR, Flags::NONE, table, 0, attrs);
    let x = b.call_indirect(Flags::NONE, first, sig, &[]);
    let second = b.load(Ty::PTR, Flags::NONE, table, 8, attrs);
    let y = b.call_indirect(Flags::NONE, second, sig, &[]);
    b.ret(&[x, y]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    let prog = Prog::new(vec![(v, Target::Datum(V))]);
    let outcome = must_ok_msg(run_calls_in(f.view(), F, &[], FUEL, &prog, TestHeap), "the evaluator runs it");
    assert_eq!(outcome, Outcome::<TestHeap>::Returned([Val::Int(10), Val::Int(20)].to_vec_in(TestHeap)));
}

/// A call through `G1`'s pointer as if it returned `i64`. lir.md: "`call`, `call_indirect`";
/// the Reference: "Calling a function with the wrong call ABI" is undefined, so the call is
/// undefined behaviour by name, at the call.
/// Expected: `test eval::data_tests::a_call_through_a_pointer_of_another_signature_is_undefined ... ok`.
#[test]
fn a_call_through_a_pointer_of_another_signature_is_undefined() {
    let mut b = start(&[], &[Ty::I64]);
    let wide = signature(&mut b, &[], &[Ty::I64]);
    let g = b.reference(RefKind::Func, 0);
    let p = b.func_addr(g);
    let x = b.call_indirect(Flags::NONE, p, wide, &[]);
    b.ret(&[x]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    let prog = Prog::new(vec![(g, Target::Func(G1))]);
    let outcome = must_ok_msg(run_calls_in(f.view(), F, &[], FUEL, &prog, TestHeap), "the evaluator runs it");
    assert_eq!(outcome, undefined(x, "a call through a function pointer of another signature"));
}

/// Two references to `G1` give equal pointers; `G1`'s and `G2`'s differ; neither is null.
/// lir.md: "`func_addr` ... of a reference": the pointer IS the function, one per function in
/// a run (blaze folds no two functions together), so: equal, unequal, not null.
/// Expected: `test eval::data_tests::function_pointers_are_equal_by_function ... ok`.
#[test]
fn function_pointers_are_equal_by_function() {
    let mut b = start(&[], &[Ty::I1, Ty::I1, Ty::I1]);
    let (r0, r1, r2) = (b.reference(RefKind::Func, 0), b.reference(RefKind::Func, 1), b.reference(RefKind::Func, 2));
    let (a, a2, c) = (b.func_addr(r0), b.func_addr(r1), b.func_addr(r2));
    let null = b.null();
    let same = b.icmp(IntCond::Eq, a, a2);
    let other = b.icmp(IntCond::Eq, a, c);
    let not_null = b.icmp(IntCond::Ne, a, null);
    b.ret(&[same, other, not_null]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    let prog = Prog::new(vec![(r0, Target::Func(G1)), (r1, Target::Func(G1)), (r2, Target::Func(G2))]);
    let outcome = must_ok_msg(run_calls_in(f.view(), F, &[], FUEL, &prog, TestHeap), "the evaluator runs it");
    assert_eq!(outcome, Outcome::<TestHeap>::Returned([Val::Int(1), Val::Int(0), Val::Int(1)].to_vec_in(TestHeap)));
}

#[test]
fn a_provider_cannot_overlap_or_wrap_relocations() {
    let mut b = start(&[], &[Ty::PTR]);
    let r = b.reference(RefKind::Static, 0);
    let p = b.data_addr(r);
    b.ret(&[p]);
    let f = must_ok_msg(b.finish_checked(), "static reference builds");
    for (id, what) in [
        (MALFORMED, "overlapping pointer relocations in a datum"),
        (PAST_END, "a relocation past its datum's bytes"),
    ] {
        let prog = Prog::new(vec![(r, Target::Datum(id))]);
        let run = run_calls_in(f.view(), F, &[], FUEL, &prog, TestHeap);
        assert_eq!(run.map(|_| ()), Err(EvalError::Unsupported { inst: p.index(), op: crate::Op::DataAddr, what }));
    }
}

#[test]
fn an_offset_function_pointer_cannot_be_assumed_nonnull() {
    let mut b = start(&[], &[Ty::I1]);
    let r = b.reference(RefKind::Func, 0);
    let p = b.func_addr(r);
    let minus_one = b.iconst(Ty::I64, u128::from(u64::MAX));
    let q = b.ptr_add(Flags::NONE, p, minus_one);
    let null = b.null();
    let test = b.icmp(IntCond::Ne, q, null);
    b.ret(&[test]);
    let f = must_ok_msg(b.finish_checked(), "pointer comparison builds");
    let prog = Prog::new(vec![(r, Target::Func(G1))]);
    assert!(matches!(run_calls_in(f.view(), F, &[], FUEL, &prog, TestHeap),
        Err(EvalError::Unsupported { op: crate::Op::Icmp, .. })));
}

#[test]
fn an_indirect_call_requires_matching_pointer_width_and_abi_extension() {
    let mut b = start(&[], &[Ty::I8]);
    let sig = signature(&mut b, &[], &[Ty::I8]);
    let r = b.reference(RefKind::Func, 0);
    let p = b.func_addr(r);
    let result = b.call_indirect(Flags::NONE, p, sig, &[]);
    b.ret(&[result]);
    let f = must_ok_msg(b.finish_checked(), "indirect call builds");
    for bits in [32, 64] {
        let mut callee = Builder::<TestHeap, Full>::new_in(bits, TestHeap);
        let mut ret = Param::of(Ty::I8);
        if bits == 64 {
            ret.ext = crate::func::Ext::Sext;
        }
        let sig = callee.sig(Conv::C, Variadic::No, &[], &[ret]);
        callee.set_signature(sig);
        let entry = callee.create_block(BlockKind::Normal);
        callee.begin(entry);
        let byte = callee.iconst(Ty::I8, 255);
        callee.ret(&[byte]);
        let mut prog = Prog::new(vec![(r, Target::Func(G1))]);
        prog.g1 = must_ok_msg(callee.finish_checked(), "callee builds");
        let run = run_calls_in(f.view(), F, &[], FUEL, &prog, TestHeap);
        if bits == 32 {
            assert!(matches!(run, Err(EvalError::Unsupported { op: crate::Op::CallIndirect, .. })));
        } else {
            assert_eq!(must_ok_msg(run, "runs"), undefined(result, "a call through a function pointer of another signature"));
        }
    }
}
