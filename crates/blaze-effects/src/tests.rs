//! The summary and its checks over verified AIR fixtures.
//!
//! Items: k10 `Cell::set` as its body is after inlining `UnsafeCell::get` (the shared pointer
//! made mutable: the one primitive); k20 a `static X: AtomicU32`; k21 a `static Y: u32`; k40 a
//! memo's `get_or_compute<#[blaze::pure] F>`; k50 `__rust_alloc`.

use core::convert::Infallible;

use blaze_air::{
    AirBody, AirBodyBuilder, AirBodyView, AirTy, AssertKind, BinOp, Block, BlockDecl, BlockKind, BorrowKind,
    Callee, CalleeId, CastKind, ClosureKind, ConstDecl, ConstId, ConstKind, ItemId, LoanDecl,
    Local, LocalDecl, LocalKind, Operand, Place, PlaceId, PortableTy, PortableTys, Proj, Range,
    RefEntry, Span, Statement, StmtKind, SuspendKind, SwitchCase, UnOp, Unwind, Value, ref_kind,
};
use blaze_ids::Fingerprint;
use blaze_own::{Alloc, LinearGuard};

use blaze_ty::effect_ty::{EffectError, EffectSet};

use crate::check::{Declared, Judged, chain, check_bound_args, check_declared, judge};
use crate::facts::{Answer, DropStyle, EffectFacts, RowFrom, Shape, StaticKind, Target, Unseen};
use crate::guard;
use crate::scan::{Cause, Op, ScanError, scan};
use crate::solve::{Known, Solver, Source};

const UNIT: AirTy = AirTy(0);
const WORD: AirTy = AirTy(1);
const CELL: AirTy = AirTy(2);
const SHARED_CELL: AirTy = AirTy(3);
const CONST_CELL_PTR: AirTy = AirTy(4);
const MUT_WORD_PTR: AirTy = AirTy(5);
const EXCL_CELL: AirTy = AirTy(6);
const CAPTURING: AirTy = AirTy(7);
const SHARED_CAPTURING: AirTy = AirTy(8);
const NONCAPTURING: AirTy = AirTy(9);
const SHARED_NONCAPTURING: AirTy = AirTy(10);
const SHARED_WORD: AirTy = AirTy(11);
const ATOMIC: AirTy = AirTy(12);
const SHARED_ATOMIC: AirTy = AirTy(13);
const BOOL: AirTy = AirTy(14);
const FLOAT: AirTy = AirTy(15);
const SHARED_WORD_REF: AirTy = AirTy(16);
const SLOT_PTR: AirTy = AirTy(17);
const WRITER: AirTy = AirTy(18);
const WRITER_REF: AirTy = AirTy(19);
const WRITER_PTR: AirTy = AirTy(20);
const MEMO_FN: AirTy = AirTy(21);
const ITER: AirTy = AirTy(22);
const ITER_REF: AirTy = AirTy(23);
const OPTION: AirTy = AirTy(24);
const BOXED_CELL: AirTy = AirTy(25);
const SUB_ROOTS: u32 = 1024;

const ASCENDING: u128 = 0xa0;
const CHECKED_ASCENT: u128 = 0xa1;
const DESCENDING: u128 = 0xa2;
const HALVING: u128 = 0xa3;
const STATIONARY: u128 = 0xa4;
const SKIPPED_STEP: u128 = 0xa5;
const WRONG_DIRECTION: u128 = 0xa6;
const WRAPPING: u128 = 0xa7;
const CHECKED_WRAP: u128 = 0xa8;
const SPIN: u128 = 0xa9;
const NESTED: u128 = 0xaa;
const INNER_SPIN: u128 = 0xab;
const SHRINK: u128 = 0xac;
const ITERATE: u128 = 0xad;
const RESET_ITER: u128 = 0xae;
const IRREDUCIBLE: u128 = 0xaf;
const NEXT: u128 = 0xb0;
const RECUR: u128 = 0xb1;
const SHARED_NEXT: u128 = 0xb2;
const CHECKED_RECUR: u128 = 0xb3;
const TRAPPING_RECUR: u128 = 0xb4;
const DECREASES: u128 = 0xb5;
const CERTIFIED_CALL: u128 = 0xb6;
const EVEN: u128 = 0xb7;
const ODD: u128 = 0xb8;
const FIRST: u128 = 0xb9;
const SECOND: u128 = 0xba;
const UNGUARDED: u128 = 0xbb;
const TWICE: u128 = 0xbc;
const ALIASED: u128 = 0xbd;
const NOT_NEXT: u128 = 0xbe;
const TWO_LATCHES: u128 = 0xbf;
const RESET: u128 = 0xc0;
const MEASURED_LOOP: u128 = 0xc1;
const OWNED_NEXT: u128 = 0xc2;
const WHOLE_SLICE: u128 = 0xc3;
const SLICE_TAIL: u128 = 0xc4;
const ALTERNATING: u128 = 0xc5;
const LOCAL_LEFT: u128 = 0xc6;
const LOCAL_RIGHT: u128 = 0xc7;
const SHARED_LEFT: u128 = 0xc8;
const SHARED_RIGHT: u128 = 0xc9;
const MISMATCH_LEFT: u128 = 0xca;
const MISMATCH_RIGHT: u128 = 0xcb;
const RAW_TAIL: u128 = 0xcc;
const TRIM_END: u128 = 0xcd;
const ABSOLUTE_END: u128 = 0xce;
const BARE_DOWNCAST: u128 = 0xcf;
const INDIRECT_SELF: u128 = 0xd0;
const UNRANKED_CALL: u128 = 0xd1;
const ALIASED_ITER: u128 = 0xd2;
const MUTATING_ITER_LOOP: u128 = 0xd3;
const UNCERTIFIED_CALL: u128 = 0xd4;

const SHRINK_TWO_WEAK: u128 = 0xd5;
const SHRINK_TWO: u128 = 0xd6;
const SHIFT_LOOP_31: u128 = 0xd7;
const SHIFT_LOOP_32: u128 = 0xd8;
const RAW_TWO_WEAK: u128 = 0xd9;
const RAW_TWO: u128 = 0xda;
const SHIFT_RECUR_31: u128 = 0xdb;
const SHIFT_RECUR_32: u128 = 0xdc;
const COMMON_SECOND: u128 = 0xdd;
const INTRINSIC_SELF: u128 = 0xde;
const CHECKED_SHRINK_TWO: u128 = 0xdf;
const PATTERN_LOOP_1: u128 = 0xe0;
const PATTERN_LOOP_32: u128 = 0xe1;
const PATTERN_RECUR_1: u128 = 0xe2;
const PATTERN_RECUR_32: u128 = 0xe3;

const KEYS: &[u128] = &[
    0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x10, 0x11, 0x12, 0x18, 0x19, 0x1a, 0x1b, 0x20, 0x21,
    0x30, 0x31, 0x40, 0x50,
    0x51, 0x60, 0x61, 0x68, 0x72, 0x99,
    NEXT, RECUR, SHARED_NEXT, CHECKED_RECUR, TRAPPING_RECUR, DECREASES, CERTIFIED_CALL,
    EVEN, ODD, FIRST, SECOND, UNGUARDED, NOT_NEXT,
    OWNED_NEXT, WHOLE_SLICE, SLICE_TAIL, ALTERNATING, LOCAL_LEFT, LOCAL_RIGHT,
    SHARED_LEFT, SHARED_RIGHT, MISMATCH_LEFT, MISMATCH_RIGHT,
    RAW_TAIL, TRIM_END, ABSOLUTE_END, BARE_DOWNCAST, INDIRECT_SELF, UNRANKED_CALL,
    UNCERTIFIED_CALL, RAW_TWO_WEAK, RAW_TWO, SHIFT_RECUR_31, SHIFT_RECUR_32,
    COMMON_SECOND, INTRINSIC_SELF, PATTERN_RECUR_1, PATTERN_RECUR_32,
];

/// The world: bodies by key, statics, foreign functions, and callable bounds.
struct World {
    /// Keys whose body is known to exist but whose record is still pending.
    pending: &'static [u128],
}

const WORLD: World = World { pending: &[] };

#[track_caller]
fn fixture_index(index: usize) -> u32 {
    let Ok(id) = u32::try_from(index) else { panic!("fixture index {index} exceeds u32") };
    id
}

fn item(key: u128) -> ItemId {
    let Ok(index) = KEYS.binary_search(&key) else { panic!("missing fixture item k{key:x}") };
    ItemId(fixture_index(index))
}

fn fixture(inst: u128) -> AirBody using alloc: Alloc<'_> {
    let mut tys = PortableTys::new();
    for ty in [
        PortableTy::Unit,
        match inst {
            0x83 | 0x8e | 0x8f => PortableTy::I32,
            SHIFT_LOOP_31 | SHIFT_LOOP_32 | SHIFT_RECUR_31 | SHIFT_RECUR_32
            | PATTERN_LOOP_1 | PATTERN_LOOP_32 | PATTERN_RECUR_1 | PATTERN_RECUR_32 => PortableTy::Usize,
            _ => PortableTy::U32,
        },
        PortableTy::Adt { item: item(0x03), args: Range::EMPTY },
        PortableTy::SharedRef(CELL),
        PortableTy::RawConst(CELL),
        PortableTy::RawMut(WORD),
        PortableTy::MutRef(CELL),
        PortableTy::Closure { item: item(0x30), ordinal: 0, args: Range::EMPTY },
        PortableTy::SharedRef(CAPTURING),
        PortableTy::Closure { item: item(0x31), ordinal: 0, args: Range::EMPTY },
        PortableTy::SharedRef(NONCAPTURING),
        PortableTy::SharedRef(WORD),
        PortableTy::Adt { item: item(0x04), args: Range::EMPTY },
        PortableTy::SharedRef(ATOMIC),
        PortableTy::Bool,
        PortableTy::F32,
        PortableTy::SharedRef(SHARED_WORD),
        PortableTy::RawMut(SHARED_CELL),
        PortableTy::Adt { item: item(0x05), args: Range::EMPTY },
        PortableTy::MutRef(WRITER),
        PortableTy::RawMut(WRITER),
        PortableTy::FnDef { item: item(0x40), args: Range::EMPTY },
        PortableTy::Adt { item: item(0x06), args: Range::EMPTY },
        PortableTy::MutRef(ITER),
        PortableTy::Adt { item: item(0x07), args: Range::EMPTY },
        PortableTy::Adt { item: item(0x08), args: Range::EMPTY },
    ] {
        tys.push(ty);
    }
    let mut f = Fixture { body: AirBodyBuilder::new(tys), block_start: 0 };
    for &key in KEYS {
        let kind = match key {
            0x03..=0x08 => ref_kind::ADT,
            0x20 | 0x21 => ref_kind::STATIC,
            0x30 | 0x31 => ref_kind::CLOSURE_OWNER,
            0x60 | INTRINSIC_SELF => ref_kind::INTRINSIC,
            _ => ref_kind::FN,
        };
        f.body.refs.push(RefEntry::new(Fingerprint(key), Range::EMPTY, 0, kind, 0));
    }
    let ret_ty = if matches!(inst, 0x14 | 0x15 | 0x16 | 0x31) { WORD } else { UNIT };
    let ret = f.local(ret_ty, LocalKind::Return);
    match inst {
        // Cell::set mutates through a writable pointer made from a shared reference.
        0x10 => {
            let this = f.local(SHARED_CELL, LocalKind::Param(0));
            let value = f.local(WORD, LocalKind::Param(1));
            let raw = f.local(CONST_CELL_PTR, LocalKind::Temp(0));
            let writable = f.local(MUT_WORD_PTR, LocalKind::Temp(1));
            let data = f.project(this, Proj::Deref, CELL);
            f.assign(raw, Value::RawAddress { place: data, mutable: false }, (0, 4));
            f.assign(
                writable,
                Value::Cast {
                    kind: CastKind::PtrToPtr,
                    operand: Operand::Copy(raw),
                    ty: MUT_WORD_PTR,
                },
                (5, 9),
            );
            let dst = f.project(writable, Proj::Deref, WORD);
            f.stmt(StmtKind::StorePlace { place: dst, value: Operand::Copy(value) }, (10, 14));
        }
        // Shared cell, shared reborrow of an exclusive cell, or a wholly local cell.
        0x11 | 0x13 | 0x34 => {
            let cell = match inst {
                0x11 => f.local(SHARED_CELL, LocalKind::Param(0)),
                0x34 => {
                    let exclusive = f.local(EXCL_CELL, LocalKind::Param(0));
                    let place = f.project(exclusive, Proj::Deref, CELL);
                    f.borrow_shared(place, SHARED_CELL)
                }
                _ => {
                    let place = f.local(CELL, LocalKind::Temp(0));
                    f.borrow_shared(place, SHARED_CELL)
                }
            };
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            f.call(0x10, &[Operand::Copy(cell), one], (4, 16));
        }
        0x12 => {
            let cell = f.local(SHARED_CELL, LocalKind::Param(0));
            f.call(0x11, &[Operand::Copy(cell)], (0, 8));
        }
        0x14 => {
            let a = f.local(WORD, LocalKind::Param(0));
            let b = f.local(WORD, LocalKind::Param(1));
            f.assign(
                ret,
                Value::Binary { op: BinOp::Add, lhs: Operand::Copy(a), rhs: Operand::Copy(b) },
                (0, 5),
            );
        }
        0x15 | 0x16 | 0x1b => {
            let (ty, key) = if inst == 0x16 { (SHARED_WORD, 0x21) } else { (SHARED_ATOMIC, 0x20) };
            let ptr = f.local(ty, LocalKind::Temp(0));
            let addr = f.constant(ty, ConstKind::StaticAddr(item(key)));
            f.assign(ptr, Value::Use(addr), (0, 1));
            if inst == 0x16 {
                let value = f.project(ptr, Proj::Deref, WORD);
                f.stmt(StmtKind::LoadPlace { dest: ret, place: value }, (2, 3));
            } else if inst == 0x1b {
                f.call(0x1a, &[], (2, 6));
            }
        }
        0x17 => {
            let size = f.constant(WORD, ConstKind::Scalar { bits: 8 });
            f.call(0x50, &[size, size], (0, 9));
        }
        0x18 => f.call(0x19, &[], (0, 3)),
        0x19 => f.call(0x18, &[], (0, 3)),
        0x1a => f.call(0x1b, &[], (0, 4)),
        0x30 => {
            let env = f.local(SHARED_CAPTURING, LocalKind::Param(0));
            let closure = f.project(env, Proj::Deref, CAPTURING);
            let field = f.project(closure, Proj::Field(0), SHARED_CELL);
            let cell = f.local(SHARED_CELL, LocalKind::Temp(0));
            f.assign(cell, Value::Use(Operand::Copy(field)), (0, 1));
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            f.call(0x10, &[Operand::Copy(cell), one], (2, 10));
        }
        0x31 => {
            f.local(SHARED_NONCAPTURING, LocalKind::Param(0));
            let seven = f.constant(WORD, ConstKind::Scalar { bits: 7 });
            f.assign(ret, Value::Use(seven), (0, 1));
        }
        0x32 | 0x33 | 0x82 | 0x90 => {
            let (ty, owner, captures) = if inst != 0x33 {
                let cell = f.local(SHARED_CELL, LocalKind::Param(0));
                (CAPTURING, 0x30, f.operands(&[Operand::Copy(cell)]))
            } else {
                (NONCAPTURING, 0x31, Range::EMPTY)
            };
            let dest = f.local(ty, LocalKind::Temp(0));
            let callee = f.callee(owner);
            f.stmt(StmtKind::MakeClosure { dest, callee, captures, kind: ClosureKind::Fn }, (0, 4));
            if inst == 0x90 {
                let local = f.local(MEMO_FN, LocalKind::Temp(1));
                let value = f.constant(MEMO_FN, ConstKind::FnItem { item: item(0x40), args: Range::EMPTY });
                f.assign(local, Value::Use(value), (4, 5));
                let id = CalleeId(fixture_index(f.body.callees.len()));
                f.body.callees.push(Callee::Value(Operand::Copy(local)));
                let args = f.operands(&[Operand::Move(dest)]);
                f.stmt(StmtKind::TailCall { callee: id, args }, (5, 25));
            } else if inst == 0x82 {
                let id = CalleeId(fixture_index(f.body.callees.len()));
                f.body.callees.push(Callee::Value(Operand::Move(dest)));
                f.stmt(StmtKind::TailCall { callee: id, args: Range::EMPTY }, (5, 25));
            } else {
                f.call(0x40, &[Operand::Move(dest)], (5, 25));
            }
        }
        0x61 => f.call(0x60, &[], (0, 13)),
        0x62 => f.call(0x61, &[], (0, 10)),
        0x63 => {
            f.call(0x61, &[], (0, 10));
            f.call(0x50, &[], (12, 24));
        }
        // A trusted blocking operation and a barrier, each local or behind a call.
        0x64..=0x67 | 0x6a => {
            let block = if inst <= 0x65 { 0x51 } else { 0x68 };
            let barrier = if matches!(inst, 0x64 | 0x6a) { 0x60 } else { 0x61 };
            let (first, second) = if inst == 0x67 { (barrier, block) } else { (block, barrier) };
            f.call(first, &[], (0, 10));
            f.call(second, &[], (12, 24));
        }
        0x68 | 0x69 => f.call(0x51, &[], (0, 10)),
        0x70 => f.call(0x99, &[], (0, 8)),
        0x71 | 0x73 => {
            let context = f.local(SHARED_CELL, LocalKind::Param(0));
            let place = f.local(CELL, LocalKind::Param(1));
            let is_bump_alloc = inst == 0x73;
            f.stmt(
                StmtKind::DropWith {
                    place,
                    ctx: f.body.places[context.index()].local,
                    is_bump_alloc,
                    needs_drop: !is_bump_alloc,
                    next: Block(1),
                    unwind: Unwind::Continue,
                },
                (0, 10),
            );
        }
        0x72 => {
            f.local(EXCL_CELL, LocalKind::Param(0));
            let ctx = f.local(SHARED_CELL, LocalKind::Param(1));
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            f.call(0x10, &[Operand::Copy(ctx), one], (0, 10));
        }
        0x74 => {
            let zero = f.constant(WORD, ConstKind::Scalar { bits: 0 });
            f.body.cases.push(SwitchCase { value: 0, target: Block(1) });
            let cases = Range { start: 0, end: 1 };
            f.stmt(StmtKind::SwitchInt { on: zero, cases, otherwise: Block(0) }, (0, 10));
        }
        0x75 => {
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            let dest = f.local(WORD, LocalKind::Temp(0));
            let kind = SuspendKind::Do { operand: one, dest };
            f.stmt(StmtKind::Suspend { kind, resume: Block(1), drop: Block(2) }, (0, 10));
            f.stmt(StmtKind::Return, (0, 0));
            f.stmt(StmtKind::Cancelled, (0, 0));
        }
        0x76 | 0x77 => {
            let input = f.local(BOOL, LocalKind::Param(0));
            let cond = f.local(BOOL, LocalKind::Temp(0));
            let value = if inst == 0x76 {
                f.constant(BOOL, ConstKind::Scalar { bits: 1 })
            } else {
                Operand::Copy(input)
            };
            f.assign(cond, Value::Use(value), (0, 1));
            f.stmt(StmtKind::Assert {
                cond: Operand::Copy(cond),
                expected: true,
                kind: AssertKind::User,
                msg: Range::EMPTY,
                next: Block(1),
                unwind: Unwind::Unreachable,
            }, (1, 2));
            f.stmt(StmtKind::DropPlace {
                place: cond,
                next: Block(2),
                unwind: Unwind::Unreachable,
            }, (2, 3));
        }
        0x78 | 0x79 => {
            // Both comparisons are true, but comparing the encodings gives false.
            let (op, a, b): (BinOp, u128, u128) = if inst == 0x78 {
                (BinOp::Eq, 0, 0x8000_0000) // 0.0 == -0.0
            } else {
                (BinOp::Ne, 0x7fc0_0000, 0x7fc0_0000) // NaN != NaN
            };
            let lhs = f.constant(FLOAT, ConstKind::Scalar { bits: a });
            let rhs = f.constant(FLOAT, ConstKind::Scalar { bits: b });
            let cond = f.local(BOOL, LocalKind::Temp(0));
            f.assign(cond, Value::Binary { op, lhs, rhs }, (0, 1));
            f.body.cases.push(SwitchCase { value: 1, target: Block(1) });
            let cases = Range { start: 0, end: 1 };
            f.stmt(
                StmtKind::SwitchInt { on: Operand::Copy(cond), cases, otherwise: Block(2) },
                (1, 2),
            );
            f.call(0x50, &[], (2, 3));
        }
        0x7a => {
            let mut params = guard(blaze_own::cap::Vec::new(), alloc);
            for j in 0..SUB_ROOTS {
                params.push(f.local(SHARED_WORD, LocalKind::Param(j)));
            }
            // Whole facts in reverse parameter order, then an Exact reborrow of the same roots.
            let input = f.local(SHARED_WORD, LocalKind::Temp(0));
            for &param in params.iter().rev() {
                f.assign(input, Value::Use(Operand::Copy(param)), (0, 1));
            }
            // Reborrow from the original input so call feedback cannot weaken the Exact facts.
            let merged = f.local(SHARED_WORD, LocalKind::Temp(2));
            f.assign(merged, Value::Use(Operand::Copy(input)), (0, 1));
            let global = f.constant(SHARED_WORD, ConstKind::StaticAddr(item(0x21)));
            f.assign(merged, Value::Use(global), (0, 1));
            let word = f.project(input, Proj::Deref, WORD);
            let reborrow = f.borrow_shared(word, SHARED_WORD);
            f.assign(merged, Value::Use(Operand::Copy(reborrow)), (1, 2));
            let first = Operand::Copy(params[0]);
            f.call(0x11, &[Operand::Copy(merged), first], (2, 3));
            // Passing the slot also flows Opaque facts back into it during settlement.
            let slot = f.borrow_shared(merged, SHARED_WORD_REF);
            f.call(0x12, &[first, Operand::Copy(slot)], (3, 4));
        }
        0x7b | 0x7c | 0x7d | 0x84 | 0x85 => {
            // The slot initially points at our own cell. Only the destructor writes
            // the shared parameter into it, either from self or from the context.
            let shared = f.local(SHARED_CELL, LocalKind::Param(0));
            let writer = if inst == 0x85 {
                // The slot address escapes through memory supplied by the caller.
                let ptr = f.local(WRITER_PTR, LocalKind::Param(1));
                f.project(ptr, Proj::Deref, WRITER)
            } else {
                f.local(WRITER, LocalKind::Temp(2))
            };
            let own = f.local(CELL, LocalKind::Temp(0));
            let slot = f.borrow_shared(own, SHARED_CELL);
            let address = f.project(writer, Proj::Field(0), SLOT_PTR);
            if inst == 0x84 {
                // Many possible targets of one field, with the observed slot last.
                for i in 0..SUB_ROOTS {
                    let other = f.local(SHARED_CELL, LocalKind::Temp(3 + i));
                    f.assign(other, Value::Use(Operand::Copy(slot)), (3, 4));
                    f.assign(address, Value::RawAddress { place: other, mutable: true }, (4, 5));
                }
            }
            f.assign(address, Value::RawAddress { place: slot, mutable: true }, (4, 5));
            let source = f.project(writer, Proj::Field(1), SHARED_CELL);
            let input = if matches!(inst, 0x7b | 0x84 | 0x85) { shared } else { slot };
            f.assign(source, Value::Use(Operand::Copy(input)), (5, 6));
            let drop = if inst == 0x7c {
                StmtKind::DropWith {
                    place: writer,
                    ctx: f.body.places[shared.index()].local,
                    is_bump_alloc: false,
                    needs_drop: true,
                    next: Block(1),
                    unwind: Unwind::Continue,
                }
            } else if inst == 0x84 {
                let ptr = f.local(WRITER_PTR, LocalKind::Temp(3 + SUB_ROOTS));
                f.assign(ptr, Value::RawAddress { place: writer, mutable: true }, (5, 6));
                let place = f.project(ptr, Proj::Deref, WRITER);
                StmtKind::DropPlace { place, next: Block(1), unwind: Unwind::Continue }
            } else {
                StmtKind::DropPlace { place: writer, next: Block(1), unwind: Unwind::Continue }
            };
            f.stmt(drop, (6, 7));
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            f.call(0x10, &[Operand::Copy(slot), one], (8, 9));
        }
        0x7e | 0x7f => {
            let this = f.local(WRITER_REF, LocalKind::Param(0));
            let writer = f.project(this, Proj::Deref, WRITER);
            let address = f.project(writer, Proj::Field(0), SLOT_PTR);
            let slot = f.project(address, Proj::Deref, SHARED_CELL);
            let input = if inst == 0x7e {
                f.project(writer, Proj::Field(1), SHARED_CELL)
            } else {
                f.local(SHARED_CELL, LocalKind::Param(1))
            };
            f.stmt(StmtKind::StorePlace { place: slot, value: Operand::Copy(input) }, (0, 1));
        }
        0x80 => {
            // Each block depends on the next in storage order. Execution visits
            // them backwards, so every read is initialized.
            let shared = f.local(SHARED_CELL, LocalKind::Param(0));
            let result = f.local(SHARED_CELL, LocalKind::Temp(0));
            f.stmt(StmtKind::Goto(Block(SUB_ROOTS + 1)), (0, 1));
            let mut dest = result;
            for i in 1..=SUB_ROOTS {
                let src = f.local(SHARED_CELL, LocalKind::Temp(i));
                f.assign(dest, Value::Use(Operand::Copy(src)), (1, 2));
                let next = if i == 1 { SUB_ROOTS + 2 } else { i - 1 };
                f.stmt(StmtKind::Goto(Block(next)), (2, 3));
                dest = src;
            }
            f.assign(dest, Value::Use(Operand::Copy(shared)), (3, 4));
            f.stmt(StmtKind::Goto(Block(SUB_ROOTS)), (4, 5));
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            f.call(0x10, &[Operand::Copy(result), one], (5, 6));
        }
        0x81 => {
            let mut inputs = guard(blaze_own::cap::Vec::new(), alloc);
            for i in 0..SUB_ROOTS {
                inputs.push(f.local(CONST_CELL_PTR, LocalKind::Param(i)));
            }
            let dest = f.local(MUT_WORD_PTR, LocalKind::Temp(0));
            for &place in inputs.iter().rev().chain(inputs.iter()) {
                let cast = Value::Cast {
                    kind: CastKind::PtrToPtr,
                    operand: Operand::Copy(place),
                    ty: MUT_WORD_PTR,
                };
                f.assign(dest, cast, (0, 1));
            }
        }
        0x86 => {
            let mut inputs = guard(blaze_own::cap::Vec::new(), alloc);
            for i in 0..SUB_ROOTS {
                inputs.push(f.local(SHARED_CELL, LocalKind::Param(i)));
            }
            let merged = f.local(SHARED_CELL, LocalKind::Temp(0));
            for &input in inputs.iter() {
                f.assign(merged, Value::Use(Operand::Copy(input)), (0, 1));
            }
            for _ in 0..SUB_ROOTS {
                f.call(0x11, &[Operand::Copy(merged)], (1, 2));
            }
        }
        0x83 | 0x87 => {
            let zero = f.constant(WORD, ConstKind::Scalar { bits: 0 });
            let cond = f.local(BOOL, LocalKind::Temp(0));
            f.assign(cond, Value::Binary { op: BinOp::Lt, lhs: zero, rhs: zero }, (0, 1));
            f.body.cases.push(SwitchCase { value: 1, target: Block(1) });
            let cases = Range { start: 0, end: 1 };
            f.stmt(
                StmtKind::SwitchInt { on: Operand::Copy(cond), cases, otherwise: Block(2) },
                (1, 2),
            );
            f.call(0x50, &[], (2, 3));
        }
        0x88 | 0x89 | 0x8a | 0x8b => {
            let cond = if inst == 0x8b {
                f.constant(BOOL, ConstKind::Scalar { bits: 1 })
            } else {
                Operand::Copy(f.local(BOOL, LocalKind::Param(0)))
            };
            f.stmt(StmtKind::Assert {
                cond,
                expected: true,
                kind: AssertKind::User,
                msg: Range::EMPTY,
                next: Block(2),
                unwind: Unwind::Cleanup(Block(1)),
            }, (1, 2));
            let (kind, term) = if inst == 0x88 {
                (BlockKind::Cleanup, StmtKind::Goto(Block(1)))
            } else if inst == 0x89 || inst == 0x8b {
                (BlockKind::Catch, StmtKind::Goto(Block(0)))
            } else {
                (BlockKind::Cleanup, StmtKind::Resume)
            };
            f.stmt(term, (2, 3));
            f.body.blocks[1].kind = kind;
        }
        0x8c | 0x8d => {
            f.stmt(StmtKind::Defer(Block(1)), (1, 2));
            f.stmt(StmtKind::Return, (2, 3));
            if inst == 0x8c {
                f.stmt(StmtKind::Goto(Block(0)), (3, 4));
            }
        }
        0x8e | 0x8f => {
            let lhs = f.constant(WORD, ConstKind::Scalar { bits: 0x8000_0000 });
            let rhs = f.constant(WORD, ConstKind::Scalar { bits: 0xffff_ffff });
            let op = if inst == 0x8e { BinOp::Div } else { BinOp::Rem };
            let result = f.local(WORD, LocalKind::Temp(0));
            f.assign(result, Value::Binary { op, lhs, rhs }, (0, 1));
            // Neither overflowing operation can prove that the default edge is dead.
            let value = if inst == 0x8e { 0x8000_0000 } else { 0 };
            f.body.cases.push(SwitchCase { value, target: Block(2) });
            let cases = Range { start: 0, end: 1 };
            f.stmt(
                StmtKind::SwitchInt { on: Operand::Copy(result), cases, otherwise: Block(1) },
                (1, 2),
            );
            f.call(0x50, &[], (2, 3));
        }
        ASCENDING | CHECKED_ASCENT | DESCENDING | HALVING | STATIONARY | SKIPPED_STEP
        | WRONG_DIRECTION | WRAPPING | CHECKED_WRAP | TWICE | ALIASED => {
            let i = f.local(WORD, LocalKind::Param(0));
            let n = f.local(WORD, LocalKind::Param(1));
            let skip = f.local(BOOL, LocalKind::Param(2));
            let (cmp, bound) = match inst {
                CHECKED_ASCENT => (BinOp::Lt, f.word(100)),
                DESCENDING => (BinOp::Gt, f.word(0)),
                HALVING => (BinOp::Ne, f.word(0)),
                WRAPPING | CHECKED_WRAP => (BinOp::Le, Operand::Copy(n)),
                _ => (BinOp::Lt, Operand::Copy(n)),
            };
            let checked = matches!(inst, CHECKED_ASCENT | CHECKED_WRAP);
            let exit = if checked || inst == SKIPPED_STEP { Block(3) } else { Block(2) };
            f.branch(i, cmp, bound, exit, Block(1));
            if inst == SKIPPED_STEP {
                f.switch(Operand::Copy(skip), Block(2), Block(0));
            }
            if inst == ALIASED {
                let ptr = f.local(MUT_WORD_PTR, LocalKind::Temp(0));
                f.assign(ptr, Value::RawAddress { place: i, mutable: true }, (2, 3));
            }
            if checked {
                let result = f.checked(i, BinOp::Add, 2);
                f.assign(i, Value::Use(result), (4, 5));
            } else if inst != STATIONARY {
                let op = match inst {
                    DESCENDING | WRONG_DIRECTION => BinOp::Sub,
                    HALVING => BinOp::Shr,
                    _ => BinOp::Add,
                };
                let rhs = f.word(if inst == WRAPPING { 2 } else { 1 });
                f.assign(i, Value::Binary { op, lhs: Operand::Copy(i), rhs }, (4, 5));
                if inst == TWICE {
                    f.assign(i, Value::Binary { op, lhs: Operand::Copy(i), rhs }, (5, 6));
                }
            }
            f.stmt(StmtKind::Goto(Block(0)), (5, 6));
        }
        TWO_LATCHES | RESET => {
            let n = f.local(WORD, LocalKind::Param(0));
            let choose = f.local(BOOL, LocalKind::Param(1));
            let positive = f.local(BOOL, LocalKind::Temp(0));
            let copy = f.local(BOOL, LocalKind::Temp(1));
            let exit = f.local(BOOL, LocalKind::Temp(2));
            let zero = f.word(0);
            f.assign(positive, Value::Binary {
                op: BinOp::Lt, lhs: zero, rhs: Operand::Copy(n),
            }, (0, 1));
            f.assign(copy, Value::Use(Operand::Copy(positive)), (1, 2));
            f.assign(exit, Value::Unary { op: UnOp::Not, operand: Operand::Copy(copy) }, (2, 3));
            f.switch(Operand::Copy(exit), Block(1), Block(4));
            f.switch(Operand::Copy(choose), Block(2), Block(3));
            for op in [BinOp::Sub, BinOp::Div] {
                let rhs = f.word(if op == BinOp::Div { 2 } else { 1 });
                f.assign(n, Value::Binary { op, lhs: Operand::Copy(n), rhs }, (3, 4));
                if inst == RESET && op == BinOp::Div {
                    f.assign(n, Value::Use(rhs), (4, 5));
                }
                f.stmt(StmtKind::Goto(Block(0)), (5, 6));
            }
        }
        MEASURED_LOOP => {
            let n = f.local(WORD, LocalKind::Param(0));
            let zero = f.word(0);
            f.branch(n, BinOp::Gt, zero, Block(2), Block(1));
            f.assign(n, Value::Use(zero), (2, 3));
            f.stmt(StmtKind::Goto(Block(0)), (3, 4));
        }
        SPIN => f.stmt(StmtKind::Goto(Block(0)), (0, 1)),
        IRREDUCIBLE => {
            let choose = f.local(BOOL, LocalKind::Param(0));
            f.switch(Operand::Copy(choose), Block(1), Block(2));
            f.stmt(StmtKind::Goto(Block(2)), (1, 2));
            f.stmt(StmtKind::Goto(Block(1)), (2, 3));
        }
        NESTED | INNER_SPIN => {
            let i = f.local(WORD, LocalKind::Param(0));
            let n = f.local(WORD, LocalKind::Param(1));
            let j = f.local(WORD, LocalKind::Temp(0));
            let one = f.word(1);
            let zero = f.word(0);
            f.branch(i, BinOp::Lt, Operand::Copy(n), Block(5), Block(1));
            f.assign(j, Value::Use(zero), (2, 3));
            f.stmt(StmtKind::Goto(Block(2)), (3, 4));
            f.branch(j, BinOp::Lt, Operand::Copy(i), Block(4), Block(3));
            if inst == NESTED {
                f.assign(j, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(j), rhs: one }, (4, 5));
            }
            f.stmt(StmtKind::Goto(Block(2)), (5, 6));
            f.assign(i, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(i), rhs: one }, (6, 7));
            f.stmt(StmtKind::Goto(Block(0)), (7, 8));
        }
        SHIFT_LOOP_31 | SHIFT_LOOP_32 | SHIFT_RECUR_31 | SHIFT_RECUR_32
        | PATTERN_LOOP_1 | PATTERN_LOOP_32 | PATTERN_RECUR_1 | PATTERN_RECUR_32 => {
            let ty = if matches!(
                inst, PATTERN_LOOP_1 | PATTERN_LOOP_32 | PATTERN_RECUR_1 | PATTERN_RECUR_32
            ) {
                f.body.tys.push(PortableTy::Pattern { base: WORD, members: Range::EMPTY })
            } else {
                WORD
            };
            let n = f.local(ty, LocalKind::Param(0));
            let zero = f.word(0);
            f.branch(n, BinOp::Gt, zero, Block(2), Block(1));
            let rhs = f.word(match inst {
                PATTERN_LOOP_1 | PATTERN_RECUR_1 => 1,
                SHIFT_LOOP_31 | SHIFT_RECUR_31 => 31,
                _ => 32,
            });
            let shifted = Value::Binary { op: BinOp::Shr, lhs: Operand::Copy(n), rhs };
            if matches!(inst, SHIFT_LOOP_31 | SHIFT_LOOP_32 | PATTERN_LOOP_1 | PATTERN_LOOP_32) {
                f.assign(n, shifted, (2, 3));
                f.stmt(StmtKind::Goto(Block(0)), (3, 4));
            } else {
                let tmp = f.local(ty, LocalKind::Temp(0));
                f.assign(tmp, shifted, (2, 3));
                f.call(inst, &[Operand::Copy(tmp)], (3, 4));
            }
        }
        SHRINK | SHRINK_TWO_WEAK | SHRINK_TWO | CHECKED_SHRINK_TWO => {
            let slice = f.body.tys.push(PortableTy::Slice(WORD));
            let shared = f.body.tys.push(PortableTy::SharedRef(slice));
            let rem = f.local(shared, LocalKind::Param(0));
            let data = f.project(rem, Proj::Deref, slice);
            let len = f.local(WORD, LocalKind::Temp(0));
            let (op, bound) = if inst == SHRINK_TWO {
                (BinOp::Ge, f.word(2))
            } else {
                (BinOp::Gt, f.word(0))
            };
            f.assign(len, Value::Len(data), (0, 1));
            let exit = if inst == CHECKED_SHRINK_TWO { Block(3) } else { Block(2) };
            f.branch(len, op, bound, exit, Block(1));
            if inst == CHECKED_SHRINK_TWO {
                let current = f.local(WORD, LocalKind::Temp(1));
                let cond = f.local(BOOL, LocalKind::Temp(2));
                let rhs = f.word(2);
                f.assign(current, Value::Len(data), (2, 3));
                f.assign(cond, Value::Binary {
                    op: BinOp::Ge, lhs: Operand::Copy(current), rhs,
                }, (3, 4));
                f.stmt(StmtKind::Assert {
                    cond: Operand::Copy(cond),
                    expected: true,
                    kind: AssertKind::Bounds,
                    msg: Range::EMPTY,
                    next: Block(2),
                    unwind: Unwind::Unreachable,
                }, (4, 5));
            }
            let to = u32::from(inst != SHRINK);
            let tail = f.project(data, Proj::Subslice { from: 1, to, from_end: true }, slice);
            f.borrow(rem, tail, BorrowKind::Shared);
            f.stmt(StmtKind::Goto(Block(0)), (4, 5));
        }
        ITERATE | RESET_ITER | NOT_NEXT | ALIASED_ITER | MUTATING_ITER_LOOP => {
            let iter = f.local(ITER, LocalKind::Param(0));
            let initial = f.local(ITER, LocalKind::Param(1));
            let shared = f.local(CONST_CELL_PTR, LocalKind::Param(2));
            let receiver = f.local(ITER_REF, LocalKind::Temp(0));
            let option = f.local(OPTION, LocalKind::Temp(1));
            let tag = f.local(WORD, LocalKind::Temp(2));
            let header = u32::from(inst == ALIASED_ITER);
            if inst == ALIASED_ITER {
                // A preheader address escapes the loop-local use checks.
                let ptr_ty = f.body.tys.push(PortableTy::RawMut(ITER));
                let ptr = f.local(ptr_ty, LocalKind::Temp(3));
                f.assign(ptr, Value::RawAddress { place: iter, mutable: true }, (0, 1));
                f.stmt(StmtKind::Goto(Block(header)), (0, 1));
            }
            f.borrow(receiver, iter, BorrowKind::Mut);
            let callee = f.callee(if inst == NOT_NEXT { NOT_NEXT } else { NEXT });
            let args = f.operands(&[Operand::Move(receiver)]);
            f.stmt(StmtKind::CallPoly {
                callee,
                witness_args: Range::EMPTY,
                using_args: Range::EMPTY,
                args,
                dest: Some(option),
                next: Some(Block(header + 1)),
                unwind: Unwind::Continue,
            }, (1, 2));
            f.assign(tag, Value::Discriminant(option), (2, 3));
            f.switch(Operand::Copy(tag), Block(header + 3), Block(header + 2));
            if inst == RESET_ITER {
                f.assign(iter, Value::Use(Operand::Copy(initial)), (4, 5));
            } else if inst == MUTATING_ITER_LOOP {
                let writable = f.local(MUT_WORD_PTR, LocalKind::Temp(3));
                f.assign(writable, Value::Cast {
                    kind: CastKind::PtrToPtr, operand: Operand::Copy(shared), ty: MUT_WORD_PTR,
                }, (4, 5));
            }
            f.stmt(StmtKind::Goto(Block(header)), (5, 6));
        }
        BARE_DOWNCAST => {
            let value = f.local(OPTION, LocalKind::Param(0));
            let variant = f.project(value, Proj::Downcast(1), OPTION);
            f.call(inst, &[Operand::Move(variant)], (0, 1));
        }
        INDIRECT_SELF => {
            let args = Range::EMPTY;
            let ty = f.body.tys.push(PortableTy::FnDef { item: item(inst), args });
            let function = f.constant(ty, ConstKind::FnItem { item: item(inst), args });
            let callee = CalleeId(fixture_index(f.body.callees.len()));
            f.body.callees.push(Callee::Value(function));
            f.stmt(StmtKind::TailCall { callee, args }, (0, 1));
        }
        SHARED_NEXT | OWNED_NEXT => {
            // The recursive link is either &Node (possibly cyclic) or Box<Node>.
            let (link, hop) = if inst == SHARED_NEXT {
                (SHARED_CELL, Proj::Deref)
            } else {
                (BOXED_CELL, Proj::DerefBox)
            };
            let node = f.local(link, LocalKind::Param(0));
            let data = f.project(node, hop, CELL);
            let has_next = f.project(data, Proj::Field(1), BOOL);
            f.switch(Operand::Copy(has_next), Block(2), Block(1));
            let next = f.project(data, Proj::Field(0), link);
            let arg = if inst == SHARED_NEXT { Operand::Copy(next) } else { Operand::Move(next) };
            f.call(inst, &[arg], (0, 1));
        }
        WHOLE_SLICE | SLICE_TAIL | RAW_TAIL | TRIM_END | ABSOLUTE_END | RAW_TWO_WEAK | RAW_TWO => {
            let slice = f.body.tys.push(PortableTy::Slice(WORD));
            let raw = matches!(inst, RAW_TAIL | RAW_TWO_WEAK | RAW_TWO);
            let pointer = f.body.tys.push(if raw {
                PortableTy::RawConst(slice)
            } else {
                PortableTy::SharedRef(slice)
            });
            let param = f.local(pointer, LocalKind::Param(0));
            let data = f.project(param, Proj::Deref, slice);
            let len = f.local(WORD, LocalKind::Temp(0));
            let (op, bound) = if inst == RAW_TWO {
                (BinOp::Ge, f.word(2))
            } else {
                (BinOp::Gt, f.word(0))
            };
            f.assign(len, Value::Len(data), (0, 1));
            f.branch(len, op, bound, Block(2), Block(1));
            let from = u32::from(inst == SLICE_TAIL || raw);
            let to = u32::from(matches!(inst, TRIM_END | ABSOLUTE_END | RAW_TWO_WEAK | RAW_TWO));
            let from_end = inst != ABSOLUTE_END;
            let part = f.project(data, Proj::Subslice { from, to, from_end }, slice);
            let arg = if raw {
                let dest = f.local(pointer, LocalKind::Temp(1));
                f.assign(dest, Value::RawAddress { place: part, mutable: false }, (2, 3));
                dest
            } else {
                f.borrow_shared(part, pointer)
            };
            f.call(inst, &[Operand::Copy(arg)], (3, 4));
        }
        COMMON_SECOND => {
            let a = f.local(WORD, LocalKind::Param(0));
            let b = f.local(WORD, LocalKind::Param(1));
            let x = f.local(WORD, LocalKind::Temp(0));
            let y = f.local(WORD, LocalKind::Temp(1));
            let zero = f.word(0);
            let one = f.word(1);
            f.branch(b, BinOp::Gt, zero, Block(5), Block(1));
            f.assign(y, Value::Binary { op: BinOp::Sub, lhs: Operand::Copy(b), rhs: one }, (2, 3));
            f.branch(a, BinOp::Gt, zero, Block(4), Block(2));
            f.assign(x, Value::Binary { op: BinOp::Sub, lhs: Operand::Copy(a), rhs: one }, (3, 4));
            f.call(inst, &[Operand::Copy(x), Operand::Copy(y)], (4, 5));
            f.stmt(StmtKind::Return, (5, 6));
            f.call(inst, &[one, Operand::Copy(y)], (6, 7));
        }
        ALTERNATING => {
            // (1, 0) -> (0, 1) -> (1, 0), despite a strict decrease on each edge.
            let a = f.local(WORD, LocalKind::Param(0));
            let b = f.local(WORD, LocalKind::Param(1));
            let x = f.local(WORD, LocalKind::Temp(0));
            let y = f.local(WORD, LocalKind::Temp(1));
            let zero = f.word(0);
            let one = f.word(1);
            f.branch(a, BinOp::Gt, zero, Block(3), Block(1));
            f.assign(x, Value::Binary { op: BinOp::Sub, lhs: Operand::Copy(a), rhs: one }, (2, 3));
            f.call(inst, &[Operand::Copy(x), one], (3, 4));
            f.stmt(StmtKind::Return, (4, 5));
            f.branch(b, BinOp::Gt, zero, Block(5), Block(4));
            f.assign(y, Value::Binary { op: BinOp::Sub, lhs: Operand::Copy(b), rhs: one }, (6, 7));
            f.call(inst, &[one, Operand::Copy(y)], (7, 8));
        }
        RECUR | INTRINSIC_SELF => f.call(inst, &[], (0, 1)),
        DECREASES | CERTIFIED_CALL | UNRANKED_CALL | UNCERTIFIED_CALL | LOCAL_LEFT | LOCAL_RIGHT
        | SHARED_LEFT | SHARED_RIGHT | MISMATCH_LEFT | MISMATCH_RIGHT => {
            // f(n) calls f(0) only for positive n. The supplied proof covers
            // this decrease, which isn't a subtraction, shift or division.
            let n = f.local(WORD, LocalKind::Param(0));
            let zero = f.word(0);
            f.branch(n, BinOp::Gt, zero, Block(2), Block(1));
            let target = match inst {
                LOCAL_LEFT => LOCAL_RIGHT,
                LOCAL_RIGHT => LOCAL_LEFT,
                SHARED_LEFT => SHARED_RIGHT,
                SHARED_RIGHT => SHARED_LEFT,
                MISMATCH_LEFT => MISMATCH_RIGHT,
                MISMATCH_RIGHT => MISMATCH_LEFT,
                direct => direct,
            };
            f.call(target, &[zero], (2, 3));
        }
        CHECKED_RECUR | TRAPPING_RECUR | UNGUARDED => {
            let n = f.local(WORD, LocalKind::Param(0));
            if inst == CHECKED_RECUR {
                let zero = f.word(0);
                f.branch(n, BinOp::Gt, zero, Block(3), Block(1));
            }
            let smaller = if inst == UNGUARDED {
                let tmp = f.local(WORD, LocalKind::Temp(0));
                let rhs = f.word(1);
                f.assign(tmp, Value::Binary { op: BinOp::Sub, lhs: Operand::Copy(n), rhs }, (1, 2));
                Operand::Copy(tmp)
            } else {
                f.checked(n, BinOp::Sub, 1)
            };
            f.call(inst, &[smaller], (4, 5));
        }
        EVEN | ODD | FIRST | SECOND => {
            let a = f.local(WORD, LocalKind::Param(0));
            let b = f.local(WORD, LocalKind::Param(1));
            let n = if inst == SECOND { b } else { a };
            let tmp = f.local(WORD, LocalKind::Temp(0));
            let zero = f.word(0);
            let rhs = f.word(1);
            f.branch(n, BinOp::Gt, zero, Block(2), Block(1));
            f.assign(tmp, Value::Binary { op: BinOp::Sub, lhs: Operand::Copy(n), rhs }, (2, 3));
            let args = if inst == SECOND { [a, tmp] } else { [tmp, b] };
            let target = match inst {
                EVEN => ODD,
                ODD => EVEN,
                FIRST => SECOND,
                _ => FIRST,
            };
            f.call(target, &args.map(Operand::Copy), (3, 4));
        }
        _ => panic!("no body k{inst:x}"),
    }
    if !matches!(inst, 0x75 | 0x82 | 0x8c | 0x90 | INDIRECT_SELF) {
        f.stmt(StmtKind::Return, (0, 0));
    }
    let Fixture { body, .. } = f;
    body.finish()
}

#[blaze::linear]
struct Fixture {
    body: AirBodyBuilder,
    block_start: u32,
}

impl Fixture {
    fn local(&mut self, ty: AirTy, kind: LocalKind) -> PlaceId using alloc: Alloc<'_> {
        let local = Local(fixture_index(self.body.locals.len()));
        let place = PlaceId(fixture_index(self.body.places.len()));
        self.body.locals.push(LocalDecl {
            ty,
            kind,
            mutable: true,
            drop_context: None,
            region_alloc: false,
        });
        self.body.places.push(Place { local, ty, parent: None, projection: None });
        place
    }

    fn project(&mut self, base: PlaceId, projection: Proj, ty: AirTy) -> PlaceId using alloc: Alloc<'_>
    {
        let place = PlaceId(fixture_index(self.body.places.len()));
        let local = self.body.places[base.index()].local;
        self.body.places.push(Place {
            local,
            ty,
            parent: Some(base),
            projection: Some(projection),
        });
        place
    }

    fn constant(&mut self, ty: AirTy, kind: ConstKind) -> Operand using alloc: Alloc<'_> {
        let id = ConstId(fixture_index(self.body.consts.len()));
        self.body.consts.push(ConstDecl { ty, kind });
        Operand::Const(id)
    }

    fn operands(&mut self, ops: &[Operand]) -> Range using alloc: Alloc<'_> {
        let start = fixture_index(self.body.operands.len());
        self.body.operands.extend_from_slice(ops);
        Range { start, end: fixture_index(self.body.operands.len()) }
    }

    fn callee(&mut self, key: u128) -> CalleeId using alloc: Alloc<'_> {
        let id = CalleeId(fixture_index(self.body.callees.len()));
        let item = item(key);
        let args = Range::EMPTY;
        let callee = if matches!(key, 0x60 | INTRINSIC_SELF) {
            Callee::Intrinsic { item, args }
        } else {
            Callee::FnItem { item, args }
        };
        self.body.callees.push(callee);
        id
    }

    fn call(&mut self, key: u128, args: &[Operand], span: (u32, u32)) using alloc: Alloc<'_>
    {
        let callee = self.callee(key);
        let args = self.operands(args);
        let next = Some(Block(fixture_index(self.body.blocks.len() + 1)));
        let dest = Some(PlaceId(0));
        let unwind = Unwind::Continue;
        let stmt = if matches!(key, 0x60 | INTRINSIC_SELF) {
            StmtKind::Intrinsic { callee, args, dest, next, unwind }
        } else {
            StmtKind::CallPoly {
                callee,
                witness_args: Range::EMPTY,
                using_args: Range::EMPTY,
                args,
                dest,
                next,
                unwind,
            }
        };
        self.stmt(stmt, span);
    }

    fn borrow_shared(&mut self, place: PlaceId, ty: AirTy) -> PlaceId using alloc: Alloc<'_> {
        let dest = self.local(ty, LocalKind::Temp(1));
        self.borrow(dest, place, BorrowKind::Shared);
        dest
    }

    fn borrow(&mut self, dest: PlaceId, place: PlaceId, kind: BorrowKind) using alloc: Alloc<'_> {
        let statement = fixture_index(self.body.statements.len());
        let loan = fixture_index(self.body.loans.len());
        let origin = self.body.origins;
        self.body.origins += 1;
        self.body.loans.push(LoanDecl { place, kind, origin, statement });
        self.stmt(StmtKind::BorrowPlace { dest, place, kind, loan }, (0, 3));
    }

    fn word(&mut self, bits: u128) -> Operand using alloc: Alloc<'_> {
        self.constant(WORD, ConstKind::Scalar { bits })
    }

    fn switch(&mut self, on: Operand, zero: Block, otherwise: Block) using alloc: Alloc<'_> {
        let start = fixture_index(self.body.cases.len());
        self.body.cases.push(SwitchCase { value: 0, target: zero });
        let cases = Range { start, end: start + 1 };
        self.stmt(StmtKind::SwitchInt { on, cases, otherwise }, (1, 2));
    }

    fn branch(&mut self, input: PlaceId, op: BinOp, rhs: Operand, no: Block, yes: Block)
    using alloc: Alloc<'_> {
        let cond = self.local(BOOL, LocalKind::Temp(fixture_index(self.body.locals.len())));
        self.assign(cond, Value::Binary { op, lhs: Operand::Copy(input), rhs }, (0, 1));
        self.switch(Operand::Copy(cond), no, yes);
    }

    fn checked(&mut self, input: PlaceId, op: BinOp, step: u128) -> Operand using alloc: Alloc<'_> {
        let fields = self.body.tys.push_list(&[WORD, BOOL]);
        let ty = self.body.tys.push(PortableTy::Tuple(fields));
        let pair = self.local(ty, LocalKind::Temp(fixture_index(self.body.locals.len())));
        let result = self.project(pair, Proj::Field(0), WORD);
        let overflow = self.project(pair, Proj::Field(1), BOOL);
        let rhs = self.word(step);
        self.assign(pair, Value::CheckedBinary { op, lhs: Operand::Copy(input), rhs }, (2, 3));
        let next = Block(fixture_index(self.body.blocks.len() + 1));
        self.stmt(StmtKind::Assert {
            cond: Operand::Copy(overflow),
            expected: false,
            kind: AssertKind::Overflow(op),
            msg: Range::EMPTY,
            next,
            unwind: Unwind::Unreachable,
        }, (3, 4));
        Operand::Copy(result)
    }

    fn assign(&mut self, dest: PlaceId, value: Value, span: (u32, u32)) using alloc: Alloc<'_>
    {
        self.stmt(StmtKind::Assign { dest, value }, span);
    }

    fn stmt(&mut self, kind: StmtKind, (lo, hi): (u32, u32)) using alloc: Alloc<'_>
    {
        self.body.statements.push(Statement { kind, span: Span { lo, hi } });
        if kind.is_terminator() {
            let end = fixture_index(self.body.statements.len());
            self.body.blocks.push(BlockDecl {
                stmts: Range { start: self.block_start, end },
                kind: BlockKind::Normal,
            });
            self.block_start = end;
        }
    }
}

struct Facts<'a> {
    body: AirBodyView<'a>,
    width: Option<u32>,
    inst: u128,
}

impl EffectFacts for Facts<'_> {
    type Inst = u128;
    type Need = u128;
    type Error = Infallible;

    fn is_finite_iterator(&self, ty: AirTy) -> bool {
        ty == ITER
    }

    fn is_iterator_next(&self, callee: Callee) -> bool {
        matches!(callee, Callee::FnItem { item: id, .. } if id == item(NEXT))
    }

    fn has_termination_measure(&self) -> bool {
        matches!(self.inst, DECREASES | MEASURED_LOOP | LOCAL_LEFT | LOCAL_RIGHT
            | SHARED_LEFT | SHARED_RIGHT | INDIRECT_SELF | INTRINSIC_SELF)
    }

    fn shared_termination_measure(&self) -> Option<u8> {
        match self.inst {
            CERTIFIED_CALL | UNCERTIFIED_CALL | SHARED_LEFT | SHARED_RIGHT | MISMATCH_LEFT => Some(1),
            MISMATCH_RIGHT => Some(2),
            _ => None,
        }
    }

    fn is_terminating_call(&self, callee: Callee) -> bool {
        let Callee::FnItem { item: id, .. } = callee else { return false };
        matches!(
            self.body.refs.get(id.index()).map(|entry| entry.fingerprint().0),
            Some(CERTIFIED_CALL | UNRANKED_CALL | ALTERNATING | SHARED_LEFT | SHARED_RIGHT
                | MISMATCH_LEFT | MISMATCH_RIGHT)
        )
    }

    fn int_width(&self, ty: AirTy) -> Option<(bool, u32)> {
        let portable = self.body.tys.get(ty)?;
        let word = ty == WORD || matches!(portable, PortableTy::Pattern { base: WORD, .. });
        self.width.filter(|_| word).map(|width| (portable == PortableTy::I32, width))
    }

    fn shape(&self, ty: AirTy) -> Result<Answer<Shape, u128>, Infallible> {
        if ty == BOXED_CELL {
            return Ok(Answer::Have(Shape::Boxed { pointee: CELL }));
        }
        let Some(ty) = self.body.tys.get(ty) else { panic!("missing fixture type {ty:?}") };
        Ok(Answer::Have(match ty {
            PortableTy::Unit | PortableTy::U32 | PortableTy::I32 => Shape::Scalar,
            PortableTy::SharedRef(pointee) => Shape::Ref { mutable: false, pointee },
            PortableTy::MutRef(pointee) => Shape::Ref { mutable: true, pointee },
            PortableTy::RawConst(pointee) => Shape::Ptr { mutable: false, pointee },
            PortableTy::RawMut(pointee) => Shape::Ptr { mutable: true, pointee },
            PortableTy::Bool | PortableTy::Char | PortableTy::Never | PortableTy::I8
            | PortableTy::I16 | PortableTy::I64 | PortableTy::I128
            | PortableTy::Isize | PortableTy::U8 | PortableTy::U16 | PortableTy::U64
            | PortableTy::U128 | PortableTy::Usize | PortableTy::BitInt { .. }
            | PortableTy::F16 | PortableTy::F32 | PortableTy::F64 | PortableTy::F128
            | PortableTy::Str | PortableTy::OutRef(_) | PortableTy::Slice(_)
            | PortableTy::Array(..) | PortableTy::ArrayGeneric(..) | PortableTy::Tuple(_)
            | PortableTy::Adt { .. } | PortableTy::FnDef { .. } | PortableTy::FnPtr { .. }
            | PortableTy::Closure { .. } | PortableTy::Coroutine { .. } | PortableTy::Future { .. }
            | PortableTy::DynTrait(_) | PortableTy::Param(_) | PortableTy::ConstParam(_)
            | PortableTy::ConstValue { .. } | PortableTy::Opaque { .. } | PortableTy::Alias { .. }
            | PortableTy::ExTrait { .. } | PortableTy::ExProjection { .. } | PortableTy::ExAuto(_)
            | PortableTy::Foreign(_) | PortableTy::Record { .. } | PortableTy::Union(_)
            | PortableTy::Pattern { .. } | PortableTy::Capability(_) | PortableTy::Secret(_) => Shape::Other,
        }))
    }

    fn static_kind(&self, item: ItemId) -> Result<Answer<StaticKind, u128>, Infallible> {
        Ok(Answer::Have(match self.body.refs[item.index()].fingerprint().0 {
            0x20 => StaticKind::Interior,
            0x21 => StaticKind::Frozen,
            k => panic!("no static k{k:x}"),
        }))
    }

    fn callee(&self, callee: Callee) -> Result<Answer<Target<u128>, u128>, Infallible> {
        let item = match callee {
            Callee::FnItem { item, .. }
            | Callee::Method { item, .. }
            | Callee::Intrinsic { item, .. } => item,
            Callee::Value(_) | Callee::WitnessMethod { .. } => {
                panic!("unexpected fixture callee {callee:?}")
            }
        };
        Ok(Answer::Have(match self.body.refs[item.index()].fingerprint().0 {
            NEXT | NOT_NEXT => Target::Row { row: EffectSet::PURE, from: RowFrom::Trusted },
            0x40 => Target::Row { row: EffectSet::ALLOC, from: RowFrom::Trusted },
            0x50 => Target::Row { row: EffectSet::ALLOC, from: RowFrom::Foreign },
            0x51 => Target::Row { row: EffectSet::BLOCK, from: RowFrom::Foreign },
            0x60 => {
                let Some(row) = crate::facts::intrinsic_effect_row("gpu_barrier") else {
                    panic!("missing gpu_barrier row");
                };
                Target::Row { row, from: RowFrom::Intrinsic }
            }
            0x99 => Target::Unseen(Unseen::Foreign),
            key => Target::Body(key),
        }))
    }

    fn callable(&self, ty: AirTy) -> Result<Answer<Target<u128>, u128>, Infallible> {
        let Some(ty) = self.body.tys.get(ty) else { panic!("missing fixture type {ty:?}") };
        let target = if let PortableTy::Closure { item, .. } = ty {
            Target::Body(self.body.refs[item.index()].fingerprint().0)
        } else if let PortableTy::FnDef { item, args } = ty {
            return self.callee(Callee::FnItem { item, args });
        } else {
            Target::Unseen(Unseen::FnPtr)
        };
        Ok(Answer::Have(target))
    }

    fn drop_glue(
        &self,
        ty: AirTy,
        style: DropStyle,
    ) -> Result<Answer<Option<Target<u128>>, u128>, Infallible> {
        let target = match (ty, style) {
            (WRITER, DropStyle::Ordinary) => Some(Target::Body(0x7e)),
            (WRITER, DropStyle::Contextual { context: SHARED_CELL, .. }) => Some(Target::Body(0x7f)),
            (
                CELL,
                DropStyle::Contextual {
                    context: SHARED_CELL,
                    is_bump_alloc: false,
                    needs_drop: true,
                },
            ) => Some(Target::Body(0x72)),
            (
                CELL,
                DropStyle::Contextual {
                    context: SHARED_CELL,
                    is_bump_alloc: true,
                    needs_drop: false,
                },
            )
            | (_, DropStyle::Ordinary) => None,
            (_, DropStyle::Contextual { .. }) => panic!("unexpected fixture drop of {ty:?} with {style:?}"),
        };
        Ok(Answer::Have(target))
    }

    fn bound(
        &self,
        callee: Callee,
        arg: u32,
    ) -> Result<Answer<Option<EffectSet>, u128>, Infallible> {
        Ok(Answer::Have(match (callee, arg) {
            (Callee::FnItem { item, .. }, 0)
                if self.body.refs[item.index()].fingerprint().0 == 0x40 =>
            {
                Some(EffectSet::PURE_BOUND)
            }
            (Callee::FnItem { .. } | Callee::Value(_) | Callee::WitnessMethod { .. }
            | Callee::Method { .. } | Callee::Intrinsic { .. }, _) => None,
        }))
    }
}

/// Builds and scans each verified AIR body the solver asks for.
struct Src<'w> {
    world: &'w World,
}

impl<'w> Source for Src<'w> {
    type Inst = u128;
    type Need = u128;
    type Error = ScanError<Infallible>;

    fn ask(
        &mut self,
        inst: u128,
    ) -> Result<Answer<Known<u128>, u128>, ScanError<Infallible>> using alloc: Alloc<'_> {
        if self.world.pending.contains(&inst) {
            return Ok(Answer::Need(inst));
        }
        let body = guard(fixture(inst), alloc);
        let verified =
            body.verify().unwrap_or_else(|e| panic!("k{inst:x} AIR verification failed: {e:?}"));
        let facts = Facts {
            body: verified.view(),
            width: match inst {
                SHIFT_LOOP_31 | SHIFT_LOOP_32 => None,
                SHIFT_RECUR_31 | SHIFT_RECUR_32 | PATTERN_LOOP_1 | PATTERN_LOOP_32
                | PATTERN_RECUR_1 | PATTERN_RECUR_32 => Some(64),
                _ => (inst >= ASCENDING).then_some(32),
            },
            inst,
        };
        Ok(match scan(verified, &facts)? {
            Answer::Have(mut s) => {
                if matches!(inst, 0x64..=0x67 | 0x69 | 0x6a) {
                    s.trusted = EffectSet::BLOCK;
                }
                Answer::Have(Known::Scan(s))
            }
            Answer::Need(n) => Answer::Need(n),
        })
    }
}

fn solved(world: &World, roots: &[u128]) -> Solver<u128> using alloc: Alloc<'_> {
    let mut solver = guard(Solver::new(), alloc);
    let mut src = Src { world };
    for &root in roots {
        match solver.solve(root, &mut src) {
            Ok(Answer::Have(())) => {}
            Ok(Answer::Need(n)) => panic!("needs k{n:x}"),
            Err(e) => panic!("{e:?}"),
        }
    }
    LinearGuard::dismiss(solver)
}

fn judged(root: u128) -> Judged<u128> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[root]), alloc);
        match solver.summary(root) {
            Some(s) => judge(s),
            None => panic!("k{root:x} not settled"),
        }
    }
}

fn pure(root: u128) -> Result<(), crate::check::Violation<u128>> {
    check_declared(&judged(root), Declared::Bound(EffectSet::PURE_BOUND))
}

#[test]
fn substitutions_join_in_argument_and_root_order() {
    use crate::{Mode, Root, Sub};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let body = guard(fixture(0x7a), alloc);
        let Ok(verified) = body.verify() else { panic!("expected substitution fixture") };
        let facts = Facts { body: verified.view(), width: None, inst: 0x7a };
        let Ok(Answer::Have(result)) = scan(verified, &facts) else {
            panic!("expected a completed substitution scan");
        };
        let result = guard(result, alloc);
        let [direct, indirect] = result.calls.as_slice() else { panic!("expected two calls") };
        let Some(direct) = result.subs_of(direct) else { panic!("invalid direct range") };
        let Some(indirect) = result.subs_of(indirect) else { panic!("invalid indirect range") };
        let mut direct = direct.iter().copied();
        let mut indirect = indirect.iter().copied();
        let first = Sub { arg: 0, root: Root::Param(0), floor: Mode::Excl };
        assert_eq!(indirect.next(), Some(first));
        let params = (0..SUB_ROOTS).map(Root::Param);
        for root in params.chain(core::iter::once(Root::Global)) {
            // Only the direct Opaque facts take the shared hop of the slot's value.
            assert_eq!(direct.next(), Some(Sub { arg: 0, root, floor: Mode::Shared }));
            assert_eq!(indirect.next(), Some(Sub { arg: 1, root, floor: Mode::Excl }));
        }
        assert_eq!(direct.next(), Some(Sub { arg: 1, ..first }));
        assert_eq!(direct.next(), None);
        assert_eq!(indirect.next(), None);
    }
}

#[test]
fn assert_folding_keeps_the_definition_of_a_temp_dropped_at_scope_exit() {
    assert!(!judged(0x76).row.contains(EffectSet::PANIC));
    assert!(judged(0x77).row.contains(EffectSet::PANIC));
}

#[test]
fn unsigned_loops_prove_progress_on_every_latch() {
    for body in [ASCENDING, DESCENDING, HALVING, CHECKED_ASCENT, TWO_LATCHES, MEASURED_LOOP] {
        assert_eq!(judged(body).row, EffectSet::PURE, "k{body:x}");
    }
    // Overflow exits the loop by panicking. It cannot wrap around to the header.
    assert_eq!(judged(CHECKED_WRAP).row, EffectSet::PANIC);
    for body in [
        STATIONARY, SKIPPED_STEP, WRONG_DIRECTION, WRAPPING, TWICE, ALIASED, SPIN, IRREDUCIBLE, RESET,
    ] {
        assert_eq!(judged(body).row, EffectSet::DIVERGE, "k{body:x}");
    }
}

#[test]
fn bounded_outer_loop_requires_a_terminating_inner_loop() {
    assert_eq!(judged(NESTED).row, EffectSet::PURE);
    assert_eq!(judged(INNER_SPIN).row, EffectSet::DIVERGE);
}

#[test]
fn usize_shift_must_decrease_even_on_32_bit_targets() {
    assert_eq!(judged(SHIFT_LOOP_31).row, EffectSet::PURE);
    assert_eq!(judged(SHIFT_LOOP_32).row, EffectSet::DIVERGE);
    assert_eq!(judged(SHIFT_RECUR_31).row, EffectSet::PURE);
    assert_eq!(judged(SHIFT_RECUR_32).row, EffectSet::DIVERGE);
}

#[test]
fn pattern_usize_shifts_use_portable_width_even_with_64_bit_facts() {
    assert_eq!(judged(PATTERN_LOOP_1).row, EffectSet::PURE);
    assert_eq!(judged(PATTERN_LOOP_32).row, EffectSet::DIVERGE);
    assert_eq!(judged(PATTERN_RECUR_1).row, EffectSet::PURE);
    assert_eq!(judged(PATTERN_RECUR_32).row, EffectSet::DIVERGE);
}

#[test]
fn slice_guard_must_cover_the_sum_of_both_trims() {
    assert_eq!(judged(SHRINK_TWO_WEAK).row, EffectSet::DIVERGE);
    assert_eq!(judged(SHRINK_TWO).row, EffectSet::PURE);
    assert_eq!(judged(CHECKED_SHRINK_TWO).row, EffectSet::PANIC);
    assert_eq!(judged(RAW_TWO_WEAK).row, EffectSet::DIVERGE);
    assert_eq!(judged(RAW_TWO).row, EffectSet::PURE);
}

#[test]
fn subslice_and_finite_iterator_loops_consume_the_remainder() {
    assert_eq!(judged(SHRINK).row, EffectSet::PURE);
    assert_eq!(judged(ITERATE).row, EffectSet::PURE);
    assert_eq!(judged(RESET_ITER).row, EffectSet::DIVERGE);
    assert_eq!(judged(ALIASED_ITER).row, EffectSet::DIVERGE);
    let row = judged(MUTATING_ITER_LOOP).row;
    assert!(row.contains(EffectSet::STATE));
    assert!(row.contains(EffectSet::DIVERGE));
    assert_eq!(judged(NOT_NEXT).row, EffectSet::DIVERGE);
}

#[test]
fn recursive_edges_require_a_verified_or_strictly_smaller_argument() {
    for body in [CHECKED_RECUR, DECREASES, CERTIFIED_CALL] {
        assert_eq!(judged(body).row, EffectSet::PURE, "k{body:x}");
    }
    assert_eq!(judged(TRAPPING_RECUR).row, EffectSet::PANIC);
    assert_eq!(judged(UNGUARDED).row, EffectSet::DIVERGE);
    assert_eq!(judged(RECUR).row, EffectSet::DIVERGE);
    assert_eq!(judged(INDIRECT_SELF).row, EffectSet::DIVERGE);
    assert_eq!(judged(INTRINSIC_SELF).row, EffectSet::DIVERGE);
    assert_eq!(judged(UNRANKED_CALL).row, EffectSet::DIVERGE);
    assert_eq!(judged(UNCERTIFIED_CALL).row, EffectSet::DIVERGE);
}

#[test]
fn downcasting_the_same_value_does_not_prove_descent() {
    assert_eq!(judged(BARE_DOWNCAST).row, EffectSet::DIVERGE);
}

#[test]
fn recursion_requires_owned_descent_or_a_strict_subslice() {
    assert_eq!(judged(SHARED_NEXT).row, EffectSet::DIVERGE);
    assert_eq!(judged(OWNED_NEXT).row, EffectSet::PURE);
    assert_eq!(judged(WHOLE_SLICE).row, EffectSet::DIVERGE);
    assert_eq!(judged(SLICE_TAIL).row, EffectSet::PURE);
    assert_eq!(judged(RAW_TAIL).row, EffectSet::PURE);
    assert_eq!(judged(TRIM_END).row, EffectSet::PURE);
    // s[..1] is the entire input when the slice has length one.
    assert_eq!(judged(ABSOLUTE_END).row, EffectSet::DIVERGE);
}

#[test]
fn self_calls_need_a_common_decreasing_parameter() {
    use crate::RecursionMeasure::StrictlySmallerParams;

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut src = Src { world: &WORLD };
        for (inst, mask) in [(ALTERNATING, 0b01), (COMMON_SECOND, 0b11)] {
            let Ok(Answer::Have(known)) = src.ask(inst) else { panic!("expected a body") };
            let known = guard(known, alloc);
            let Known::Scan(scan) = &*known else { panic!("expected a scan") };
            let [first, second] = scan.calls.as_slice() else { panic!("expected two branches") };
            assert_eq!(first.measure, StrictlySmallerParams(mask));
            assert_eq!(second.measure, StrictlySmallerParams(0b10));
        }
    }
    assert_eq!(judged(ALTERNATING).row, EffectSet::DIVERGE);
    assert_eq!(judged(COMMON_SECOND).row, EffectSet::PURE);
}

#[test]
fn mutual_calls_require_a_shared_termination_proof() {
    for body in [LOCAL_LEFT, LOCAL_RIGHT, MISMATCH_LEFT, MISMATCH_RIGHT] {
        assert_eq!(judged(body).row, EffectSet::DIVERGE, "k{body:x}");
    }
    for body in [SHARED_LEFT, SHARED_RIGHT] {
        assert_eq!(judged(body).row, EffectSet::PURE, "k{body:x}");
    }
}

#[test]
fn both_mutual_calls_must_decrease_the_same_parameter() {
    assert_eq!(judged(EVEN).row, EffectSet::PURE);
    assert_eq!(judged(ODD).row, EffectSet::PURE);
    assert_eq!(judged(FIRST).row, EffectSet::DIVERGE);
    assert_eq!(judged(SECOND).row, EffectSet::DIVERGE);
}

#[test]
fn float_comparisons_keep_reachable_allocation_effects() {
    assert!(judged(0x78).row.contains(EffectSet::ALLOC));
    assert!(judged(0x79).row.contains(EffectSet::ALLOC));
}

/// The bodies a refusal's chain walks for `word` (index into `EffectSet::WORDS`).
fn assert_chain(root: u128, word: usize, expected: &[u128]) {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[root]), alloc);
        let Some(s) = solver.summary(root) else { panic!("not settled") };
        let j = judge(s);
        let Some(first) = j.witness[word] else { panic!("k{root:x} has no word {word}") };
        let steps = guard(chain(root, first, word, |i| solver.summary(i)), alloc);
        assert!(steps.iter().map(|s| s.body).eq(expected.iter().copied()));
    }
}

const STATE: usize = 4;

// ---- accepted ----

#[test]
fn a_pure_fn_is_pure() {
    assert_eq!(judged(0x14).row, EffectSet::PURE);
    assert_eq!(pure(0x14), Ok(()));
}

#[test]
fn an_allocating_fn_declared_expect_alloc() {
    let j = judged(0x17);
    assert_eq!(j.row, EffectSet::ALLOC);
    assert_eq!(check_declared(&j, Declared::Exact(EffectSet::ALLOC)), Ok(()));
    // The rejected control: the same body declared `expect()`.
    let v = check_declared(&j, Declared::Exact(EffectSet::PURE)).unwrap_err();
    assert_eq!(v.error, EffectError::UndeclaredEffects { missing: EffectSet::ALLOC });
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Row(RowFrom::Foreign)));
    // And a word declared that no site has is stale.
    let stale =
        check_declared(&j, Declared::Exact(EffectSet::ALLOC.union(EffectSet::PANIC))).unwrap_err();
    assert_eq!(stale.error, EffectError::UnfulfilledEffects { extra: EffectSet::PANIC });
}

#[test]
fn own_cell_and_exclusive_cell_are_not_state() {
    assert_eq!(pure(0x13), Ok(()));
    assert_eq!(pure(0x34), Ok(()));
}

#[test]
fn a_frozen_static_is_not_state() {
    assert_eq!(pure(0x16), Ok(()));
}

#[test]
fn a_no_capture_closure_passes_a_pure_bound() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x31, 0x33]), alloc);
        let Some(caller) = solver.summary(0x33) else { panic!("not settled") };
        assert_eq!(caller.row, EffectSet::ALLOC);
        let bad = check_bound_args(solver.bound_args(0x33), |i| solver.summary(i))
            .unwrap_or_else(|i| panic!("k{i:x} unsolved"));
        let bad = guard(bad, alloc);
        assert!(bad.is_empty());
    }
}

// ---- rejected ----

#[test]
fn a_pure_fn_writing_a_cell() {
    let v = pure(0x11).unwrap_err();
    assert_eq!(v.word, EffectSet::STATE);
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Call { callee: 0x10, via: Some(0) }));
    assert_chain(0x11, STATE, &[0x11, 0x10]);
}

#[test]
fn a_pure_fn_writing_a_cell_two_levels_down() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        assert!(pure(0x12).is_err());
        assert_chain(0x12, STATE, &[0x12, 0x11, 0x10]);
        let solver = guard(solved(&WORLD, &[0x12]), alloc);
        let Some(leaf) = solver.summary(0x10) else { panic!("not settled") };
        let Some(via) = leaf.via.first() else { panic!("k10 has no via") };
        assert_eq!(via.witness.cause, Cause::Op(Op::SharedToMut));
    }
}

#[test]
fn a_pure_fn_reading_a_static_atomic() {
    let v = pure(0x15).unwrap_err();
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Op(Op::InteriorStatic(Fingerprint(0x20)))));
}

#[test]
fn function_item_local_keeps_the_pure_callback_bound() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x30, 0x90]), alloc);
        let Ok(bad) = check_bound_args(solver.bound_args(0x90), |i| solver.summary(i)) else {
            panic!("callback was not settled");
        };
        let bad = guard(bad, alloc);
        assert_eq!(bad.len(), 1);
        assert_eq!(bad.first().map(|v| v.extra), Some(EffectSet::STATE));
    }
}

#[test]
fn a_closure_capturing_a_cell_fails_a_pure_bound() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x30, 0x32]), alloc);
        let bad = check_bound_args(solver.bound_args(0x32), |i| solver.summary(i))
            .unwrap_or_else(|i| panic!("k{i:x} unsolved"));
        let bad = guard(bad, alloc);
        assert_eq!(bad.len(), 1);
        assert_eq!(bad[0].extra, EffectSet::STATE);
        assert_eq!(bad[0].arg.value, Target::Body(0x30));
        assert_eq!(bad[0].witness.map(|w| w.cause), Some(Cause::Call { callee: 0x10, via: Some(0) }));
    }
}

#[test]
fn unwind_diverges_only_for_a_cleanup_loop_or_catch_retry() {
    let looping = EffectSet::PANIC.union(EffectSet::DIVERGE);
    assert_eq!(judged(0x88).row, looping);
    assert_eq!(judged(0x89).row, looping);
    assert_eq!(judged(0x8a).row, EffectSet::PANIC);
    assert_eq!(judged(0x8b).row, EffectSet::PURE);
}

#[test]
fn mutual_recursion_one_impure_rejects_both() {
    // The pure pair: recursion is `diverge`, which `pure` allows.
    for k in [0x18, 0x19] {
        let j = judged(k);
        assert_eq!(j.row, EffectSet::DIVERGE, "k{k:x}");
        assert_eq!(check_declared(&j, Declared::Bound(EffectSet::PURE_BOUND)), Ok(()));
    }
    for k in [0x1a, 0x1b] {
        let v = pure(k).unwrap_err();
        assert_eq!(v.word, EffectSet::STATE, "k{k:x}");
    }
    assert_chain(0x1a, STATE, &[0x1a, 0x1b]);
}

// ---- needs ----

#[test]
fn a_missing_callee_is_a_need_then_resumes() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // The dependency can arrive after the initial solve.
        let waiting = World { pending: &[0x11] };
        let mut solver = guard(Solver::new(), alloc);
        let got = solver.solve(0x12, &mut Src { world: &waiting });
        assert!(matches!(got, Ok(Answer::Need(0x11))));
        assert!(solver.summary(0x12).is_none());
        // Made: the same solver resumes on top of what it kept.
        let got = solver.solve(0x12, &mut Src { world: &WORLD });
        assert!(matches!(got, Ok(Answer::Have(()))));
        let Some(s) = solver.summary(0x12) else { panic!("not settled") };
        assert!(judge(s).row.contains(EffectSet::STATE));
    }
}

#[test]
fn destructor_alias_writes_reach_later_shared_mutations() {
    for root in [0x7b, 0x7c, 0x84, 0x85] {
        assert_eq!(pure(root).unwrap_err().word, EffectSet::STATE);
        assert_chain(root, STATE, &[root, 0x10]);
    }
    assert_eq!(pure(0x7d), Ok(()));
}

#[test]
fn repeated_shared_casts_emit_one_via_per_parameter_in_parameter_order() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x81]), alloc);
        let Some(summary) = solver.summary(0x81) else { panic!("expected settled shared casts") };
        assert!(summary.via.iter().map(|v| v.param).eq(0..SUB_ROOTS));
    }
}

#[test]
fn reverse_order_alias_chain_reaches_the_only_mutation() {
    assert_chain(0x80, STATE, &[0x80, 0x10]);
}

#[test]
fn contextual_drop_passes_the_contexts_reach_to_the_destructor() {
    let v = pure(0x71).unwrap_err();
    assert_eq!(v.word, EffectSet::STATE);
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Call { callee: 0x72, via: Some(1) }));
    assert_chain(0x71, STATE, &[0x71, 0x72, 0x10]);
    assert_eq!(pure(0x73), Ok(()));
}

#[test]
fn an_unselected_back_edge_does_not_diverge() {
    assert_eq!(judged(0x74).row, EffectSet::PURE);
}

#[test]
fn deferred_cleanup_can_close_a_cycle() {
    assert_eq!(judged(0x8c).row, EffectSet::DIVERGE);
    assert_eq!(judged(0x8d).row, EffectSet::PURE);
}

#[test]
fn a_do_suspension_contributes_suspend() {
    let j = judged(0x75);
    assert_eq!(j.row, EffectSet::SUSPEND);
    assert!(j.witness.iter().flatten().any(|w| w.cause == Cause::Op(Op::Suspend)));
}

#[test]
fn convergent_propagates_up_call_graph_and_device_forbids_host_alloc() {
    // Leaf and caller both acquire DEVICE | CONVERGENT from `gpu_barrier`.
    let dev_conv = EffectSet::DEVICE.union(EffectSet::CONVERGENT);
    let j_leaf = judged(0x61);
    assert_eq!(j_leaf.row, dev_conv);
    assert_eq!(check_declared(&j_leaf, Declared::Exact(dev_conv)), Ok(()));

    let j_caller = judged(0x62);
    assert_eq!(j_caller.row, dev_conv);
    assert_eq!(check_declared(&j_caller, Declared::Exact(dev_conv)), Ok(()));
    // Caller declaring only `expect(device)` fails because `convergent` propagated up.
    let missing_conv = check_declared(&j_caller, Declared::Exact(EffectSet::DEVICE)).unwrap_err();
    assert_eq!(missing_conv.word, EffectSet::CONVERGENT);
    assert_chain(0x62, 7, &[0x62, 0x61]);

    // Neither an exact declaration nor a device bound permits a host allocation.
    let j_bad = judged(0x63);
    assert!(j_bad.row.contains(EffectSet::DEVICE));
    assert!(j_bad.row.contains(EffectSet::ALLOC));
    for declared in [Declared::Exact(dev_conv), Declared::Bound(dev_conv)] {
        let Err(v) = check_declared(&j_bad, declared) else { panic!("device allocation accepted") };
        assert_eq!(v.word, EffectSet::ALLOC);
        assert_eq!(
            v.suggested_fix_for_declared(declared, j_bad.row, crate::EffectEdition::LegacyRust),
            crate::RowFixAction::ForbidHostInDevice(EffectSet::ALLOC),
        );
    }
}

#[test]
fn device_keeps_trusted_block_and_its_original_witness() {
    use crate::Witness;

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x64, 0x65, 0x66, 0x67, 0x69, 0x6a]), alloc);
        let Some(index) = EffectSet::BLOCK.first() else { panic!("empty block effect") };
        let Some(host) = solver.summary(0x69) else { panic!("missing host summary") };
        assert_eq!(host.row, EffectSet::PURE);
        assert_eq!(host.witness.get(index), Some(&None));
        let local = Cause::Row(RowFrom::Foreign);
        let call = Cause::Call { callee: 0x68, via: None };
        let first = Span { lo: 0, hi: 10 };
        let second = Span { lo: 12, hi: 24 };
        for (root, at, cause) in [
            (0x64, first, local),
            (0x65, first, local),
            (0x66, first, call),
            (0x67, second, call),
            (0x6a, first, call),
        ] {
            let Some(summary) = solver.summary(root) else { panic!("missing device summary") };
            assert!(summary.row.contains(EffectSet::DEVICE.union(EffectSet::BLOCK)));
            assert_eq!(summary.witness.get(index), Some(&Some(Witness { at, cause })));
        }
    }
}

#[test]
fn host_unseen_and_bound_marks_do_not_inject_device_effect() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // Host bound marks (`noalloc`, `nopanic`, `nonblocking`) start from `HOST_ALL`, never `DEVICE`.
        let Some(noalloc_nopanic) = Declared::from_marks(false, true, true, false) else {
            panic!("expected bound");
        };
        assert_eq!(
            noalloc_nopanic,
            Declared::Bound(
                EffectSet::HOST_ALL.difference(EffectSet::ALLOC).difference(EffectSet::PANIC)
            )
        );
        let Declared::Bound(b) = noalloc_nopanic else { unreachable!() };
        assert!(!b.contains(EffectSet::DEVICE));
        assert!(!b.contains(EffectSet::CONVERGENT));

        // A body calling an unseen foreign function acquires `HOST_ALL` (NOT `DEVICE`), so a host
        // function declaring `nonblocking` fails ONLY on `block`, never on spurious `device_violations`.
        let mut solver = guard(Solver::new(), alloc);
        assert!(matches!(solver.solve(0x70, &mut Src { world: &WORLD }), Ok(Answer::Have(()))));
        let Some(summary) = solver.summary(0x70) else { panic!("missing host summary") };
        let j = judge(summary);
        assert_eq!(j.row, EffectSet::HOST_ALL);
        assert!(!j.row.contains(EffectSet::DEVICE));

        // Host `nonblocking` bound: only `block` is missing (NOT `alloc`/`suspend`).
        let Some(nonblocking) = Declared::from_marks(false, false, false, true) else {
            panic!("expected nonblocking");
        };
        let v_host = check_declared(&j, nonblocking).unwrap_err();
        assert_eq!(v_host.error, EffectError::UndeclaredEffects { missing: EffectSet::BLOCK });

        // Calling a trusted `noalloc`+`nopanic` host function (`bound = HOST_ALL - {ALLOC, PANIC}`)
        // from another `noalloc`+`nopanic` host function passes cleanly.
        let trusted_host: Judged<u128> = Judged { row: b, witness: [None; crate::EFFECT_BITS] };
        assert_eq!(check_declared(&trusted_host, noalloc_nopanic), Ok(()));

        // Device code calling an unseen host function is STILL refused by `device_violations`.
        let v_dev = check_declared(&j, Declared::Exact(EffectSet::DEVICE)).unwrap_err();
        assert_eq!(
            v_dev.error,
            EffectError::UndeclaredEffects { missing: EffectSet::DEVICE_FORBIDDEN }
        );
    }
}

#[test]
fn windows_foreign_effects_preserve_capabilities_and_callback_boundaries() {
    use crate::{EffectSet, foreign_effect_row};

    let state = EffectSet::STATE;
    let blocking = state.union(EffectSet::BLOCK);
    let fs = blocking.union(EffectSet::FS);
    let net = blocking.union(EffectSet::NET);
    for (symbol, row) in [
        ("GetLastError", state),
        ("WSAGetLastError", state),
        ("QueryPerformanceCounter", state),
        ("WakeByAddressSingle", state),
        ("VirtualAlloc", state),
        ("WaitOnAddress", blocking),
        ("AcquireSRWLockExclusive", blocking),
        ("CreateIoCompletionPort", blocking),
        ("RtlAddFunctionTable", blocking),
        ("WHvMapGpaRange", blocking),
        ("WHvRunVirtualProcessor", blocking.union(EffectSet::DIVERGE)),
        ("ExitProcess", blocking.union(EffectSet::DIVERGE)),
        ("NtCreateFile", fs),
        ("NtFlushBuffersFileEx", fs),
        ("CreateFileW", fs),
        ("CreateAppContainerProfile", fs),
        ("WSASocketW", net),
        ("ReadFile", fs.union(net)),
        ("WriteFile", fs.union(net)),
    ] {
        assert_eq!(foreign_effect_row(symbol), Some(row), "{symbol}");
    }

    // An optional callback or alertable wait cannot be excluded from a symbol name.
    for symbol in [
        "ReadDirectoryChangesW",
        "GetQueuedCompletionStatusEx",
        "RegisterWaitForSingleObject",
        "WSARecv",
        "LoadLibraryW",
        "LoadLibraryExW",
        "FreeLibrary",
        "createfilew",
        "kernel32.dll!CreateFileW",
        "WHvUnknown",
        "NtCreateFileExtra",
    ] {
        assert_eq!(foreign_effect_row(symbol), None, "{symbol}");
    }
}

#[test]
fn foreign_and_core_arch_effect_tables_are_honest() {
    use crate::{EffectSet, core_arch_intrinsic_effect_row, foreign_effect_row};

    // Pure C memory/string primitives.
    assert_eq!(foreign_effect_row("memcmp"), Some(EffectSet::PURE));
    assert_eq!(foreign_effect_row("memcpy"), Some(EffectSet::PURE));
    assert_eq!(foreign_effect_row("strlen"), Some(EffectSet::PURE));

    // Non-blocking, non-allocating OS queries have STATE only (no ALLOC/PANIC/BLOCK).
    for sym in [
        "pthread_self",
        "pthread_threadid_np",
        "pthread_get_stackaddr_np",
        "pthread_get_stacksize_np",
        "pthread_attr_getstack",
        "pthread_attr_destroy",
        "clock_gettime",
        "mach_absolute_time",
        "mach_timebase_info",
        "getpid",
        "__error",
        "__errno_location",
    ] {
        let Some(row) = foreign_effect_row(sym) else {
            panic!("missing known non-blocking OS query {sym}");
        };
        assert_eq!(row, EffectSet::STATE, "{sym}");
        assert!(!row.contains(EffectSet::ALLOC), "{sym}");
        assert!(!row.contains(EffectSet::PANIC), "{sym}");
        assert!(!row.contains(EffectSet::BLOCK), "{sym}");
    }

    // Blocking syscalls honestly include BLOCK (and never falsely claim nonblocking).
    for sym in [
        "read",
        "write",
        "openat",
        "close",
        "poll",
        "kevent",
        "nanosleep",
        "waitpid",
        "pthread_mutex_lock",
    ] {
        let Some(row) = foreign_effect_row(sym) else { panic!("missing known blocking syscall {sym}") };
        assert!(row.contains(EffectSet::BLOCK), "{sym} must include BLOCK");
        assert!(row.contains(EffectSet::STATE), "{sym} must include STATE");
        assert!(!row.contains(EffectSet::ALLOC), "{sym} does not allocate");
        assert!(!row.contains(EffectSet::PANIC), "{sym} does not panic");
    }

    // Allocating C calls honestly include ALLOC.
    for sym in [
        "malloc",
        "calloc",
        "realloc",
        "free",
        "setenv",
        "realpath",
        "dlopen",
        "posix_spawnattr_init",
    ] {
        let Some(row) = foreign_effect_row(sym) else { panic!("missing known allocating C call {sym}") };
        assert!(row.contains(EffectSet::ALLOC), "{sym} must include ALLOC");
    }

    // Unknown or arbitrary-callback foreign symbols stay None (Unseen::Foreign).
    assert_eq!(foreign_effect_row("pthread_create"), None);
    assert_eq!(foreign_effect_row("dl_iterate_phdr"), None);
    assert_eq!(foreign_effect_row("some_unknown_c_symbol"), None);

    // Pure core_arch CRC32 / LLVM intrinsics.
    assert_eq!(core_arch_intrinsic_effect_row("___crc32cd"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("___crc32cb"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("crc32_64_64"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("llvm.aarch64.crc32cx"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("llvm.x86.sse42.crc32.64.64"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("__isb"), Some(EffectSet::STATE));
    assert_eq!(core_arch_intrinsic_effect_row("unknown_llvm_intrinsic"), None);
}

#[test]
fn foreign_rows_include_blocking_and_each_reachable_host_domain() {
    use crate::{core_arch_intrinsic_effect_row, foreign_effect_row};

    let block = EffectSet::BLOCK.union(EffectSet::STATE);
    let fs = block.union(EffectSet::FS);
    let net = block.union(EffectSet::NET);
    for (name, required) in [
        ("stat", fs),
        ("openat", fs),
        ("realpath", fs.union(EffectSet::ALLOC)),
        ("pthread_getattr_np", fs.union(EffectSet::ALLOC)),
        ("socket", net),
        ("connect", net),
        ("recv", net),
        ("recvmsg", fs.union(net)),
        ("sysctl", fs.union(net)),
        ("sysctlbyname", fs.union(net)),
        ("pthread_sigmask", EffectSet::HOST_ALL),
        ("sigprocmask", EffectSet::HOST_ALL),
        ("read", fs.union(net)),
        ("write", fs.union(net)),
        ("ioctl", fs.union(net)),
        ("poll", fs.union(net)),
        ("close", fs.union(net)),
        ("getrandom", block),
        ("dlopen", EffectSet::HOST_ALL),
        ("exit", EffectSet::HOST_ALL),
    ] {
        let Some(row) = foreign_effect_row(name) else { panic!("missing known host call {name}") };
        assert!(row.contains(required), "{name} underreports {required:?}");
    }
    for name in ["__wfi", "__wfe"] {
        assert_eq!(core_arch_intrinsic_effect_row(name), Some(block));
    }
    let unseen = judged(0x70);
    for (i, &(_, bit)) in EffectSet::WORDS.iter().enumerate() {
        if bit != EffectSet::DEVICE && bit != EffectSet::CONVERGENT {
            assert!(unseen.row.contains(bit));
            assert_eq!(unseen.witness[i].map(|w| w.cause), Some(Cause::Unseen(Unseen::Foreign)));
        }
    }
}

#[test]
fn unseen_summary_keeps_sparse_witness_indices() {
    let alloc = blaze_own::testing::heap().alloc();
    for row in [EffectSet::PURE, EffectSet::INTRINSIC_MASK, EffectSet::CAPABILITY_MASK, EffectSet::HOST_ALL] {
        let summary = guard(crate::Summary::<u128>::unseen(row, Unseen::NoBody), alloc);
        assert_eq!(summary.row, row);
        for (_, bit) in EffectSet::WORDS {
            let site = bit.first().and_then(|i| summary.witness.get(i)).copied().flatten();
            assert_eq!(site.map(|w| w.cause), row.contains(bit).then_some(Cause::Unseen(Unseen::NoBody)));
        }
    }
}

#[test]
fn pure_signature_rejects_open_or_intersected_effects_in_either_order() {
    use crate::{ItemRow, MarkError, MarksReader};

    for pure_first in [true, false] {
        for open in [true, false] {
            let mut reader = MarksReader::new();
            if pure_first {
                reader.read_sig_pure();
            }
            if open {
                reader.read_sig_effect_row(EffectSet::PURE, true);
            } else {
                reader.read_sig_effect_row(EffectSet::NET, false);
                reader.read_sig_effect_row(EffectSet::FS, false);
            }
            if !pure_first {
                reader.read_sig_pure();
            }
            assert_eq!(reader.finish(), ItemRow::Malformed(MarkError::PureWithEffects));
        }
    }
}

#[cfg(feature = "cap")]
#[test]
fn pure_and_nested_policy_limits_never_widen() {
    use blaze_cap::{CapabilityPolicy, ResourceLimits};
    use crate::EffectCapBridge;

    let heap = blaze_own::testing::heap();
    blaze_own::BrandedAlloc::scope(heap.alloc(), |alloc| {
        let pure = ResourceLimits::pure_dependency();
        for limits in [
            ResourceLimits { max_memory_bytes: 0, max_fuel: 0, max_open_fds: 0 },
            ResourceLimits { max_memory_bytes: 1, max_fuel: u64::MAX, max_open_fds: 1 },
            ResourceLimits { max_memory_bytes: u64::MAX, max_fuel: 1, max_open_fds: 0 },
            pure,
            ResourceLimits::unlimited(),
        ] {
            let mut parent = CapabilityPolicy::remote_run_default();
            parent.limits = limits;
            let Ok(child) = EffectCapBridge::attenuate_policy(EffectSet::PURE, &parent, alloc) else {
                panic!("attenuating pure policy");
            };
            assert_eq!(child.limits.max_memory_bytes, limits.max_memory_bytes.min(pure.max_memory_bytes));
            assert_eq!(child.limits.max_fuel, limits.max_fuel.min(pure.max_fuel));
            assert_eq!(child.limits.max_open_fds, 0);
            for row in [EffectSet::PURE, EffectSet::HOST_ALL] {
                let Ok(nested) = EffectCapBridge::attenuate_policy(row, &child, alloc) else {
                    panic!("attenuating nested policy");
                };
                assert!(nested.limits == child.limits);
                assert!(!nested.allow_stdio && !nested.allow_monotonic_clock);
                nested.free(alloc);
            }
            child.free(alloc);
            parent.free(alloc);
        }
    });
}

#[test]
fn recorded_summary_keeps_the_first_strongest_witness_per_parameter() {
    use blaze_own::cap::Vec;
    use crate::{Mode, Summary, Via, Witness};

    struct Recorded;
    impl Source for Recorded {
        type Inst = u32;
        type Need = u32;
        type Error = Infallible;

        fn ask(&mut self, _: u32) -> Result<Answer<Known<u32>, u32>, Infallible>
        using alloc: Alloc<'_> {
            let via = |param, mode, lo| Via {
                param,
                mode,
                witness: Witness { at: Span { lo, hi: lo + 1 }, cause: Cause::Op(Op::SharedToMut) },
            };
            Ok(Answer::Have(Known::Summary(Summary {
                row: EffectSet::PURE,
                witness: [None; crate::EFFECT_BITS],
                via: Vec::from_slice(&[
                    via(1, Mode::Excl, 2),
                    via(0, Mode::Shared, 7),
                    via(0, Mode::Excl, 1),
                    via(0, Mode::Shared, 4),
                ]),
                hops: Vec::from_slice(&[None, None]),
            })))
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut solver = guard(Solver::new(), alloc);
        assert!(matches!(solver.solve(0, &mut Recorded), Ok(Answer::Have(()))));
        let Some(summary) = solver.summary(0) else { panic!("expected recorded summary") };
        assert!(summary.via.iter().map(|v| (v.param, v.witness.at.lo)).eq([(0, 4), (1, 2)]));
        assert!(judge(summary).row.contains(EffectSet::STATE));
        assert!(solver.bound_args(0).is_empty());
    }
}

/// A ring of calls with one primitive at body zero. Each call rotates the
/// parameters so a wide self-call gains one new via per propagation step.
struct Ring {
    bodies: u32,
    width: u32,
    subs_end: u32,
    asks: u32,
}

impl Source for Ring {
    type Inst = u32;
    type Need = u32;
    type Error = Infallible;

    fn ask(
        &mut self,
        inst: u32,
    ) -> Result<Answer<Known<u32>, u32>, Infallible> using alloc: Alloc<'_> {
        use blaze_own::cap::Vec;
        use crate::{Call, Mode, Root, Scan, Sub, Via, Witness};

        self.asks += 1;
        let at = Span { lo: 0, hi: 1 };
        let mut via = Vec::new();
        if inst == 0 {
            let witness = Witness { at, cause: Cause::Op(Op::SharedToMut) };
            via.push(Via { param: 0, mode: Mode::Shared, witness });
        }
        let mut subs = Vec::new();
        let mut hops = Vec::new();
        for arg in (0..self.width).rev() {
            hops.push(Some(Mode::Shared));
            let root = Root::Param((arg + 1) % self.width);
            subs.push(Sub { arg, root, floor: Mode::Excl });
        }
        assert!(inst < self.bodies);
        let target = if inst == 0 { self.bodies - 1 } else { inst - 1 };
        let call = Call {
            at,
            target,
            allocator: false,
            measure: crate::RecursionMeasure::None,
            subs_start: 0,
            subs_end: self.subs_end,
        };
        Ok(Answer::Have(Known::Scan(Scan {
            row: EffectSet::PURE,
            witness: [None; crate::EFFECT_BITS],
            via,
            hops,
            calls: Vec::from_slice(&[call]),
            subs,
            bound_args: Vec::new(),
            trusted: EffectSet::PURE,
        })))
    }
}

#[test]
fn recursive_summaries_propagate_across_long_cycles_and_wide_substitutions() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for (bodies, width) in [(2048, 1), (1, 2048)] {
            let mut source = Ring { bodies, width, subs_end: width, asks: 0 };
            let mut solver = guard(Solver::new(), alloc);
            assert!(matches!(solver.solve(0, &mut source), Ok(Answer::Have(()))));
            assert_eq!(source.asks, bodies);
            for i in 0..bodies {
                let Some(summary) = solver.summary(i) else { panic!("expected settled ring member") };
                assert_eq!(usize::try_from(width), Ok(summary.via.len()));
                assert!(judge(summary).row.contains(EffectSet::STATE.union(EffectSet::DIVERGE)));
            }
            if bodies > 1 {
                let start = bodies - 1;
                let Some(summary) = solver.summary(start) else { panic!("missing ring start") };
                let Some(first) = judge(summary).witness[STATE] else { panic!("missing state witness") };
                let steps = guard(chain(start, first, STATE, |i| solver.summary(i)), alloc);
                assert!(steps.iter().map(|s| s.body).eq((0..bodies).rev()));
            }
        }
    }
}

#[test]
fn overlapping_substitutions_cannot_hide_a_missing_root() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut source = Ring { bodies: 1, width: 2, subs_end: 1, asks: 0 };
        let Ok(Answer::Have(known)) = source.ask(0) else { panic!("expected a completed ring scan") };
        let mut known = guard(known, alloc);
        let scan = match &mut *known {
            Known::Scan(scan) => scan,
            Known::Summary(_) => panic!("expected scan"),
        };
        let Some(first) = scan.calls.first_mut() else { panic!("missing self call") };
        let call = *first;
        // A full range and an empty range inside it form a valid partition.
        first.subs_end = 2;
        scan.calls.push(crate::Call { subs_start: 1, ..call });
        scan.normalize_calls();
        assert_eq!(scan.row, EffectSet::PURE);
        assert_eq!(scan.subs.len(), 2);
        for site in scan.calls.iter_mut() {
            *site = call;
        }
        scan.normalize_calls();
        assert!(scan.row.contains(EffectSet::STATE));
        assert_eq!(scan.calls.len(), 2);
        assert!(scan.subs.is_empty());
    }
}

#[test]
fn malformed_substitution_range_charges_unconditional_state() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut source = Ring { bodies: 1, width: 1, subs_end: 2, asks: 0 };
        let mut solver = guard(Solver::new(), alloc);
        assert!(matches!(solver.solve(0, &mut source), Ok(Answer::Have(()))));
        // Judging the shared parameter alone would hide a missing global charge.
        let Some(summary) = solver.summary(0) else { panic!("missing settled ring") };
        assert!(summary.row.contains(EffectSet::STATE));
    }
}

#[test]
fn dense_call_substitutions_exhaust_the_scan_budget() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // 1024 roots at each of 1024 calls exceed 128 visits per AIR row.
        let body = guard(fixture(0x86), alloc);
        let Ok(verified) = body.verify() else { panic!("expected dense call fixture") };
        let facts = Facts { body: verified.view(), width: None, inst: 0x86 };
        match scan(verified, &facts) {
            Err(error) => assert_eq!(error, ScanError::TooManySubs),
            Ok(Answer::Need(_)) => panic!("unexpected pending fixture"),
            Ok(Answer::Have(result)) => {
                let _result = guard(result, alloc);
                panic!("dense scan returned a partial summary");
            }
        }
    }
}

#[test]
fn bound_argument_refusals_release_ordering_cache_and_violations() {
    use blaze_own::testing::{TestHeap, every_failure};
    use crate::{BoundArg, BoundArgError, try_check_bound_args};

    let heap = blaze_own::testing::heap().alloc();
    with alloc = heap {
        let solver = guard(solved(&WORLD, &[0x11]), heap);
        let arg = BoundArg {
            at: Span { lo: 0, hi: 1 },
            arg: 0,
            bound: EffectSet::PURE_BOUND,
            value: Target::Body(0x11),
        };
        let events = every_failure(&TestHeap, |failing| {
            let erased = blaze_own::Erased::new(failing);
            let alloc = erased.handle();
            with alloc = alloc {
                let bad = try_check_bound_args(&[arg], |i| solver.summary(i))?;
                let bad = guard(bad, alloc);
                assert_eq!(bad.len(), 1);
                Ok::<(), BoundArgError<u128>>(())
            }
        });
        assert!(matches!(events, Ok(n) if n >= 3), "{events:?}");
    }
}

#[test]
fn repeated_bound_arguments_share_one_judgment_and_keep_each_violation() {
    use core::cell::Cell;
    use crate::BoundArg;

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x11]), alloc);
        let lookups = Cell::new(0usize);
        let mut args = guard(blaze_own::cap::Vec::new(), alloc);
        for arg in (0..SUB_ROOTS).rev() {
            args.push(BoundArg {
                at: Span { lo: arg, hi: arg + 1 },
                arg,
                bound: EffectSet::PURE_BOUND,
                value: Target::Body(0x11),
            });
        }
        let Ok(failures) = check_bound_args(&args, |inst| {
            lookups.set(lookups.get() + 1);
            solver.summary(inst)
        }) else {
            panic!("callable was not settled");
        };
        let failures = guard(failures, alloc);
        assert_eq!(lookups.get(), 1);
        assert!(failures.iter().map(|failure| failure.arg.arg).eq(0..SUB_ROOTS));
    }
}

#[test]
fn indirect_closure_calls_substitute_the_captured_shared_cell() {
    assert_chain(0x82, STATE, &[0x82, 0x30, 0x10]);
}

#[test]
fn signed_division_and_remainder_overflow_cannot_prune_effects() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for inst in [0x8e, 0x8f] {
            let body = guard(fixture(inst), alloc);
            let Ok(verified) = body.verify() else { panic!("expected signed overflow") };
            let facts = Facts { body: verified.view(), width: Some(32), inst };
            let Ok(Answer::Have(result)) = scan(verified, &facts) else {
                panic!("expected a completed overflow scan");
            };
            let result = guard(result, alloc);
            assert!(result.row.contains(EffectSet::ALLOC));
        }
    }
}

#[test]
fn unsupported_integer_widths_keep_both_switch_arms() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for inst in [0x83, 0x87] {
            let body = guard(fixture(inst), alloc);
            for width in [0, 32, 128, 129] {
                let Ok(verified) = body.verify() else { panic!("expected integer comparison") };
                let facts = Facts { body: verified.view(), width: Some(width), inst };
                let Ok(Answer::Have(result)) = scan(verified, &facts) else {
                    panic!("expected a completed comparison scan");
                };
                let result = guard(result, alloc);
                assert_eq!(result.row.contains(EffectSet::ALLOC), width == 0 || width > 128);
            }
        }
    }
}

#[test]
fn a_broad_callable_bound_cannot_authorize_device_io() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let arg = crate::BoundArg::<u32> {
            at: Span { lo: 0, hi: 1 },
            arg: 0,
            bound: EffectSet::ALL_HOST_AND_DEVICE,
            value: Target::Row {
                row: EffectSet::DEVICE.union(EffectSet::NET),
                from: RowFrom::FnPtrType,
            },
        };
        let Ok(bad) = check_bound_args(&[arg], |_| None) else { panic!("expected explicit row") };
        let bad = guard(bad, alloc);
        assert_eq!(bad.len(), 1);
        assert_eq!(bad[0].extra, EffectSet::NET);
    }
}

#[test]
fn unmarked_bodies_are_pure_by_default_only_in_blaze() {
    use crate::{EffectEdition, EditionCheckError, ItemRow, RowFixAction, check_item_for_edition};

    let blaze = EffectEdition::Blaze2026_11;
    let body = |row| Judged::<u32> { row, witness: [None; crate::EFFECT_BITS] };
    let check = |row| check_item_for_edition(&body(row), ItemRow::Unmarked, blaze);
    assert_eq!(check(EffectSet::PURE), Ok(()));
    assert_eq!(
        check_item_for_edition(&body(EffectSet::HOST_ALL), ItemRow::Unmarked, EffectEdition::LegacyRust),
        Ok(()),
    );
    for word in [EffectSet::STATE, EffectSet::PANIC, EffectSet::DIVERGE, EffectSet::SUSPEND, EffectSet::BLOCK] {
        let Err(EditionCheckError::Intrinsic(v)) = check(word) else {
            panic!("missing intrinsic violation for {word}");
        };
        assert_eq!(v.word, word);
        assert_eq!(v.suggested_fix_for_edition(blaze), RowFixAction::AddIntrinsicRow(word));
    }
    for word in [EffectSet::ALLOC, EffectSet::FS, EffectSet::NET] {
        assert_eq!(
            check(word),
            Err(EditionCheckError::MissingUsingCaps { caps: word, word, witness: None }),
        );
    }
}

#[test]
fn nopanic_preserves_the_open_device_domain() {
    use crate::{Args, EditionCheckError, EffectEdition, ItemRow, MarksReader, check_item_for_edition};

    let edition = EffectEdition::Blaze2026_11;
    let mut reader = MarksReader::for_edition(edition);
    reader.read_slash_effect_row(EffectSet::DEVICE, true);
    assert!(reader.read("blaze::nopanic", Args::None));
    let item = reader.finish();
    let ItemRow::Declared(Declared::Bound(bound)) = item else { panic!("missing device bound") };
    assert!(bound.contains(EffectSet::DEVICE.union(EffectSet::CONVERGENT)));
    assert!(!bound.contains(EffectSet::PANIC));
    let body = Judged::<u32> { row: EffectSet::FS, witness: [None; crate::EFFECT_BITS] };
    assert_eq!(
        check_item_for_edition(&body, item, edition),
        Err(EditionCheckError::HostInDevice { forbidden: EffectSet::FS, word: EffectSet::FS, witness: None }),
    );
}

#[test]
fn open_convergent_row_accepts_a_convergent_body() {
    use crate::{EffectEdition, ItemRow, MarksReader, check_item_for_edition};

    let edition = EffectEdition::Blaze2026_11;
    let mut reader = MarksReader::for_edition(edition);
    reader.read_slash_effect_row(EffectSet::CONVERGENT, true);
    let item = reader.finish();
    let bound = EffectSet::INTRINSIC_HOST_ALL.union(EffectSet::CONVERGENT);
    assert_eq!(item, ItemRow::Declared(Declared::Bound(bound)));
    let body = Judged::<u32> { row: EffectSet::CONVERGENT, witness: [None; crate::EFFECT_BITS] };
    assert_eq!(check_item_for_edition(&body, item, edition), Ok(()));
}

#[test]
fn persisted_device_conflicts_fail_even_with_a_pure_body() {
    use crate::{EffectEdition, EditionCheckError, ItemRow, MarkError, check_item_for_edition};

    let body = Judged::<u32> { row: EffectSet::PURE, witness: [None; crate::EFFECT_BITS] };
    let trusted = ItemRow::Trusted { bound: EffectSet::DEVICE, trusted: EffectSet::BLOCK };
    for bytes in [[2, 68, 0, 0, 0], [1, 68, 0, 0, 0], [4, 68, 0, 1, 0], trusted.to_bytes()] {
        let Some(item) = ItemRow::from_bytes(bytes) else { panic!("valid wire encoding rejected") };
        for edition in [EffectEdition::LegacyRust, EffectEdition::Blaze2026_11] {
            assert_eq!(item.effective_for_edition(edition), Err(MarkError::DeviceHostEffect));
            assert_eq!(
                check_item_for_edition(&body, item, edition),
                Err(EditionCheckError::MalformedMark(MarkError::DeviceHostEffect)),
            );
        }
        if let ItemRow::Declared(declared) = item {
            let Err(v) = check_declared(&body, declared) else { panic!("invalid declaration accepted") };
            assert_eq!(v.error, EffectError::UndeclaredEffects { missing: EffectSet::BLOCK });
            assert_eq!((v.word, v.witness), (EffectSet::BLOCK, None));
        }
    }
}

#[test]
fn block_bound_reports_the_undeclared_device_site() {
    use crate::{
        EditionCheckError, EffectEdition, ItemRow, RowFixAction, Violation, Witness, WitnessStepKind,
        check_item_for_edition, diagnose_edition_error, diagnose_violation_for_declared,
    };

    let word = EffectSet::DEVICE;
    let site = Witness::<u32> { at: Span { lo: 7, hi: 12 }, cause: Cause::Row(RowFrom::Foreign) };
    let mut body = Judged { row: word, witness: [None; crate::EFFECT_BITS] };
    let Some(index) = word.first() else { panic!("empty device effect") };
    let Some(slot) = body.witness.get_mut(index) else { panic!("missing device slot") };
    *slot = Some(site);
    let error = EffectError::UndeclaredEffects { missing: word };
    let violation = Violation { error, word, witness: Some(site) };
    let alloc = blaze_own::testing::heap().alloc();
    for declared in [Declared::Bound(EffectSet::BLOCK), Declared::Exact(EffectSet::BLOCK)] {
        assert_eq!(check_declared(&body, declared), Err(violation));
        for edition in [EffectEdition::LegacyRust, EffectEdition::Blaze2026_11] {
            let Err(err) = check_item_for_edition(&body, ItemRow::Declared(declared), edition)
            else { panic!("device accepted under blocking bound") };
            assert_eq!(err, EditionCheckError::DeviceBoundConflict {
                forbidden_in_bound: EffectSet::BLOCK,
                violation,
            });
            let fix = RowFixAction::ForbidHostInDevice(EffectSet::BLOCK);
            assert_eq!(err.suggested_fix(), Some(fix));
            assert_eq!(err.primary_witness(), Some((index, site)));
            with alloc = alloc {
                let Ok(Some(diag)) = diagnose_edition_error(0, err, edition, |_| None)
                else { panic!("missing edition diagnostic") };
                let diag = guard(diag, alloc);
                assert_eq!(diag.fix, fix);
                assert_eq!(diag.word, word);
                let [step] = diag.steps() else { panic!("unexpected device path") };
                assert_eq!((step.body, step.span), (0, site.at));
                assert_eq!(step.kind, WitnessStepKind::DeclaredRow(RowFrom::Foreign));
                let Ok(diag) = diagnose_violation_for_declared(0, violation, declared, body.row, edition, |_| None)
                else { panic!("missing device diagnostic") };
                let diag = guard(diag, alloc);
                assert_eq!(diag.fix, fix);
                assert_eq!(diag.word, word);
                let [step] = diag.steps() else { panic!("unexpected device path") };
                assert_eq!(step.span, site.at);
            }
        }
    }
}

#[test]
fn block_bound_conflict_points_to_device_even_when_panic_is_also_undeclared() {
    use blaze_own::cap::Vec;
    use crate::{
        EditionCheckError, EffectEdition, ItemRow, Summary, Violation, Witness, check_item_for_edition,
        diagnose_edition_error, diagnose_violation_for_declared,
    };

    let panic_site = Witness::<u32> { at: Span { lo: 1, hi: 5 }, cause: Cause::Row(RowFrom::Foreign) };
    let device_site = Witness { at: Span { lo: 7, hi: 12 }, ..panic_site };
    let row = EffectSet::PANIC.union(EffectSet::DEVICE);
    let mut body = Judged { row, witness: [None; crate::EFFECT_BITS] };
    let Some(index) = EffectSet::DEVICE.first() else { panic!("empty device effect") };
    for (word, site) in [(EffectSet::PANIC, panic_site), (EffectSet::DEVICE, device_site)] {
        let Some(slot) = word.first().and_then(|i| body.witness.get_mut(i)) else { panic!("missing witness slot") };
        *slot = Some(site);
    }
    let declared = Declared::Bound(EffectSet::BLOCK);
    let item = ItemRow::Declared(declared);
    let Err(violation) = check_declared(&body, declared) else { panic!("undeclared effects accepted") };
    assert_eq!((violation.word, violation.witness), (EffectSet::PANIC, Some(panic_site)));
    let alloc = blaze_own::testing::heap().alloc();
    let summary = guard(Summary { row, witness: body.witness, via: Vec::new(), hops: Vec::new() }, alloc);
    for edition in [EffectEdition::LegacyRust, EffectEdition::Blaze2026_11] {
        let Err(err) = check_item_for_edition(&body, item, edition)
        else { panic!("device accepted under blocking bound") };
        assert_eq!(err, EditionCheckError::DeviceBoundConflict {
            forbidden_in_bound: EffectSet::BLOCK,
            violation: Violation {
                error: EffectError::UndeclaredEffects { missing: row },
                word: EffectSet::DEVICE,
                witness: Some(device_site),
            },
        });
        assert_eq!(err.primary_witness(), Some((index, device_site)));
        with alloc = alloc {
            let Ok(diag) = diagnose_violation_for_declared(0, violation, declared, row, edition, |_| None)
            else { panic!("missing device diagnostic") };
            let diag = guard(diag, alloc);
            assert_eq!(diag.word, EffectSet::DEVICE);
            assert!(diag.steps().is_empty());

            let Ok(diag) = diagnose_violation_for_declared(
                0, violation, declared, row, edition, |_| Some(&summary),
            )
            else { panic!("missing device diagnostic with summary") };
            let diag = guard(diag, alloc);
            assert_eq!(diag.word, EffectSet::DEVICE);
            let [step] = diag.steps() else { panic!("unexpected device path") };
            assert_eq!(step.span, device_site.at);

            let Ok(Some(diag)) = diagnose_edition_error(0, err, edition, |_| None)
            else { panic!("missing edition diagnostic") };
            let diag = guard(diag, alloc);
            assert_eq!(diag.word, EffectSet::DEVICE);
            let [step] = diag.steps() else { panic!("unexpected device path") };
            assert_eq!(step.span, device_site.at);
        }
    }
}

#[test]
fn device_diagnostics_keep_host_sites_before_capability_projection() {
    use crate::{EffectEdition, EditionCheckError, ItemRow, RowFixAction, Witness, check_item_for_edition};

    let site = Witness::<u32> { at: Span { lo: 3, hi: 8 }, cause: Cause::Row(RowFrom::Foreign) };
    for word in [EffectSet::FS, EffectSet::NET, EffectSet::ALLOC, EffectSet::BLOCK, EffectSet::SUSPEND] {
        let mut body = Judged { row: word, witness: [None; crate::EFFECT_BITS] };
        let Some(index) = word.first() else { panic!("empty host effect") };
        let Some(slot) = body.witness.get_mut(index) else { panic!("missing witness slot") };
        *slot = Some(site);
        for item in [
            ItemRow::Declared(Declared::Exact(EffectSet::DEVICE)),
            ItemRow::Declared(Declared::Bound(EffectSet::DEVICE)),
            ItemRow::Trusted { bound: EffectSet::DEVICE, trusted: EffectSet::PANIC },
        ] {
            for edition in [EffectEdition::LegacyRust, EffectEdition::Blaze2026_11] {
                let Err(err) = check_item_for_edition(&body, item, edition)
                else { panic!("host effect accepted in device body") };
                assert_eq!(err, EditionCheckError::HostInDevice { forbidden: word, word, witness: Some(site) });
                assert_eq!(err.primary_witness(), Some((index, site)));
                assert_eq!(err.suggested_fix(), Some(RowFixAction::ForbidHostInDevice(word)));
            }
        }
    }
}

#[cfg(feature = "cap")]
#[test]
fn ctfe_accepts_pure_functions_with_or_without_an_arena() {
    use crate::{CapSet, check_ctfe_eligibility};

    assert_eq!(check_ctfe_eligibility(EffectSet::PURE, CapSet::NONE), Ok(()));
    assert_eq!(check_ctfe_eligibility(EffectSet::PURE, CapSet::ALLOC), Ok(()));
    assert_eq!(check_ctfe_eligibility(EffectSet::ALLOC, CapSet::NONE), Ok(()));
}

#[cfg(feature = "cap")]
#[test]
fn ctfe_combines_packed_and_explicit_capabilities() {
    use crate::{CapSet, CtfeEligibilityError, check_ctfe_eligibility};

    for (effects, caps, blocking_caps) in [
        (EffectSet::FS, CapSet::NONE, CapSet::FS),
        (EffectSet::NET, CapSet::NONE, CapSet::NET),
        (EffectSet::NET.union(EffectSet::ALLOC), CapSet::FS, CapSet::FS.union(CapSet::NET)),
    ] {
        assert_eq!(
            check_ctfe_eligibility(effects, caps),
            Err(CtfeEligibilityError { blocking_effects: EffectSet::PURE, blocking_caps }),
        );
    }
}

#[cfg(feature = "cap")]
#[test]
fn ctfe_witness_names_only_blocking_effects_and_capabilities() {
    use core::fmt::Write;
    use crate::{CapSet, CtfeEligibilityError, check_ctfe_eligibility};

    let check_text = |error: CtfeEligibilityError, expected: &str| {
        let mut witness = blaze_own::FixedString::<128>::new();
        let mut display = blaze_own::FixedString::<128>::new();
        assert_eq!(error.format_one_shot_witness(&mut witness), Ok(()));
        assert_eq!(write!(&mut display, "{error}"), Ok(()));
        assert_eq!(witness.as_str(), expected);
        assert_eq!(display.as_str(), witness.as_str());
    };
    let state = "cannot evaluate at compile time: function has / {state}";
    for (effects, caps, expected) in [
        (EffectSet::STATE, CapSet::NONE, state),
        (EffectSet::STATE, CapSet::ALLOC, state),
        (
            EffectSet::PURE,
            CapSet::FS,
            "cannot evaluate at compile time: function has using (fs)",
        ),
        (
            EffectSet::PURE,
            CapSet::ALLOC.union(CapSet::FS).union(CapSet::NET),
            "cannot evaluate at compile time: function has using (fs, net)",
        ),
        (
            EffectSet::STATE,
            CapSet::FS,
            "cannot evaluate at compile time: function has / {state} and using (fs)",
        ),
        (
            EffectSet::PANIC.union(EffectSet::STATE),
            CapSet::ALLOC.union(CapSet::FS).union(CapSet::CLOCK),
            "cannot evaluate at compile time: function has / {panic, state} and using (fs, clock)",
        ),
    ] {
        let Err(error) = check_ctfe_eligibility(effects, caps) else {
            panic!("expected CTFE refusal for {expected}");
        };
        assert_eq!(error.blocking_effects(), effects);
        assert!(error.blocking_caps() == caps.difference(CapSet::ALLOC));
        check_text(error, expected);
    }
    check_text(
        CtfeEligibilityError { blocking_effects: EffectSet::PURE, blocking_caps: CapSet::NONE },
        "cannot evaluate at compile time",
    );
}

#[test]
fn device_block_repair_removes_the_host_effect() {
    use crate::{EffectEdition, ItemRow, check_item_for_edition, diagnose_edition_error};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let edition = EffectEdition::Blaze2026_11;
        let item = ItemRow::Declared(Declared::Exact(EffectSet::DEVICE));
        let body = Judged::<u32> { row: EffectSet::BLOCK, witness: [None; crate::EFFECT_BITS] };
        let Err(err) = check_item_for_edition(&body, item, edition) else { panic!("block accepted") };
        let Ok(Some(diag)) = diagnose_edition_error(1, err, edition, |_| None) else {
            panic!("missing device diagnostic");
        };
        let diag = guard(diag, alloc);
        let mut out = blaze_own::FixedString::<128>::new();
        assert_eq!(diag.format_one_shot_fix(|_, _| Err(core::fmt::Error), &mut out), Ok(()));
        assert_eq!(out.as_str(), "remove host effect / {block} from / {device}");
    }
}

#[test]
fn legacy_device_repair_preserves_the_allocator_site() {
    use core::fmt::Write;
    use crate::{EffectEdition, RowFixAction, WitnessStepKind, diagnose_violation_for_declared};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let declared = Declared::Exact(EffectSet::DEVICE);
        let body = judged(0x17);
        let Err(v) = check_declared(&body, declared) else { panic!("device allocation accepted") };
        let Some(site) = v.witness else { panic!("missing allocator witness") };
        let Ok(diag) = diagnose_violation_for_declared(
            0x17, v, declared, body.row, EffectEdition::LegacyRust, |_| None,
        )
        else { panic!("missing device diagnostic") };
        let diag = guard(diag, alloc);
        assert_eq!(diag.fix, RowFixAction::ForbidHostInDevice(EffectSet::ALLOC));
        assert_eq!(diag.word, EffectSet::ALLOC);
        let [step] = diag.steps() else { panic!("unexpected allocator path") };
        assert_eq!(step.body, 0x17);
        assert_eq!(step.span, site.at);
        assert_eq!(step.kind, WitnessStepKind::DeclaredRow(RowFrom::Foreign));
        let mut out = blaze_own::FixedString::<128>::new();
        assert_eq!(write!(&mut out, "{}", diag.fix), Ok(()));
        assert_eq!(out.as_str(), "remove host effect / {alloc} from / {device}");
    }
}

#[test]
fn legacy_device_repair_recognizes_device_in_the_body_alone() {
    use crate::{EffectEdition, RowFixAction, diagnose_violation_for_declared};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let declared = Declared::Bound(EffectSet::PURE);
        let body = Judged::<u32> {
            row: EffectSet::DEVICE.union(EffectSet::BLOCK),
            witness: [None; crate::EFFECT_BITS],
        };
        let Err(v) = check_declared(&body, declared) else { panic!("device blocking accepted") };
        let Ok(diag) = diagnose_violation_for_declared(
            0, v, declared, body.row, EffectEdition::LegacyRust, |_| None,
        )
        else { panic!("missing device diagnostic") };
        let diag = guard(diag, alloc);
        assert_eq!(diag.fix, RowFixAction::ForbidHostInDevice(EffectSet::BLOCK));
    }
}

#[test]
fn legacy_diagnostic_preserves_the_full_row_and_allocator_site() {
    use crate::{EffectEdition, ItemRow, RowFixAction, WitnessStepKind, check_item_for_edition, diagnose_edition_error};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let edition = EffectEdition::LegacyRust;
        let item = ItemRow::Declared(Declared::Bound(EffectSet::PURE));
        let mut body = judged(0x17);
        body.row = body.row.union(EffectSet::STATE);
        let Err(err) = check_item_for_edition(&body, item, edition) else { panic!("mixed row accepted") };
        let Some((index, site)) = err.primary_witness() else { panic!("missing allocator witness") };
        assert_eq!(Some(index), EffectSet::ALLOC.first());
        let Ok(Some(diag)) = diagnose_edition_error(0x17, err, edition, |_| None) else {
            panic!("missing legacy diagnostic");
        };
        let diag = guard(diag, alloc);
        assert_eq!(diag.fix, RowFixAction::AddIntrinsicRow(EffectSet::ALLOC.union(EffectSet::STATE)));
        assert_eq!(diag.word, EffectSet::ALLOC);
        let [step] = diag.steps() else { panic!("unexpected allocator path") };
        assert_eq!(step.span, site.at);
        assert_eq!(step.kind, WitnessStepKind::DeclaredRow(RowFrom::Foreign));
    }
}

#[test]
fn intrinsic_checks_precede_using_obligations_and_respect_trust() {
    use crate::{EffectEdition, EditionCheckError, ItemRow, MarkError, RowFixAction, check_item_for_edition};

    let blaze = EffectEdition::Blaze2026_11;
    let legacy = EffectEdition::LegacyRust;
    let row = EffectSet::ALLOC.union(EffectSet::STATE);
    let body = Judged::<u32> { row, witness: [None; crate::EFFECT_BITS] };
    let check = |item, edition| check_item_for_edition(&body, item, edition);
    let Err(EditionCheckError::Intrinsic(v)) = check(ItemRow::Unmarked, blaze) else {
        panic!("mixed rows must first report the intrinsic effect");
    };
    assert_eq!(v.error, EffectError::UndeclaredEffects { missing: EffectSet::STATE });
    assert_eq!(v.suggested_fix_for_edition(blaze), RowFixAction::AddIntrinsicRow(EffectSet::STATE));
    let intrinsic = ItemRow::Declared(Declared::Exact(EffectSet::STATE));
    let Err(err) = check(intrinsic, blaze) else { panic!("missing using alloc") };
    assert_eq!(err.suggested_fix(), Some(RowFixAction::AddUsingCapabilities(EffectSet::ALLOC)));
    let exact = ItemRow::Declared(Declared::Exact(row));
    assert_eq!(check(exact, legacy), Ok(()));
    assert_eq!(
        check(exact, blaze),
        Err(EditionCheckError::MalformedMark(MarkError::CapabilityEffectInRow)),
    );
    for edition in [blaze, legacy] {
        let trusted = ItemRow::Trusted { bound: EffectSet::PURE, trusted: row };
        assert_eq!(check(trusted, edition), Ok(()));
        let bad = ItemRow::Malformed(MarkError::RepeatedWord);
        assert_eq!(check(bad, edition), Err(EditionCheckError::MalformedMark(MarkError::RepeatedWord)));
    }
}

#[test]
fn one_shot_state_fix_follows_parameter_witnesses() {
    use crate::{EffectEdition, WitnessStepKind, diagnose_violation};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x12]), alloc);
        for (root, expected) in [
            (0x11, "add / {state} — reached via Foo::bar -> Baz::cell_mut"),
            (0x12, "add / {state} — reached via outer -> Foo::bar -> Baz::cell_mut"),
        ] {
            let Some(s) = solver.summary(root) else { panic!("missing caller") };
            let mut body = judge(s);
            // The second path starts with a legacy capability. The projected repair
            // must look up the state witness through the root's parameter.
            let first = if root == 0x12 {
                body.row = body.row.union(EffectSet::ALLOC);
                EffectSet::ALLOC
            } else {
                EffectSet::STATE
            };
            let Err(v) = check_declared(&body, Declared::Bound(EffectSet::PURE)) else {
                panic!("expected a row violation");
            };
            assert_eq!(v.word, first);
            let Ok(diag) = diagnose_violation(root, v, EffectEdition::Blaze2026_11, |i| solver.summary(i))
            else { panic!("diagnostic allocation failed") };
            let diag = guard(diag, alloc);
            assert_eq!(diag.word, EffectSet::STATE);
            let [.., call, leaf] = diag.steps() else { panic!("incomplete state path") };
            assert_eq!(call.kind, WitnessStepKind::Call { callee: 0x10, via_param: Some(0) });
            assert_eq!(call.span, Span { lo: 4, hi: 16 });
            assert_eq!(leaf.kind, WitnessStepKind::Primitive(Op::SharedToMut));
            let mut out = blaze_own::FixedString::<128>::new();
            let result = diag.format_one_shot_fix(
                |i, w| match i {
                    0x12 => w.write_str("outer"),
                    0x11 => w.write_str("Foo::bar"),
                    0x10 => w.write_str("Baz::cell_mut"),
                    unknown => panic!("unexpected diagnostic body {unknown:x}"),
                },
                &mut out,
            );
            assert_eq!(result, Ok(()));
            assert_eq!(out.as_str(), expected);
        }
    }
}

#[test]
fn one_shot_using_and_stale_fixes_distinguish_absent_sites() {
    use crate::{EffectEdition, ItemRow, WitnessStepKind, check_item_for_edition, diagnose_edition_error};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let blaze = EffectEdition::Blaze2026_11;
        let mut body = judged(0x17);
        body.row = body.row.union(EffectSet::FS);
        let Err(err) = check_item_for_edition(&body, ItemRow::Unmarked, blaze) else {
            panic!("expected missing capabilities");
        };
        let Some((index, site)) = err.primary_witness() else { panic!("missing allocator site") };
        assert_eq!(Some(index), EffectSet::ALLOC.first());
        assert_eq!(site.cause, Cause::Row(RowFrom::Foreign));
        let Ok(Some(diag)) = diagnose_edition_error(0x17, err, blaze, |_| None) else {
            panic!("expected using diagnostic");
        };
        let diag = guard(diag, alloc);
        let [step] = diag.steps() else { panic!("unexpected allocator path") };
        assert_eq!(step.kind, WitnessStepKind::DeclaredRow(RowFrom::Foreign));
        let mut out = blaze_own::FixedString::<128>::new();
        assert_eq!(diag.format_one_shot_fix(|_, w| w.write_str("new"), &mut out), Ok(()));
        assert_eq!(out.as_str(), "add using alloc, fs — reached via new");

        let stale = ItemRow::Declared(Declared::Exact(EffectSet::PANIC));
        let Err(err) = check_item_for_edition(&judged(0x14), stale, blaze) else {
            panic!("expected stale row");
        };
        assert_eq!(err.primary_witness(), None);
        let Ok(Some(stale)) = diagnose_edition_error(0x14, err, blaze, |_| None) else {
            panic!("expected stale diagnostic");
        };
        let stale = guard(stale, alloc);
        assert!(stale.steps().is_empty());
        out.clear();
        assert_eq!(stale.format_one_shot_fix(|_, _| Err(core::fmt::Error), &mut out), Ok(()));
        assert_eq!(out.as_str(), "remove / {panic}");
    }
}

#[test]
fn recursive_witness_ends_at_the_cycle_edge() {
    use crate::{EffectEdition, ItemRow, WitnessStepKind, check_item_for_edition, diagnose_edition_error};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x18]), alloc);
        let Some(s) = solver.summary(0x18) else { panic!("missing recursive root") };
        let blaze = EffectEdition::Blaze2026_11;
        let Err(err) = check_item_for_edition(&judge(s), ItemRow::Unmarked, blaze)
        else { panic!("expected divergence") };
        let Ok(Some(diag)) = diagnose_edition_error(0x18, err, blaze, |i| solver.summary(i)) else {
            panic!("missing cycle diagnostic");
        };
        let diag = guard(diag, alloc);
        assert_eq!(diag.word, EffectSet::DIVERGE);
        let [step] = diag.steps() else { panic!("cycle edge must terminate the path") };
        assert_eq!(step.kind, WitnessStepKind::Cycle { callee: 0x19 });
    }
}

#[test]
fn witness_builder_releases_visited_bodies_and_steps_on_allocation_failure() {
    use blaze_own::testing::{TestHeap, every_failure};
    use crate::{EffectEdition, WitnessAllocError, diagnose_violation};

    let Err(v) = pure(0x11) else { panic!("expected state witness") };
    let events = every_failure(&TestHeap, |failing| {
        let erased = blaze_own::Erased::new(failing);
        let alloc = erased.handle();
        with alloc = alloc {
            let diag = diagnose_violation(0x11, v, EffectEdition::Blaze2026_11, |_| None)?;
            let diag = guard(diag, alloc);
            assert_eq!(diag.steps().len(), 1);
            Ok::<(), WitnessAllocError>(())
        }
    });
    assert!(matches!(events, Ok(n) if n >= 2), "{events:?}");
}
