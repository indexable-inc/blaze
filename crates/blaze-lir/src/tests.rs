//! blaze-lir's tests: the record and the text form round-trip byte for byte over generated
//! LIR (rule `persisted-state-round-trips`), the requests-only walk asks for what the full
//! build refers to, corrupted bytes are refused and never panic a reader, and the verifier
//! refuses each rule's breach.
//!
//! The generator draws a plan of plain numbers first and builds it after, so one plan builds
//! the same function into either sink.

use blaze_format::{Aligned, SpanRef};
use blaze_own::testing::TestHeap;
use blaze_ids::ContentId;
use blaze_sim::{Config, Tape};

use crate::{
    builder::{
        AsmOperand, AsmPiece, BuildError, Builder, DataReloc, DefaultSink, Facts, Full, MemAttrs,
        Param, RegKind, RequestsOnly, Sink, Variadic,
    },
    flags::{AtomicRmw, FlagClass, Flags, FloatCond, IntCond, Ordering},
    func::{
        AsmId, AsmOperandKind, Block, BlockKind, Conv, Ext, FnAttrs, Func, IntrinsicId, MemAttrsRec,
        ParamFactsRec, ParamKind, RefId, RefKind, SigId, SlotId, SlotKind, Value,
    },
    op::Op,
    parse_in, persist, print,
    ty::{Scalar, Ty},
    verify::{self, verify},
};

#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    must_ok_msg(result, "expected success")
}

#[track_caller]
pub(crate) fn must_ok_msg<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>) -> T {
    must_some_msg(value, "expected a value")
}

#[track_caller]
pub(crate) fn must_some_msg<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

#[track_caller]
pub(crate) fn must_err<T, E>(result: Result<T, E>) -> E {
    must_err_msg(result, "expected an error")
}

#[track_caller]
pub(crate) fn must_err_msg<T, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(_) => panic!("{msg}"),
    }
}

const fn must(ty: Option<Ty>) -> Ty {
    match ty {
        Some(ty) => ty,
        None => panic!("a vector LIR has"),
    }
}

const V4I32: Ty = must(Ty::vector(Scalar::I32, 4));
const V2F64: Ty = must(Ty::vector(Scalar::F64, 2));
const V16I8: Ty = must(Ty::vector(Scalar::I8, 16));

/// The types a plan's numbers pick from.
const TYS: [Ty; 13] = [
    Ty::I1,
    Ty::I8,
    Ty::I16,
    Ty::I32,
    Ty::I64,
    Ty::I128,
    Ty::F16,
    Ty::F32,
    Ty::F64,
    Ty::F128,
    Ty::PTR,
    V4I32,
    V2F64,
];

const INTS: [Ty; 7] = [Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128, V4I32, V16I8];
const SCALAR_INTS: [Ty; 5] = [Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128];
const FLOATS: [Ty; 5] = [Ty::F16, Ty::F32, Ty::F64, Ty::F128, V2F64];

#[derive(Clone, Debug)]
struct Plan {
    ptr_bits: u32,
    params: Vec<u32>,
    rets: Vec<u32>,
    blocks: Vec<BlockPlan>,
}

#[derive(Clone, Debug)]
struct BlockPlan {
    params: Vec<u32>,
    cold: bool,
    ops: Vec<Vec<u32>>,
    term: Vec<u32>,
}

fn words(tape: &Tape, n: usize, label: &'static str) -> Vec<u32> {
    tape.vec(n..=n, label, |tape| tape.int::<u32>("word"))
}

fn plan(tape: &Tape) -> Plan {
    let ptr_bits = if tape.bool("64-bit pointers") { 64 } else { 32 };
    let params = tape.vec(0..=4, "params", |tape| tape.int::<u32>("param"));
    let rets = tape.vec(0..=2, "rets", |tape| tape.int::<u32>("ret"));
    let blocks = tape.int_in(1u32..=5, "blocks");
    let blocks = (0..blocks)
        .map(|_| BlockPlan {
            params: tape.vec(0..=2, "block params", |tape| tape.int::<u32>("block param")),
            cold: tape.bool("cold"),
            ops: tape.vec(0..=10, "ops", |tape| words(tape, 4, "op")),
            term: words(tape, 4, "term"),
        })
        .collect();
    Plan { ptr_bits, params, rets, blocks }
}

fn pick<T: Copy>(of: &[T], word: u32) -> T {
    of[crate::index(word) % of.len()]
}

/// The rows every generated function may name.
struct Tables {
    callee: RefId,
    callee_sig: SigId,
    pair: RefId,
    pair_sig: SigId,
    data: RefId,
    tls: RefId,
    slot: SlotId,
    pause: IntrinsicId,
    nop: AsmId,
    mov: AsmId,
}

/// Builds a plan into a sink.
struct Gen<S: Sink<TestHeap>> {
    b: Builder<TestHeap, S>,
    pool: Vec<(Value, Ty)>,
    /// How many of `pool` are the entry block's, which dominate every block.
    entry: usize,
    t: Tables,
    blocks: Vec<Block>,
    block_params: Vec<Vec<Ty>>,
    rets: Vec<Ty>,
}

impl<S: DefaultSink<TestHeap>> Gen<S> {
    fn new(plan: &Plan) -> Gen<S> {
        let mut b = Builder::<TestHeap, S>::new_in(plan.ptr_bits, TestHeap);
        let params: Vec<Param> = plan.params.iter().map(|&w| param(pick(&TYS, w), w)).collect();
        let rets: Vec<Ty> = plan.rets.iter().map(|&w| pick(&TYS, w)).collect();
        let ret_params: Vec<Param> = rets.iter().map(|&ty| Param::of(ty)).collect();
        let sig = b.sig(Conv::C, Variadic::No, &params, &ret_params);
        b.set_signature(sig);
        b.set_attrs(FnAttrs(FnAttrs::NOUNWIND).with_inline(crate::func::Inline::Hint));
        b.set_features("+avx2,+fma");
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let pair_sig =
            b.sig(Conv::SysV64, Variadic::No, &[], &[Param::of(Ty::I64), Param::of(Ty::F64)]);
        let callee = b.reference(RefKind::Func, 7);
        let pair = b.reference(RefKind::Func, 9);
        let data = b.data(b"hello", 0, &[]);
        let ptr_bytes = plan.ptr_bits / 8;
        b.data(&[0; 16], 3, &[DataReloc { offset: 16 - ptr_bytes, target: callee, addend: -4 }]);
        let tls = b.reference(RefKind::Tls, 3);
        let slot = b.slot(16, 3, SlotKind::Named);
        let void = b.sig(Conv::C, Variadic::No, &[], &[]);
        let pause = b.intrinsic("llvm.x86.sse2.pause", void);
        let nop = b.asm_block(&[AsmPiece::Text("nop")], &[], crate::func::AsmRec::NOMEM, "");
        let mov = b.asm_block(
            &[
                AsmPiece::Text("mov "),
                AsmPiece::Operand { index: 0, modifier: None },
                AsmPiece::Text(", "),
                AsmPiece::Operand { index: 1, modifier: Some('e') },
            ],
            &[
                AsmOperand { kind: AsmOperandKind::Out, reg: "reg", reg_kind: RegKind::Class, aux: 0 },
                AsmOperand { kind: AsmOperandKind::In, reg: "rax", reg_kind: RegKind::Reg, aux: 0 },
            ],
            crate::func::AsmRec::PURE | crate::func::AsmRec::NOMEM,
            "C",
        );
        let blocks: Vec<Block> = plan
            .blocks
            .iter()
            .enumerate()
            .map(|(i, it)| {
                let kind = if i > 0 && it.cold { BlockKind::Cold } else { BlockKind::Normal };
                b.create_block(kind)
            })
            .collect();
        let block_params = plan
            .blocks
            .iter()
            .enumerate()
            .map(|(i, it)| match i {
                0 => params.iter().map(|it| Ty(it.ty.0)).collect(),
                _ => it.params.iter().map(|&w| pick(&TYS, w)).collect(),
            })
            .collect();
        Gen {
            b,
            pool: Vec::new(),
            entry: 0,
            t: Tables { callee, callee_sig, pair, pair_sig, data, tls, slot, pause, nop, mov },
            blocks,
            block_params,
            rets,
        }
    }

    fn keep(&mut self, value: Value) -> Value {
        let ty = self.b.ty(value);
        self.pool.push((value, ty));
        value
    }

    /// A value of `ty`: one made before in a block that dominates this one, or a constant.
    fn value(&mut self, ty: Ty, seed: u32) -> Value {
        let have: Vec<Value> = self.pool.iter().filter(|it| it.1 == ty).map(|it| it.0).collect();
        if !have.is_empty() && seed % 3 != 0 {
            return pick(&have, seed / 3);
        }
        let made = match ty.form() {
            crate::ty::Form::Vector => {
                let n = crate::index(ty.const_words());
                let bits = ty.bits(self.b.ptr_bits());
                let mut words = crate::guard_filled(n, seed, blaze_own::testing::heap().alloc());
                let spare = 32 * ty.const_words() - bits;
                if spare > 0 {
                    words[n - 1] &= u32::MAX >> spare;
                }
                self.b.vconst(ty, &words)
            }
            crate::ty::Form::Scalar | crate::ty::Form::Scalable | crate::ty::Form::Compound => {
                match ty.elem() {
                    Scalar::Ptr => self.b.null(),
                    Scalar::F16 | Scalar::F32 | Scalar::F64 | Scalar::F128 => {
                        self.b.fconst(ty, u128::from(seed) * 0x9e37_79b9_7f4a_7c15)
                    }
                    Scalar::I1 | Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64 | Scalar::I128 => {
                        let value = match seed % 4 {
                            0 => u128::from(seed),
                            1 => (u128::from(seed) << 40) | 0xffff,
                            2 => u128::MAX - u128::from(seed),
                            _ => u128::from(seed) << 100,
                        };
                        self.b.iconst(ty, value)
                    }
                    Scalar::None | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => self.b.uninit(ty),
                }
            }
        };
        self.keep(made)
    }

    fn flags(class: FlagClass, word: u32) -> Flags {
        Flags(class.allowed().0 & word.to_le_bytes()[0])
    }

    fn op(&mut self, w: &[u32]) {
        let (a, x, y) = (w[1], w[2], w[3]);
        if y % 7 == 0 {
            let span = SpanRef { anchor: ContentId([a.to_le_bytes()[0]; 32]), index: x % 3 };
            self.b.set_loc(Some(span));
        } else if y % 7 == 1 {
            self.b.set_loc(None);
        }
        match w[0] % 16 {
            0 => {
                let ty = pick(&INTS, a);
                let op = pick(
                    &[
                        Op::Add, Op::Sub, Op::Mul, Op::And, Op::Or, Op::Xor, Op::Shl, Op::Lshr, Op::Ashr,
                        Op::Rotl, Op::Rotr, Op::Umin, Op::Smax, Op::UaddSat, Op::SsubSat, Op::Umulhi,
                    ],
                    x,
                );
                let (l, r) = (self.value(ty, y), self.value(ty, x ^ y));
                let made = self.b.binary(op, Self::flags(op.info().flags, y >> 8), l, r);
                self.keep(made);
                if y & 1 == 0 {
                    let unary = pick(&[Op::Neg, Op::Not, Op::Clz, Op::Ctz, Op::Popcnt, Op::Bitrev], y >> 3);
                    let made = self.b.unary(unary, Self::flags(unary.info().flags, x), made);
                    self.keep(made);
                }
            }
            1 => {
                let ty = pick(&SCALAR_INTS, a);
                let op = pick(&[Op::Udiv, Op::Sdiv, Op::Urem, Op::Srem], x);
                let (l, r) = (self.value(ty, y), self.value(ty, x));
                let made = self.b.binary(op, Self::flags(op.info().flags, y), l, r);
                self.keep(made);
            }
            2 => {
                let ty = pick(&[Ty::I8, Ty::I32, Ty::I64, Ty::PTR, V4I32], a);
                let (l, r) = (self.value(ty, y), self.value(ty, x));
                let made = self.b.icmp(pick(&IntCond::ALL, x), l, r);
                self.keep(made);
            }
            3 => {
                let ty = pick(&FLOATS, a);
                let (l, r) = (self.value(ty, y), self.value(ty, x));
                let made = self.b.fcmp(pick(&FloatCond::ALL, x), l, r);
                self.keep(made);
            }
            4 => {
                let ty = pick(&TYS, a);
                let cond = self.value(Ty::I1, x);
                let (l, r) = (self.value(ty, y), self.value(ty, x ^ 5));
                let made = self.b.select(Self::flags(FlagClass::Select, y), cond, l, r);
                self.keep(made);
            }
            5 => {
                let ty = pick(&FLOATS, a);
                let op = pick(
                    &[Op::Fadd, Op::Fsub, Op::Fmul, Op::Fdiv, Op::Frem, Op::FminNum, Op::Fmaximum, Op::Fcopysign],
                    x,
                );
                let (l, r) = (self.value(ty, y), self.value(ty, x));
                let made = self.b.binary(op, Self::flags(FlagClass::Float, y >> 4), l, r);
                self.keep(made);
                let unary = pick(&[Op::Fneg, Op::Fabs, Op::Sqrt, Op::Floor, Op::Nearest, Op::Fround], y);
                let made = self.b.unary(unary, Self::flags(FlagClass::Float, x), made);
                self.keep(made);
                let made = self.b.ternary(Op::Fma, Flags::NONE, made, l, r);
                self.keep(made);
            }
            6 => {
                let ty = pick(&SCALAR_INTS, a);
                let op = pick(
                    &[
                        Op::UaddOverflow, Op::SaddOverflow, Op::UsubOverflow, Op::SsubOverflow,
                        Op::UmulOverflow, Op::SmulOverflow,
                    ],
                    x,
                );
                let (l, r) = (self.value(ty, y), self.value(ty, x));
                let pair = self.b.overflow(op, l, r);
                for k in 0..2 {
                    let made = self.b.project(pair, k);
                    self.keep(made);
                }
            }
            7 => {
                let (op, from, to) = pick(
                    &[
                        (Op::Zext, Ty::I8, Ty::I32),
                        (Op::Sext, Ty::I16, Ty::I64),
                        (Op::Trunc, Ty::I64, Ty::I8),
                        (Op::Fpext, Ty::F32, Ty::F64),
                        (Op::Fptrunc, Ty::F64, Ty::F16),
                        (Op::FptoSi, Ty::F64, Ty::I32),
                        (Op::FptoUi, Ty::F32, Ty::I64),
                        (Op::SitoFp, Ty::I32, Ty::F64),
                        (Op::UitoFp, Ty::I128, Ty::F32),
                        (Op::Bitcast, Ty::I32, Ty::F32),
                        (Op::Bitcast, V4I32, V2F64),
                        (Op::Freeze, Ty::I64, Ty::I64),
                    ],
                    a,
                );
                let v = self.value(from, y);
                let made = self.b.convert(op, Self::flags(op.info().flags, x), to, v);
                self.keep(made);
            }
            8 => {
                let slot = self.t.slot;
                if x % 4 == 0 {
                    self.b.slot_live(slot);
                }
                let base = self.b.slot_addr(slot);
                self.keep(base);
                let usize_ty = self.b.usize_ty();
                let offset = self.b.iconst(usize_ty, u128::from(y % 8));
                let p = self.b.ptr_add(Self::flags(FlagClass::PtrAdd, x), base, offset);
                self.keep(p);
                let ty = pick(&[Ty::I8, Ty::I32, Ty::I64, Ty::F64, Ty::PTR, V4I32], a);
                let attrs = if ty.elem() == Scalar::I8 {
                    mem(0, 0, 0, MemAttrsRec::NOUNDEF, Some((0, 1)))
                } else if ty.elem() == Scalar::Ptr {
                    mem(2, 0, 2, MemAttrsRec::NONNULL | MemAttrsRec::NOUNDEF, None)
                } else {
                    MemAttrs::aligned(must_ok(u8::try_from(y % 4)))
                };
                let flags = Self::flags(FlagClass::Mem, x >> 2);
                let loaded = self.b.load(ty, flags, p, must_ok(i32::try_from(y % 64)) - 8, attrs);
                self.keep(loaded);
                let stored = self.value(ty, x);
                self.b.store(flags, stored, base, 4, attrs);
                if x % 4 == 1 {
                    self.b.slot_dead(slot);
                }
                let addr = self.b.convert(Op::PtrAddr, Flags::NONE, usize_ty, p);
                self.keep(addr);
                let made = self.b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, addr);
                self.keep(made);
            }
            9 => {
                let p = self.value(Ty::PTR, y);
                let attrs = MemAttrs::aligned(3);
                let volatile = if x & 1 == 0 { Flags::NONE } else { Flags::VOLATILE };
                let load_ord = pick(&[Ordering::SeqCst, Ordering::Relaxed, Ordering::Acquire], a);
                let made = self.b.atomic_load(Ty::I64, volatile.with_ordering(load_ord), p, attrs);
                self.keep(made);
                let store_ord = pick(&[Ordering::SeqCst, Ordering::Relaxed, Ordering::Release], x);
                let v = self.value(Ty::I64, x);
                self.b.atomic_store(volatile.with_ordering(store_ord), v, p, attrs);
                let rmw_ord = pick(&Ordering::ALL, y);
                let made = self.b.atomic_rmw(pick(&AtomicRmw::ALL, a), Flags::NONE.with_ordering(rmw_ord), p, v, attrs);
                self.keep(made);
                let weak = if y & 2 == 0 { Flags::NONE } else { Flags::WEAK };
                let failure = pick(&[Ordering::SeqCst, Ordering::Relaxed, Ordering::Acquire], y);
                let flags = weak.with_ordering(pick(&Ordering::ALL, x)).with_failure(failure);
                let pair = self.b.cmpxchg(flags, p, v, made, attrs);
                let made = self.b.project(pair, 1);
                self.keep(made);
                let fence = pick(&[Ordering::SeqCst, Ordering::Acquire, Ordering::Release, Ordering::AcqRel], a);
                let scope = if x & 4 == 0 { Flags::NONE } else { Flags::SINGLE_THREAD };
                self.b.fence(scope.with_ordering(fence));
            }
            10 => {
                let arg = self.value(Ty::I64, y);
                let cold = if x & 1 == 0 { Flags::NONE } else { Flags::COLD };
                let made = self.b.call(cold, self.t.callee, self.t.callee_sig, &[arg]);
                self.keep(made);
                let pair = self.b.call(Flags::NONE, self.t.pair, self.t.pair_sig, &[]);
                let made = self.b.project(pair, x % 2);
                self.keep(made);
                let callee = self.b.func_addr(self.t.callee);
                let arg = self.value(Ty::I64, a);
                let made = self.b.call_indirect(Flags::NONE, callee, self.t.callee_sig, &[arg]);
                self.keep(made);
                let made = self.b.data_addr(self.t.data);
                self.keep(made);
                let made = self.b.tls_addr(self.t.tls);
                self.keep(made);
            }
            11 => {
                let lane = self.value(Ty::I32, y);
                let splat = self.b.convert(Op::Splat, Flags::NONE, V4I32, lane);
                self.keep(splat);
                let other = self.value(V4I32, x);
                let made = self.b.insert(other, lane, a % 4);
                self.keep(made);
                let made = self.b.extract(made, x % 4);
                self.keep(made);
                let mask = [a % 8, x % 8, y % 8, (a ^ x) % 8];
                let shuffled = self.b.shuffle(V4I32, splat, other, &mask);
                self.keep(shuffled);
                let made = self.b.convert(Op::ReduceAdd, Flags::NONE, Ty::I32, shuffled);
                self.keep(made);
                let lanes = self.b.icmp(IntCond::Slt, splat, other);
                self.keep(lanes);
                let made = self.b.convert(Op::Bitmask, Flags::NONE, Ty::I8, lanes);
                self.keep(made);
                let start = self.value(Ty::F64, y);
                let vector = self.value(V2F64, x);
                let made = self.b.reduce_ordered(Op::ReduceFadd, Self::flags(FlagClass::Float, a), start, vector);
                self.keep(made);
            }
            12 => {
                self.b.target_intrinsic(self.t.pause, &[]);
            }
            13 => {
                self.b.asm(self.t.nop, Ty::NONE, &[]);
                let input = self.value(Ty::I64, y);
                let made = self.b.asm(self.t.mov, Ty::I64, &[input]);
                self.keep(made);
            }
            14 => {
                let (dst, src) = (self.value(Ty::PTR, y), self.value(Ty::PTR, x));
                let usize_ty = self.b.usize_ty();
                let len = self.value(usize_ty, a);
                let attrs = mem(3, 2, 0, 0, None);
                let op = pick(&[Op::Memcpy, Op::Memmove], a);
                self.b.bulk(op, Self::flags(FlagClass::Bulk, x), dst, src, len, attrs);
                let byte = self.value(Ty::I8, y);
                self.b.bulk(Op::Memset, Flags::NONE, dst, byte, len, MemAttrs::aligned(0));
                let made = self.b.memcmp(dst, src, len, MemAttrs::default());
                self.keep(made);
            }
            _ => {
                let cond = self.value(Ty::I1, x);
                self.b.assume(cond);
                let ty = pick(&TYS, a);
                let v = self.value(ty, y);
                let made = self.b.unary(Op::Freeze, Flags::NONE, v);
                self.keep(made);
                let made = self.b.machine(pick(&[Op::FrameAddress, Op::ReturnAddress, Op::StackPointer], y));
                self.keep(made);
            }
        }
    }

    /// The arguments block `to` takes.
    fn args(&mut self, to: usize, seed: u32) -> Vec<Value> {
        let tys = self.block_params[to].clone();
        tys.iter().enumerate().map(|(i, &ty)| self.value(ty, seed.wrapping_add(must_ok(u32::try_from(i))))).collect()
    }

    fn ret(&mut self, seed: u32) {
        let rets = self.rets.clone();
        let values: Vec<Value> =
            rets.iter().enumerate().map(|(i, &ty)| self.value(ty, seed.wrapping_add(must_ok(u32::try_from(i))))).collect();
        self.b.ret(&values);
    }

    fn block(&mut self, plan: &Plan, i: usize) {
        let n = plan.blocks.len();
        self.b.begin(self.blocks[i]);
        self.pool.truncate(self.entry);
        let params = self.block_params[i].clone();
        for ty in params {
            let made = self.b.param(ty);
            self.keep(made);
        }
        for w in &plan.blocks[i].ops {
            self.op(w);
        }
        let term = &plan.blocks[i].term;
        // A target: any block but the entry, which has no predecessors.
        let target = |word: u32| 1 + crate::index(word) % (n - 1);
        let mut invoked = None;
        match term[0] % 6 {
            0 | 1 if n > 1 => {
                let to = target(term[1]);
                let args = self.args(to, term[2]);
                self.b.jump((self.blocks[to], &args));
            }
            2 if n > 1 => {
                let (a, b) = (target(term[1]), target(term[2]));
                let (args_a, args_b) = (self.args(a, term[3]), self.args(b, term[1]));
                let cond = self.value(Ty::I1, term[3]);
                let flags = match term[3] % 3 {
                    0 => Flags::NONE,
                    1 => Flags::EXPECT_TRUE,
                    _ => Flags::EXPECT_FALSE | Flags::UNPREDICTABLE,
                };
                self.b.br(flags, cond, (self.blocks[a], &args_a), (self.blocks[b], &args_b));
            }
            3 if n > 1 => {
                let scrutinee = self.value(pick(&SCALAR_INTS, term[1]), term[2]);
                let default = target(term[3]);
                let args = self.args(default, term[1]);
                // Distinct case values, each truncated to the scrutinee's width the same way.
                let bits = self.b.ty(scrutinee).bits(self.b.ptr_bits());
                let cases: Vec<(u128, usize, Vec<Value>)> = (0..term[2] % 4)
                    .map(|k| {
                        let to = target(term[1].wrapping_add(k));
                        (u128::from(k) * 3 + (u128::from(bits) % 2), to, self.args(to, k))
                    })
                    .collect();
                let cases: Vec<(u128, (Block, &[Value]))> =
                    cases.iter().map(|(value, to, args)| (*value, (self.blocks[*to], &args[..]))).collect();
                self.b.switch(scrutinee, (self.blocks[default], &args), &cases);
            }
            4 => {
                let arg = self.value(Ty::I64, term[1]);
                let normal = self.b.create_block(BlockKind::Normal);
                let unwind = self.b.create_block(pick(&[BlockKind::Cleanup, BlockKind::Terminate], term[2]));
                let made = self.b.invoke(Flags::NONE, self.t.callee, self.t.callee_sig, &[arg], normal, unwind);
                invoked = Some((normal, unwind, made));
            }
            _ => self.ret(term[1]),
        }
        if i == 0 {
            self.entry = self.pool.len();
        }
        if let Some((normal, unwind, made)) = invoked {
            let before = self.pool.len();
            self.b.begin(normal);
            self.keep(made);
            self.ret(term[3]);
            self.pool.truncate(before);
            self.b.begin(unwind);
            let exception = self.b.param(Ty::PTR);
            self.b.resume(exception);
        }
    }
}

fn facts(deref: u64, size: u32, range: Option<(u128, u128)>, align: u8, bits: u8) -> Facts {
    Facts { deref, size, range, align, bits }
}

fn mem(align: u8, src_align: u8, pointee_align: u8, bits: u8, range: Option<(u128, u128)>) -> MemAttrs {
    MemAttrs { align, src_align, pointee_align, bits, range }
}

fn param(ty: Ty, word: u32) -> Param {
    let mut param = Param::of(ty);
    let ptr = ty.elem() == Scalar::Ptr;
    if ptr && word % 2 == 0 {
        let bits = ParamFactsRec::NONNULL | ParamFactsRec::NOALIAS | ParamFactsRec::NOUNDEF;
        param.facts = facts(8, 0, None, 3, bits);
    } else if ptr && word % 5 == 1 {
        param.kind = ParamKind::Byval;
        param.facts = facts(0, 24, None, 3, 0);
    } else if ty.elem() == Scalar::I8 {
        param.ext = Ext::Zext;
        param.facts = facts(0, 0, Some((0, 1)), 0, ParamFactsRec::NOUNDEF);
    } else if ty.elem() == Scalar::I16 && word % 3 == 0 {
        param.ext = Ext::Sext;
    }
    param
}

fn build<S: DefaultSink<TestHeap>>(plan: &Plan) -> Builder<TestHeap, S> {
    let mut made = Gen::<S>::new(plan);
    for i in 0..plan.blocks.len() {
        made.block(plan, i);
    }
    made.b
}

fn generated(plan: &Plan) -> Func<TestHeap> {
    match build::<Full>(plan).finish_checked() {
        Ok(func) => func,
        Err(error) => panic!("the generator made LIR the builder refuses: {error}"),
    }
}

#[test]
fn a_record_reads_back_as_the_function() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let func = generated(&plan(tape));
        let view = func.view();
        let bytes = persist::to_bytes_in(&view, TestHeap);
        let aligned = Aligned::copy_from(&bytes);
        let read = must_ok_msg(persist::read(&aligned), "a record written reads");
        assert_eq!(read, view);
        assert_eq!(persist::to_bytes_in(&read, TestHeap), bytes, "a record read and written again is the same bytes");
        must_ok_msg(verify(read), "a record read is the function verified");
    });
}

#[test]
fn the_text_form_reads_back_as_the_function() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let func = generated(&plan(tape));
        let text = print(func.view());
        let parsed = match parse_in(&text, TestHeap) {
            Ok(parsed) => parsed,
            Err(error) => panic!("{error}\n{text}"),
        };
        assert_eq!(parsed.view(), func.view(), "\n{text}");
        assert_eq!(print(parsed.view()), text);
    });
}

#[test]
fn the_walk_requests_what_the_function_refers_to() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let plan = plan(tape);
        let func = generated(&plan);
        let requests = must_ok_msg(build::<RequestsOnly>(&plan).finish(), "the walk of a valid lowering").0;
        assert_eq!(requests.refs, func.refs);
        assert_eq!(requests.datas, func.datas);
        assert_eq!(requests.data_bytes, func.data_bytes);
        assert_eq!(requests.data_relocs, func.data_relocs);
        assert_eq!(requests.intrinsics, func.intrinsics);
        assert_eq!(requests.names, func.names);
        assert_eq!(requests.tys, func.tys, "the walk types every value as the build does");
        assert!(requests.ops.is_empty() && requests.extra.is_empty(), "the walk makes no instructions");
    });
}

#[test]
fn corrupted_bytes_are_refused_without_a_panic() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let func = generated(&plan(tape));
        let mut bytes = persist::to_bytes_in(&func.view(), TestHeap);
        let flips = tape.vec(1..=4, "flips", |tape| (tape.int::<u32>("flip at"), tape.int::<u8>("flip bits")));
        for (at, byte) in flips {
            let at = crate::index(at) % bytes.len();
            bytes[at] ^= byte | 1;
        }
        let aligned = Aligned::copy_from(&bytes);
        if let Ok(view) = persist::read(&aligned) {
            if verify(view).is_ok() {
                let text = print(view);
                assert_eq!(parse_in(&text, TestHeap).map(|it| print(it.view())).as_deref(), Ok(text.as_str()));
            }
        }
    });
}

#[test]
fn corrupted_columns_are_refused_without_a_panic() {
    blaze_sim::check(Config::DEFAULT, |tape| corrupted_columns_case(tape));
}

fn corrupted_columns_case(tape: &Tape) {
    let mut func = generated(&plan(tape));
    let which = tape.int_in(0u32..=4, "which column");
    let at = tape.int::<u32>("at");
    let word = tape.int::<u32>("word");
    let column: &mut [u32] = match which {
        0 => &mut func.data[..],
        1 => &mut func.extra[..],
        2 => &mut func.block_starts[..],
        3 => &mut func.attrs[..],
        _ => &mut func.locs[..],
    };
    if !column.is_empty() {
        let len = column.len();
        column[crate::index(at) % len] = word;
    }
    // A mutation can still be valid. Any accepted body must remain structurally sound.
    if let Ok(verified) = verify(func.view()) {
        must_ok_msg(verify::structure(verified.view()), "verified mutated body has valid columns");
    }
}

/// The function of the text form's example, built by hand.
fn example() -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    b.set_attrs(FnAttrs(FnAttrs::NOUNWIND));
    b.mem(mem(3, 0, 0, MemAttrsRec::NOUNDEF, None));
    let (entry, trap, done) =
        (b.create_block(BlockKind::Normal), b.create_block(BlockKind::Cold), b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let sum = b.overflow(Op::UaddOverflow, x, y);
    let (wrapped, carried) = (b.project(sum, 0), b.project(sum, 1));
    b.br(Flags::EXPECT_FALSE, carried, (trap, &[]), (done, &[wrapped]));
    b.begin(trap);
    b.trap(0);
    b.begin(done);
    let result = b.param(Ty::I64);
    b.ret(&[result]);
    must_ok_msg(b.finish_checked(), "the example is valid")
}

const EXAMPLE: &str = "\
func ptr64 sig s0 attrs [nounwind] features \"\"
type t0 = {i64, i1}
sig s0 = c (i64, i64) -> (i64)
mem m0 = align 3 src_align 0 pointee_align 0 range none noundef
block0 normal:
  v0 = param i64
  v1 = param i64
  v2 = uadd_overflow t0 v0, v1
  v3 = project i64 v2, 0
  v4 = project i1 v2, 1
  br.expect_false v4, block1(), block2(v3)
block1 cold:
  trap 0
block2 normal:
  v7 = param i64
  return (v7)
";

#[test]
fn the_example_prints_as_written_and_parses_as_built() {
    let built = example();
    assert_eq!(print(built.view()), EXAMPLE);
    let parsed = must_ok_msg(parse_in(EXAMPLE, TestHeap), "the example parses");
    assert_eq!(parsed.view(), built.view());
}

/// The rule `verify` refuses `func` by.
fn refused(func: &Func<TestHeap>) -> &'static str {
    match verify(func.view()) {
        Ok(_) => panic!("LIR that breaks a rule verified:\n{}", print(func.view())),
        Err(error) => error.rule,
    }
}

#[test]
fn naked_asm_requires_a_naked_function() {
    use crate::func::AsmRec;

    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    b.set_attrs(FnAttrs(FnAttrs::NAKED));
    let asm = b.asm_block(&[AsmPiece::Text("ret")], &[], AsmRec::NAKED | AsmRec::NORETURN, "");
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    b.asm(asm, Ty::NONE, &[]);
    b.unreachable();
    let mut func = must_ok_msg(b.finish_checked(), "naked assembly in a naked function");
    func.head.attrs &= !FnAttrs::NAKED;
    assert_eq!(refused(&func), "a `naked_asm!` block outside a naked function");
}

#[test]
fn a_use_its_value_does_not_dominate_is_refused() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let [entry, left, right, join] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let cond = b.param(Ty::I1);
    b.br(Flags::NONE, cond, (left, &[]), (right, &[]));
    b.begin(left);
    let only_left = b.iconst(Ty::I64, 1);
    b.jump((join, &[]));
    b.begin(right);
    b.jump((join, &[]));
    b.begin(join);
    b.ret(&[only_left]);
    let result = b.finish_checked();
    let Err(BuildError::Verify(error)) = result else {
        panic!("{result:?}");
    };
    assert_eq!(error.rule, "a use its value does not dominate");
}

#[test]
fn each_broken_rule_is_refused() {
    // The control: the example verifies.
    let base = example();
    must_ok_msg(verify(base.view()), "the control verifies");
    // The last instruction of an operation.
    let at = |func: &Func<TestHeap>, op: Op| must_some_msg(func.ops.iter().rposition(|&it| it == op.to_byte()), "the operation");

    let mut func = base.clone();
    let br = at(&func, Op::Br);
    func.flags[br] = Flags::EXPECT_TRUE.0 | Flags::EXPECT_FALSE.0;
    assert_eq!(refused(&func), "a branch expected both ways");

    let mut func = base.clone();
    let project = at(&func, Op::Project);
    func.flags[project] = Flags::NSW.0;
    assert_eq!(refused(&func), "a flag bit its operation's class does not have");

    let mut func = base.clone();
    func.extra.push(0);
    assert_eq!(refused(&func), "words in `extra` no instruction takes");

    let mut func = base.clone();
    let project = at(&func, Op::Project);
    func.tys[project] = Ty::I32.0;
    assert_eq!(refused(&func), "a projection of a member its compound has not");

    let mut func = base.clone();
    let ret = at(&func, Op::Return);
    let first = crate::index(func.data[ret]);
    func.extra[first + 1] = 1_000;
    assert_eq!(refused(&func), "a value past the last instruction");

    let mut func = base.clone();
    func.block_kinds[1] = BlockKind::Cleanup.to_byte();
    assert_eq!(refused(&func), "a landing block whose parameters are not the one exception pointer");

    let mut func = base.clone();
    let br = at(&func, Op::Br);
    let first = crate::index(func.data[br]);
    // The branch's false edge (after the condition and the true edge's block and count) goes
    // to the entry.
    func.extra[first + 3] = 0;
    assert_eq!(refused(&func), "an edge to the entry block, which has no predecessors");

    let mut func = base.clone();
    let trap = at(&func, Op::Trap);
    func.ops[trap] = Op::Unreachable.to_byte();
    func.data[trap] = 5;
    assert_eq!(refused(&func), "a `data` word where its operation has no operand");

    let mut func = base.clone();
    let trap = at(&func, Op::Trap);
    func.ops[trap] = Op::Fence.to_byte();
    func.data[trap] = 0;
    assert_eq!(refused(&func), "a block whose last instruction is not a terminator");

    let mut func = base;
    func.mem_attrs[0] = MemAttrsRec::default();
    assert_eq!(refused(&func), "attributes that claim nothing, which are written as none");
}

#[test]
fn a_jump_to_a_landing_block_is_refused() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let (entry, landing) = (b.create_block(BlockKind::Normal), b.create_block(BlockKind::Cleanup));
    b.begin(entry);
    let null = b.null();
    b.jump((landing, &[null]));
    b.begin(landing);
    let exception = b.param(Ty::PTR);
    b.resume(exception);
    let result = b.finish_checked();
    let Err(BuildError::Verify(error)) = result else {
        panic!("{result:?}");
    };
    assert_eq!(error.rule, "a jump to a landing block, which only unwind edges reach");
}

#[test]
fn atomics_refuse_orderings_their_operation_cannot_have() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let p = b.param(Ty::PTR);
    b.atomic_load(Ty::I64, Flags::NONE.with_ordering(Ordering::Release), p, MemAttrs::aligned(3));
    b.ret(&[]);
    let result = b.finish_checked();
    let Err(BuildError::Verify(error)) = result else {
        panic!("{result:?}");
    };
    assert_eq!(error.rule, "an atomic load that releases");
}

#[test]
fn the_builder_names_its_misuse() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    b.iconst(Ty::I32, 3);
    b.param(Ty::I32);
    b.ret(&[]);
    assert_eq!(b.finish().map(|_| ()), Err(BuildError::LateParam { block: Block(0) }));

    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let (entry, never) = (b.create_block(BlockKind::Normal), b.create_block(BlockKind::Normal));
    b.begin(entry);
    b.jump((never, &[]));
    assert_eq!(b.finish().map(|_| ()), Err(BuildError::Unbegun { block: never }));
}

#[test]
fn constants_take_the_narrowest_form() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let small = b.iconst(Ty::I64, u128::from(u64::MAX));
    let wide = b.iconst(Ty::I64, 1 << 40);
    let byte = b.iconst(Ty::I8, 0x1ff);
    b.ret(&[]);
    let func = must_ok_msg(b.finish_checked(), "valid");
    let view = func.view();
    assert_eq!(view.op(small.index()), Op::Iconst, "-1 fits a word sign-extended");
    assert_eq!(view.data[small.index()], u32::MAX);
    assert_eq!(view.op(wide.index()), Op::IconstWide);
    assert_eq!(view.operands(wide.index()).constant(), &[0u32, 1 << 8][..]);
    assert_eq!(view.data[byte.index()], 0xff, "a constant is truncated to its width");
    must_ok_msg(verify::structure(view), "constant columns are well formed");
}

/// The access cap (`Builder::cap_access_align`) lowers every later plain access's claimed
/// alignment and never raises it again: the Reference, "Type layout",
/// `[layout.repr.alignment.packed-fields]`: under `packed` a field is positioned at "the
/// smaller of the specified alignment and the alignment of the field's type". Expected:
/// `test tests::the_access_cap_lowers_later_accesses_only ... ok`. Without the cap the accesses
/// after it print `!m0` (`align 2`) and the test fails.
#[test]
fn the_access_cap_lowers_later_accesses_only() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let p = b.param(Ty::PTR);
    let before = b.load(Ty::I32, Flags::NONE, p, 0, MemAttrs::aligned(2));
    b.cap_access_align(0);
    let after = b.load(Ty::I32, Flags::NONE, p, 1, MemAttrs::aligned(2));
    // A wider cap asked later keeps the least.
    b.cap_access_align(1);
    b.store(Flags::NONE, before, p, 5, MemAttrs::aligned(2));
    b.store(Flags::NONE, after, p, 9, MemAttrs::aligned(2));
    b.ret(&[]);
    let func = must_ok_msg(b.finish_checked(), "the capped function is valid");
    let text = print(func.view());
    assert!(text.contains("mem m0 = align 2 src_align 0"), "the access before the cap keeps its alignment:\n{text}");
    assert!(text.contains("v1 = load i32 v0, 0 !m0\n"), "the access before the cap claims its alignment:\n{text}");
    // A capped claim of `align 0` is the default attributes: no mem row, no `!m` on the access.
    // Without the cap these would claim `align 2` (`!m0`).
    assert!(text.contains("v2 = load i32 v0, 1\n"), "an access after the cap claims at most the cap:\n{text}");
    assert!(
        text.contains("store v1, v0, 5\n") && text.contains("store v2, v0, 9\n"),
        "a later wider cap raised the claim:\n{text}"
    );
    assert!(!text.contains("mem m1"), "an access after the cap made a mem row of its own:\n{text}");
}
