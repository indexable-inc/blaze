//! `i128` to two `i64` halves (opt-in, [`legalize_wide`]): for a target whose code generator
//! has no 128-bit integer (the x86-64 selector). Every `i128` value becomes its low and high
//! halves, in that order, in [`Out`]'s `lanes`, as a vector's lanes are for [`super::legalize`];
//! block parameters and edges split the same way. Nothing else is rewritten: vectors, `f16`
//! and `f128` are left as they are.
//!
//! The ABI is System V x86-64's (psABI 3.2.3): an `__int128` argument or return is two
//! consecutive eightbytes of class INTEGER, low first, so a signature's `i128` parameter or
//! return becomes two `i64` ones. One that would not fit the six integer argument registers
//! whole goes on the stack 16-aligned, which two `i64`s do not say: refused by name.
//!
//! Semantics are LIR's (arith.rs): wrapping `add`/`sub`/`mul`, a shift's amount taken modulo
//! 128, `udiv`/`urem` trapping on a zero divisor and `sdiv` on `MIN / -1`. Division is the
//! program's compiler_builtins routine (`__udivti3` and kin, bound by the caller,
//! [`WideRoutines`]), after the trap is taken by an `i64` division that traps the same way.
//! What is not split (atomics, overflow and saturating operations, conversions to and from
//! floats, `asm!` and intrinsics, a vector of `i128`) is refused by name.

use super::{Legalized, LegalizeError, Out, QuadRoutines, SoftFloat};
use crate::{
    Flags, Func, Op, Ty, View,
    flags::IntCond,
    func::{CompoundRec, Ext, ParamKind, ParamRec, RefId, SigId, SigRec},
    op::{Field, Layout},
    ty::{Form, Scalar},
};
use blaze_own::Alloc;

/// A compiler_builtins routine of `i128` division (`int/udiv.rs`, `int/sdiv.rs`):
/// `extern "C" fn(n: u128, d: u128) -> u128` (`i128` for the signed ones).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WideRoutine {
    Udivti3,
    Divti3,
    Umodti3,
    Modti3,
}

impl WideRoutine {
    pub const ALL: [WideRoutine; 4] = [WideRoutine::Udivti3, WideRoutine::Divti3, WideRoutine::Umodti3, WideRoutine::Modti3];

    /// Its `#[no_mangle]` symbol in compiler_builtins.
    pub const fn symbol(self) -> &'static str {
        match self {
            WideRoutine::Udivti3 => "__udivti3",
            WideRoutine::Divti3 => "__divti3",
            WideRoutine::Umodti3 => "__umodti3",
            WideRoutine::Modti3 => "__modti3",
        }
    }

    /// The routine of `op` on `i128`, if it is a division or remainder.
    pub const fn of(op: Op) -> Option<WideRoutine> {
        match op {
            Op::Udiv => Some(WideRoutine::Udivti3),
            Op::Sdiv => Some(WideRoutine::Divti3),
            Op::Urem => Some(WideRoutine::Umodti3),
            Op::Srem => Some(WideRoutine::Modti3),
            _ => None,
        }
    }
}

/// Where the program's `i128` division routines are: the function's `refs` row of each one
/// the caller bound, `None` for one it did not.
pub trait WideRoutines {
    fn routine(&self, r: WideRoutine) -> Option<RefId>;
}

/// System V x86-64's integer argument registers.
const GPRS: u32 = 6;

/// Binds no `f128` routine: [`legalize_wide`] lowers no float, and a caller of
/// [`super::legalize`] with it has any `f128` operation refused by name.
pub struct NoQuad;

impl QuadRoutines for NoQuad {
    fn routine(&self, _: SoftFloat) -> Option<RefId> {
        None
    }
}

/// Whether `view` holds an `i128` anywhere: an instruction's type (alone, as a compound's
/// member or a vector's lane) or a signature's parameter or return.
pub fn wide_needed(view: &View<'_>) -> bool {
    let wide = |ty: Ty| ty == Ty::I128 || (ty.form() == Form::Vector && ty.elem() == Scalar::I128);
    view.tys.iter().any(|&bits| wide(Ty(bits)) || view.members(Ty(bits)).iter().any(|&m| wide(Ty(m))))
        || view.sig_params.iter().any(|p| Ty(p.ty) == Ty::I128)
}

/// Rewrites `func` in place so it holds no `i128` (see the module), its new columns in
/// `alloc`, verified. A function with none is left as it is. Opt-in: [`super::legalize`]'s
/// callers and output are untouched by it.
pub fn legalize_wide<'a>(
    func: &mut Func<Alloc<'a>>,
    routines: &dyn WideRoutines,
    alloc: Alloc<'a>,
) -> Result<Legalized, LegalizeError> {
    let made = {
        let view = func.view();
        if !wide_needed(&view) {
            return Ok(Legalized::default());
        }
        let mut out = Out::new(view, &NoQuad, Some(routines), alloc);
        out.split_sigs()?;
        let own = view.sig(SigId(view.head.sig));
        if !sysv_fits(own.params.iter().map(|p| (Ty(p.ty), p.kind))) {
            return Err(out.refuse(0, "an `i128` parameter past System V's six integer registers (passed on the stack, 16-aligned)"));
        }
        out.run()?;
        out.finish()?
    };
    let (new, stats) = made;
    crate::verify::verify_in(new.view(), new.allocator()).map_err(LegalizeError::Verify)?;
    *func = new;
    Ok(stats)
}

/// Whether every `i128` of these arguments (type, [`ParamKind`] byte) lands whole in System V's
/// integer registers.
fn sysv_fits(args: impl Iterator<Item = (Ty, u8)>) -> bool {
    let mut used = 0;
    for (ty, kind) in args {
        if ty == Ty::I128 {
            if used + 2 > GPRS {
                return false;
            }
            used += 2;
        } else if kind == ParamKind::Sret as u8 || (kind == ParamKind::Value as u8 && !ty.is_float() && !ty.is_vector()) {
            used += 1;
        }
    }
    true
}

impl Out<'_, '_, '_> {
    /// Every signature with its `i128` parameters and returns as two `i64` each, in place
    /// (rows keep their numbers). A half promises nothing (its facts dropped).
    pub(super) fn split_sigs(&mut self) -> Result<(), LegalizeError> {
        let view = self.view;
        self.func.sig_params.clear();
        let half = ParamRec { facts: 0, ty: Ty::I64.0, ext: Ext::None as u8, kind: ParamKind::Value as u8 };
        for row in 0..view.sigs.len() {
            let rec = view.sigs[row];
            let first = u32::try_from(self.func.sig_params.len()).map_err(|_| LegalizeError::Full { table: "signature parameters" })?;
            let all = &view.sig_params[rec.first as usize..][..rec.params as usize + rec.rets as usize];
            let mut counts = [0u32; 2];
            for (k, p) in all.iter().enumerate() {
                let side = usize::from(k >= rec.params as usize);
                if Ty(p.ty) == Ty::I128 {
                    if p.kind != ParamKind::Value as u8 {
                        return Err(self.refuse(0, "an `i128` passed other than by value"));
                    }
                    self.func.sig_params.push(half);
                    self.func.sig_params.push(half);
                    counts[side] += 2;
                } else {
                    self.func.sig_params.push(*p);
                    counts[side] += 1;
                }
            }
            let fit = |n: u32| u16::try_from(n).map_err(|_| LegalizeError::Full { table: "signature parameters" });
            let (params, rets) = (fit(counts[0])?, fit(counts[1])?);
            self.func.sigs[row] = SigRec { first, params, rets, ..rec };
        }
        Ok(())
    }

    /// Input `inst`, under [`legalize_wide`].
    pub(super) fn wide_inst(&mut self, inst: usize, op: Op, ty: Ty) -> Result<(), LegalizeError> {
        let view = self.view;
        if ty.form() == Form::Vector && ty.elem() == Scalar::I128 {
            return Err(self.refuse(inst, "a vector of `i128`"));
        }
        match op {
            Op::Param if ty == Ty::I128 => {
                let lo = self.raw(Op::Param, 0, Ty::I64, 0, 0);
                let hi = self.raw(Op::Param, 0, Ty::I64, 0, 0);
                self.halves(inst, lo, hi);
                return Ok(());
            }
            Op::Param => {
                let value = self.raw(Op::Param, view.flags[inst], ty, 0, 0);
                self.set(inst, value);
                return Ok(());
            }
            Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect => {
                return self.wide_call(inst, op, ty);
            }
            Op::Project => return self.wide_project(inst, ty),
            Op::Switch if self.ty_of(self.word(inst, 0)) == Ty::I128 => return self.wide_switch(inst),
            _ => {}
        }
        if !self.touches_wide(inst, op, ty) {
            return self.copy(inst, op, ty);
        }
        if ty.form() == Form::Compound {
            return Err(self.refuse(inst, "a result holding an `i128` among several (an overflow operation, a `cmpxchg`, an `asm!`)"));
        }
        let flags = view.flags[inst];
        let i64 = Ty::I64;
        match op {
            Op::Iconst | Op::IconstWide => {
                let value = match op {
                    Op::Iconst => crate::arith::iconst_value(view.data[inst], 128),
                    _ => {
                        let at = view.data[inst] as usize;
                        crate::arith::wide_value(&view.extra[at..at + Ty::I128.const_words() as usize], 128)
                    }
                };
                let lo = self.iconst(i64, value as u64 as u128);
                let hi = self.iconst(i64, value >> 64);
                self.halves(inst, lo, hi);
            }
            Op::Uninit => {
                let lo = self.raw(Op::Uninit, 0, i64, 0, 0);
                let hi = self.raw(Op::Uninit, 0, i64, 0, 0);
                self.halves(inst, lo, hi);
            }
            Op::Freeze | Op::Not | Op::Bswap | Op::Bitrev | Op::Popcnt | Op::Clz | Op::Ctz | Op::Neg => {
                let a = self.half_of(view.data[inst]);
                let (lo, hi) = self.unary(op, a)?;
                self.halves(inst, lo, hi);
            }
            Op::And | Op::Or | Op::Xor | Op::Add | Op::Sub | Op::Mul | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr
            | Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                let (a, b) = (self.half_of(self.word(inst, 0)), self.half_of(self.word(inst, 1)));
                let (lo, hi) = self.binary(op, a, b)?;
                self.halves(inst, lo, hi);
            }
            Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => {
                let (a, b) = (self.half_of(self.word(inst, 0)), self.half_of(self.word(inst, 1)));
                let (lo, hi) = self.divide(inst, op, a, b)?;
                self.halves(inst, lo, hi);
            }
            Op::Icmp => {
                let start = view.data[inst] as usize;
                let Some(cond) = IntCond::from_word(view.extra[start]) else {
                    return Err(self.refuse(inst, "a comparison of no known condition"));
                };
                let (a, b) = (self.half_of(view.extra[start + 1]), self.half_of(view.extra[start + 2]));
                let value = self.compare_wide(cond, a, b);
                self.set(inst, value);
            }
            Op::Select => {
                let c = self.get(self.word(inst, 0), 0);
                let (a, b) = (self.half_of(self.word(inst, 1)), self.half_of(self.word(inst, 2)));
                let (lo, hi) = self.select(c, a, b);
                self.halves(inst, lo, hi);
            }
            Op::Zext | Op::Sext => {
                let from = view.data[inst];
                let x = self.get(from, 0);
                let lo = match self.ty_of(from) == i64 {
                    true => x,
                    false => self.emit(op, 0, i64, 0, &[x]),
                };
                let hi = match op {
                    Op::Zext => self.iconst(i64, 0),
                    _ => {
                        let sign = self.iconst(i64, 63);
                        self.emit(Op::Ashr, 0, i64, 0, &[lo, sign])
                    }
                };
                self.halves(inst, lo, hi);
            }
            Op::Trunc => {
                let (lo, _) = self.half_of(view.data[inst]);
                let value = match ty == i64 {
                    true => lo,
                    false => self.emit(Op::Trunc, 0, ty, 0, &[lo]),
                };
                self.set(inst, value);
            }
            Op::Bitcast => self.wide_bitcast(inst, ty)?,
            Op::Load => {
                if flags & Flags::VOLATILE.0 != 0 {
                    return Err(self.refuse(inst, "a volatile `i128` access (one access may not become two)"));
                }
                let (ptr, offset) = (self.get(self.word(inst, 0), 0), self.word(inst, 1));
                let attrs = view.attrs[inst];
                let mut half = [0u32; 2];
                for (k, it) in half.iter_mut().enumerate() {
                    let at = self.half_offset(inst, offset, k as u32)?;
                    let half_attrs = self.lane_attrs(attrs, 8 * k as u32);
                    let start = self.extra_at();
                    self.push_value(ptr);
                    self.push_word(at);
                    *it = self.raw(Op::Load, flags, i64, start, half_attrs);
                }
                self.halves(inst, half[0], half[1]);
            }
            Op::Store if self.ty_of(self.word(inst, 0)) == Ty::I128 => {
                if flags & Flags::VOLATILE.0 != 0 {
                    return Err(self.refuse(inst, "a volatile `i128` access (one access may not become two)"));
                }
                let (value, ptr, offset) = (self.word(inst, 0), self.word(inst, 1), self.word(inst, 2));
                let ptr = self.get(ptr, 0);
                let attrs = view.attrs[inst];
                for k in 0..2u32 {
                    let at = self.half_offset(inst, offset, k)?;
                    let half_attrs = self.lane_attrs(attrs, 8 * k);
                    let half = self.get(value, k);
                    let start = self.extra_at();
                    self.push_value(half);
                    self.push_value(ptr);
                    self.push_word(at);
                    self.raw(Op::Store, flags, Ty::NONE, start, half_attrs);
                }
                self.stats.split += 1;
            }
            // An address is 64 bits: the offset's low half is all of it that moves the pointer.
            // The flags are dropped (an `inbounds` promise of the whole offset).
            Op::PtrAdd => {
                let ptr = self.get(self.word(inst, 0), 0);
                let (lo, _) = self.half_of(self.word(inst, 1));
                let value = self.emit(Op::PtrAdd, 0, ty, 0, &[ptr, lo]);
                self.set(inst, value);
            }
            Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow => {
                return Err(self.refuse(inst, "an overflow operation on `i128`"));
            }
            Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => {
                return Err(self.refuse(inst, "a saturating operation on `i128`"));
            }
            Op::Umulhi | Op::Smulhi => return Err(self.refuse(inst, "a high multiply of `i128`")),
            Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg => {
                return Err(self.refuse(inst, "an atomic access of `i128`"));
            }
            Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp => {
                return Err(self.refuse(inst, "a conversion between `i128` and a float (`__floattidf` and kin are not bound)"));
            }
            _ => return Err(self.refuse(inst, "an operation on `i128` the wide legalize does not split")),
        }
        Ok(())
    }

    /// Whether `inst` makes an `i128` (alone or among several) or reads one as a plain operand.
    fn touches_wide(&self, inst: usize, op: Op, ty: Ty) -> bool {
        let view = self.view;
        if ty == Ty::I128 || view.members(ty).contains(&Ty::I128.0) {
            return true;
        }
        let wide = |value: u32| self.ty_of(value) == Ty::I128;
        match op.info().layout {
            Layout::Data(Field::Value) => wide(view.data[inst]),
            Layout::Extra(fields) => {
                let start = view.data[inst] as usize;
                fields
                    .iter()
                    .take_while(|f| matches!(f, Field::Value | Field::Imm | Field::Offset | Field::IntCond | Field::Rmw))
                    .enumerate()
                    .any(|(k, f)| *f == Field::Value && wide(view.extra[start + k]))
            }
            Layout::None | Layout::Data(_) => false,
        }
    }

    /// Input `inst`'s result, an `i128`, as `lo` and `hi`.
    fn halves(&mut self, inst: usize, lo: u32, hi: u32) {
        self.map[inst] = self.lanes.len() as u32;
        self.lanes.push(lo);
        self.lanes.push(hi);
        self.stats.split += 1;
    }

    /// Input `i128` value `old` as its output halves.
    fn half_of(&mut self, old: u32) -> (u32, u32) {
        (self.get(old, 0), self.get(old, 1))
    }

    /// The offset of half `k` from an access at `offset`.
    fn half_offset(&self, inst: usize, offset: u32, k: u32) -> Result<u32, LegalizeError> {
        match (offset as i32).checked_add(8 * k as i32) {
            Some(at) => Ok(at as u32),
            None => Err(self.refuse(inst, "an `i128` access whose high half's offset does not fit an `i32`")),
        }
    }

    fn op2(&mut self, op: Op, ty: Ty, a: u32, b: u32) -> u32 {
        self.emit(op, 0, ty, 0, &[a, b])
    }

    /// Member `k` of output compound value `value`.
    fn project(&mut self, value: u32, k: u32, ty: Ty) -> u32 {
        let start = self.extra_at();
        self.push_value(value);
        self.push_word(k);
        self.raw(Op::Project, 0, ty, start, 0)
    }

    /// The compound type of `members`, its row made once.
    fn compound_of(&mut self, members: &[Ty]) -> Result<Ty, LegalizeError> {
        let rows = self.func.compounds.len();
        for row in 0..rows {
            let rec = self.func.compounds[row];
            let have = &self.func.compound_tys[rec.first as usize..][..rec.len as usize];
            if have.iter().copied().eq(members.iter().map(|m| m.0)) {
                return Ty::compound(row as u32).ok_or(LegalizeError::Full { table: "compound types" });
            }
        }
        let first = u32::try_from(self.func.compound_tys.len()).map_err(|_| LegalizeError::Full { table: "compound types" })?;
        let ty = Ty::compound(rows as u32).ok_or(LegalizeError::Full { table: "compound types" })?;
        self.func.compound_tys.extend(members.iter().map(|m| m.0));
        self.func.compounds.push(CompoundRec { first, len: members.len() as u32 });
        Ok(ty)
    }

    /// `a + b` or `a - b`: the low halves with their carry (or borrow), which the high halves
    /// take in.
    fn add_sub(&mut self, add: bool, a: (u32, u32), b: (u32, u32)) -> Result<(u32, u32), LegalizeError> {
        let i64 = Ty::I64;
        let (with_carry, op) = match add {
            true => (Op::UaddOverflow, Op::Add),
            false => (Op::UsubOverflow, Op::Sub),
        };
        let pair = self.compound_of(&[i64, Ty::I1])?;
        let low = self.op2(with_carry, pair, a.0, b.0);
        let lo = self.project(low, 0, i64);
        let carry = self.project(low, 1, Ty::I1);
        let carry = self.emit(Op::Zext, 0, i64, 0, &[carry]);
        let hi = self.op2(op, i64, a.1, b.1);
        let hi = self.op2(op, i64, hi, carry);
        Ok((lo, hi))
    }

    /// A one-operand operation on `i128` `a`.
    fn unary(&mut self, op: Op, a: (u32, u32)) -> Result<(u32, u32), LegalizeError> {
        let i64 = Ty::I64;
        Ok(match op {
            Op::Freeze | Op::Not => (self.emit(op, 0, i64, 0, &[a.0]), self.emit(op, 0, i64, 0, &[a.1])),
            // The bytes (bits) reversed: each half reversed, the halves swapped.
            Op::Bswap | Op::Bitrev => (self.emit(op, 0, i64, 0, &[a.1]), self.emit(op, 0, i64, 0, &[a.0])),
            Op::Neg => {
                let zero = self.iconst(i64, 0);
                self.add_sub(false, (zero, zero), a)?
            }
            Op::Popcnt => {
                let (l, h) = (self.emit(op, 0, i64, 0, &[a.0]), self.emit(op, 0, i64, 0, &[a.1]));
                let zero = self.iconst(i64, 0);
                (self.op2(Op::Add, i64, l, h), zero)
            }
            // `clz`: the high half's, or 64 + the low half's when the high half is 0 (128 for 0,
            // as LIR's `clz` without `nonzero` gives). `ctz` mirrored.
            _ => {
                let (first, second) = match op {
                    Op::Clz => (a.1, a.0),
                    _ => (a.0, a.1),
                };
                let zero = self.iconst(i64, 0);
                let empty = self.icmp(IntCond::Eq, first, zero);
                let count = self.emit(op, 0, i64, 0, &[first]);
                let rest = self.emit(op, 0, i64, 0, &[second]);
                let sixty_four = self.iconst(i64, 64);
                let rest = self.op2(Op::Add, i64, rest, sixty_four);
                (self.emit(Op::Select, 0, i64, 0, &[empty, rest, count]), zero)
            }
        })
    }

    /// A two-operand operation on `i128` `a` and `b` (no division).
    fn binary(&mut self, op: Op, a: (u32, u32), b: (u32, u32)) -> Result<(u32, u32), LegalizeError> {
        let i64 = Ty::I64;
        Ok(match op {
            Op::And | Op::Or | Op::Xor => (self.op2(op, i64, a.0, b.0), self.op2(op, i64, a.1, b.1)),
            Op::Add | Op::Sub => self.add_sub(op == Op::Add, a, b)?,
            // (2^64 ah + al)(2^64 bh + bl) mod 2^128 = al bl + 2^64 (al bh + ah bl).
            Op::Mul => {
                let lo = self.op2(Op::Mul, i64, a.0, b.0);
                let carry = self.op2(Op::Umulhi, i64, a.0, b.0);
                let x = self.op2(Op::Mul, i64, a.0, b.1);
                let y = self.op2(Op::Mul, i64, a.1, b.0);
                let hi = self.op2(Op::Add, i64, carry, x);
                (lo, self.op2(Op::Add, i64, hi, y))
            }
            // The amount modulo 128 is in its low half's low 7 bits.
            Op::Shl | Op::Lshr | Op::Ashr => self.shift(op, a, b.0),
            // A rotation by s is a shift each way, by s and by -s (mod 128 both).
            Op::Rotl | Op::Rotr => {
                let (there, back) = match op {
                    Op::Rotl => (Op::Shl, Op::Lshr),
                    _ => (Op::Lshr, Op::Shl),
                };
                let zero = self.iconst(i64, 0);
                let negated = self.op2(Op::Sub, i64, zero, b.0);
                let x = self.shift(there, a, b.0);
                let y = self.shift(back, a, negated);
                (self.op2(Op::Or, i64, x.0, y.0), self.op2(Op::Or, i64, x.1, y.1))
            }
            _ => {
                let cond = match op {
                    Op::Umin => IntCond::Ult,
                    Op::Umax => IntCond::Ugt,
                    Op::Smin => IntCond::Slt,
                    _ => IntCond::Sgt,
                };
                let pick = self.compare_wide(cond, a, b);
                self.select(pick, a, b)
            }
        })
    }

    /// `a` shifted by output `i64` value `s` modulo 128, branch-free: by `s & 63` within the
    /// halves (an `i64` shift masks its amount to 63), the bits crossing between them shifted
    /// by `63 - (s & 63)` after a first shift by 1 (none cross for 0), and the halves moved
    /// one over when `s & 64`.
    fn shift(&mut self, op: Op, a: (u32, u32), s: u32) -> (u32, u32) {
        let i64 = Ty::I64;
        let (c63, c64, c1, zero) = (self.iconst(i64, 63), self.iconst(i64, 64), self.iconst(i64, 1), self.iconst(i64, 0));
        let bit = self.op2(Op::And, i64, s, c64);
        let big = self.icmp(IntCond::Ne, bit, zero);
        let back = self.op2(Op::Xor, i64, s, c63);
        match op {
            Op::Shl => {
                let lo = self.op2(Op::Shl, i64, a.0, s);
                let hi = self.op2(Op::Shl, i64, a.1, s);
                let cross = self.op2(Op::Lshr, i64, a.0, c1);
                let cross = self.op2(Op::Lshr, i64, cross, back);
                let hi = self.op2(Op::Or, i64, hi, cross);
                let new_lo = self.emit(Op::Select, 0, i64, 0, &[big, zero, lo]);
                let new_hi = self.emit(Op::Select, 0, i64, 0, &[big, lo, hi]);
                (new_lo, new_hi)
            }
            _ => {
                let lo = self.op2(Op::Lshr, i64, a.0, s);
                let hi = self.op2(op, i64, a.1, s);
                let cross = self.op2(Op::Shl, i64, a.1, c1);
                let cross = self.op2(Op::Shl, i64, cross, back);
                let lo = self.op2(Op::Or, i64, lo, cross);
                let fill = match op {
                    Op::Ashr => self.op2(Op::Ashr, i64, a.1, c63),
                    _ => zero,
                };
                let new_lo = self.emit(Op::Select, 0, i64, 0, &[big, hi, lo]);
                let new_hi = self.emit(Op::Select, 0, i64, 0, &[big, fill, hi]);
                (new_lo, new_hi)
            }
        }
    }

    /// `icmp cond a, b` of `i128`: equality by the xor of both halves; an order by the high
    /// halves (signed for a signed `cond`), or the low halves (unsigned) when those are equal.
    fn compare_wide(&mut self, cond: IntCond, a: (u32, u32), b: (u32, u32)) -> u32 {
        let i64 = Ty::I64;
        let (high, low) = match cond {
            IntCond::Eq | IntCond::Ne => {
                let x = self.op2(Op::Xor, i64, a.0, b.0);
                let y = self.op2(Op::Xor, i64, a.1, b.1);
                let any = self.op2(Op::Or, i64, x, y);
                let zero = self.iconst(i64, 0);
                return self.icmp(cond, any, zero);
            }
            IntCond::Ult | IntCond::Ule => (IntCond::Ult, cond),
            IntCond::Ugt | IntCond::Uge => (IntCond::Ugt, cond),
            IntCond::Slt => (IntCond::Slt, IntCond::Ult),
            IntCond::Sle => (IntCond::Slt, IntCond::Ule),
            IntCond::Sgt => (IntCond::Sgt, IntCond::Ugt),
            IntCond::Sge => (IntCond::Sgt, IntCond::Uge),
        };
        let tie = self.icmp(IntCond::Eq, a.1, b.1);
        let by_high = self.icmp(high, a.1, b.1);
        let by_low = self.icmp(low, a.0, b.0);
        self.emit(Op::Select, 0, Ty::I1, 0, &[tie, by_low, by_high])
    }

    fn select(&mut self, c: u32, a: (u32, u32), b: (u32, u32)) -> (u32, u32) {
        let i64 = Ty::I64;
        (self.emit(Op::Select, 0, i64, 0, &[c, a.0, b.0]), self.emit(Op::Select, 0, i64, 0, &[c, a.1, b.1]))
    }

    /// `udiv`, `sdiv`, `urem` or `srem` of `i128`: LIR's traps taken first by an `i64` division
    /// that traps the same way (`1 / (b != 0)`; for `sdiv`, `i64::MIN / (-1 if a is MIN and b
    /// is -1, else 1)`), then the routine. `srem` of `MIN` by -1 is 0, as `__modti3` gives.
    fn divide(&mut self, inst: usize, op: Op, a: (u32, u32), b: (u32, u32)) -> Result<(u32, u32), LegalizeError> {
        let i64 = Ty::I64;
        let Some(r) = WideRoutine::of(op) else {
            return Err(self.refuse(inst, "an `i128` division of no routine"));
        };
        let Some(callee) = self.wide.and_then(|routines| routines.routine(r)) else {
            return Err(self.refuse(inst, "an `i128` division whose routine (`__udivti3`, `__divti3`, `__umodti3`, `__modti3`) is not bound"));
        };
        if callee.index() >= self.func.refs.len() {
            return Err(self.refuse(inst, "a routine bound to a reference the function does not have"));
        }
        let zero = self.iconst(i64, 0);
        let one = self.iconst(i64, 1);
        let any = self.op2(Op::Or, i64, b.0, b.1);
        let nonzero = self.icmp(IntCond::Ne, any, zero);
        let nonzero = self.emit(Op::Zext, 0, i64, 0, &[nonzero]);
        self.op2(Op::Udiv, i64, one, nonzero);
        if op == Op::Sdiv {
            let min = self.iconst(i64, 1 << 63);
            let all = self.iconst(i64, u128::from(u64::MAX));
            let low_zero = self.icmp(IntCond::Eq, a.0, zero);
            let high_min = self.icmp(IntCond::Eq, a.1, min);
            let low_all = self.icmp(IntCond::Eq, b.0, all);
            let high_all = self.icmp(IntCond::Eq, b.1, all);
            let a_min = self.op2(Op::And, Ty::I1, low_zero, high_min);
            let b_all = self.op2(Op::And, Ty::I1, low_all, high_all);
            let both = self.op2(Op::And, Ty::I1, a_min, b_all);
            let divisor = self.emit(Op::Select, 0, i64, 0, &[both, all, one]);
            self.op2(Op::Sdiv, i64, min, divisor);
        }
        let sig = self.sig_of(&[i64; 4], &[i64, i64])?;
        let pair = self.compound_of(&[i64, i64])?;
        let start = self.extra_at();
        self.push_word(callee.0);
        self.push_word(sig.0);
        self.push_word(4);
        for value in [a.0, a.1, b.0, b.1] {
            self.push_value(value);
        }
        let made = self.raw(Op::Call, 0, pair, start, 0);
        self.stats.calls += 1;
        Ok((self.project(made, 0, i64), self.project(made, 1, i64)))
    }

    /// A call (or `invoke`, tail call): its `i128` arguments as halves, its result of the
    /// split signature's returns, an `i128` one projected into its halves.
    fn wide_call(&mut self, inst: usize, op: Op, ty: Ty) -> Result<(), LegalizeError> {
        let view = self.view;
        let at = view.data[inst] as usize;
        let sig = SigId(view.extra[at + 1]);
        let args_at = match op {
            Op::Invoke | Op::InvokeIndirect => at + 5,
            _ => at + 3,
        };
        let n = view.extra[args_at - 1] as usize;
        let params = view.sig(sig).params;
        let kinds = (0..n).map(|k| params.get(k).map_or(ParamKind::Value as u8, |p| p.kind));
        let args = view.extra[args_at..args_at + n].iter().map(|&v| self.ty_of(v)).zip(kinds);
        if !sysv_fits(args) {
            return Err(self.refuse(inst, "an `i128` argument past System V's six integer registers (passed on the stack, 16-aligned)"));
        }
        if ty == Ty::I128 && matches!(op, Op::Invoke | Op::InvokeIndirect) {
            return Err(self.refuse(inst, "an `invoke` returning an `i128` (its halves would be projected in the block it returns to)"));
        }
        let result = match ty.is_none() {
            true => Ty::NONE,
            false => self.returns_of(sig)?,
        };
        let made = self.copy_as(inst, op, result)?;
        match ty == Ty::I128 {
            true => {
                let lo = self.project(made, 0, Ty::I64);
                let hi = self.project(made, 1, Ty::I64);
                self.halves(inst, lo, hi);
            }
            false => self.set(inst, made),
        }
        Ok(())
    }

    /// The result type of a call of `sig` as split: none, its one return, or their compound.
    fn returns_of(&mut self, sig: SigId) -> Result<Ty, LegalizeError> {
        let rec = self.func.sigs[sig.index()];
        let first = rec.first as usize + rec.params as usize;
        let mut rets = [Ty::NONE; 16];
        let n = rec.rets as usize;
        if n > rets.len() {
            return Err(self.refuse(0, "a call of more than 16 returns, split"));
        }
        for k in 0..n {
            rets[k] = Ty(self.func.sig_params[first + k].ty);
        }
        match n {
            0 => Ok(Ty::NONE),
            1 => Ok(rets[0]),
            _ => self.compound_of(&rets[..n]),
        }
    }

    /// `project` of a call's several results, one or more of them `i128`: the member's place
    /// among the split returns, an `i128` one as its two halves.
    fn wide_project(&mut self, inst: usize, ty: Ty) -> Result<(), LegalizeError> {
        let (src, k) = (self.word(inst, 0), self.word(inst, 1) as usize);
        let members = self.view.members(self.ty_of(src));
        if !members.contains(&Ty::I128.0) {
            return self.copy(inst, Op::Project, ty);
        }
        let place: u32 = members[..k].iter().map(|&m| if Ty(m) == Ty::I128 { 2 } else { 1 }).sum();
        let whole = self.get(src, 0);
        match ty == Ty::I128 {
            true => {
                let lo = self.project(whole, place, Ty::I64);
                let hi = self.project(whole, place + 1, Ty::I64);
                self.halves(inst, lo, hi);
            }
            false => {
                let value = self.project(whole, place, ty);
                self.set(inst, value);
            }
        }
        Ok(())
    }

    /// `switch` on an `i128`: the number of the case it equals (cases are distinct, so at
    /// most one), 0 for none, chosen branch-free; then a `switch` on that `i64` to the same
    /// targets.
    fn wide_switch(&mut self, inst: usize) -> Result<(), LegalizeError> {
        let view = self.view;
        let words = view.extra;
        let at = view.data[inst] as usize;
        let scrutinee = self.half_of(words[at]);
        let default_args = words[at + 2] as usize;
        let cases_at = at + 3 + default_args;
        let n = words[cases_at] as usize;
        let width = Ty::I128.const_words() as usize;
        let mut chosen = self.iconst(Ty::I64, 0);
        let mut row = cases_at + 1;
        for k in 0..n {
            let value = crate::arith::wide_value(&words[row..row + width], 128);
            let lo = self.iconst(Ty::I64, value as u64 as u128);
            let hi = self.iconst(Ty::I64, value >> 64);
            let hit = self.compare_wide(IntCond::Eq, scrutinee, (lo, hi));
            let number = self.iconst(Ty::I64, k as u128 + 1);
            chosen = self.emit(Op::Select, 0, Ty::I64, 0, &[hit, number, chosen]);
            row += width + 2 + words[row + width + 1] as usize;
        }
        let start = self.extra_at();
        self.push_value(chosen);
        self.target(words[at + 1], &words[at + 3..at + 3 + default_args])?;
        self.push_word(n as u32);
        let mut row = cases_at + 1;
        for k in 0..n {
            self.push_word(k as u32 + 1);
            self.push_word(0);
            let target = row + width;
            let args = words[target + 1] as usize;
            self.target(words[target], &words[target + 2..target + 2 + args])?;
            row = target + 2 + args;
        }
        self.raw(Op::Switch, view.flags[inst], Ty::NONE, start, view.attrs[inst]);
        self.stats.split += 1;
        Ok(())
    }

    /// `bitcast` to or from `i128`: of another `i128` the same halves; of a 128-bit vector
    /// through `<2 x i64>`'s lanes. `f128` is refused (no target of this pass has it).
    fn wide_bitcast(&mut self, inst: usize, ty: Ty) -> Result<(), LegalizeError> {
        let from = self.view.data[inst];
        let src = self.ty_of(from);
        let Some(pair) = Ty::vector(Scalar::I64, 2) else {
            return Err(self.refuse(inst, "no `<2 x i64>` type"));
        };
        if src == Ty::I128 && ty == Ty::I128 {
            let (lo, hi) = self.half_of(from);
            self.halves(inst, lo, hi);
        } else if src.is_vector() {
            let v = self.get(from, 0);
            let v = match src == pair {
                true => v,
                false => self.emit(Op::Bitcast, 0, pair, 0, &[v]),
            };
            let lo = self.lane(v, 0);
            let hi = self.lane(v, 1);
            self.halves(inst, lo, hi);
        } else if ty.is_vector() {
            let (lo, hi) = self.half_of(from);
            let v = self.raw(Op::Uninit, 0, pair, 0, 0);
            let v = self.insert(pair, v, lo, 0);
            let v = self.insert(pair, v, hi, 1);
            let v = match ty == pair {
                true => v,
                false => self.emit(Op::Bitcast, 0, ty, 0, &[v]),
            };
            self.set(inst, v);
        } else {
            return Err(self.refuse(inst, "a `bitcast` between `i128` and `f128`"));
        }
        Ok(())
    }

    fn lane(&mut self, vector: u32, k: u32) -> u32 {
        let start = self.extra_at();
        self.push_value(vector);
        self.push_word(k);
        self.raw(Op::Extract, 0, Ty::I64, start, 0)
    }

    fn insert(&mut self, ty: Ty, vector: u32, value: u32, k: u32) -> u32 {
        let start = self.extra_at();
        self.push_value(vector);
        self.push_value(value);
        self.push_word(k);
        self.raw(Op::Insert, 0, ty, start, 0)
    }
}
