//! Vectors to scalars (INTRINSICS.md 3.2, "scalarizes vector ops into ... unrolled
//! scalars"): a fixed vector's value is its lanes, each an output value, and each vector
//! operation is unrolled lane by lane. Lane `k` of a vector in memory is at byte `k * size`
//! of the lane, and lane 0 holds the lowest bits when a vector is reinterpreted as one integer
//! (LLVM LangRef, "bitcast .. to": "as if the value had been stored to memory and read back
//! as type ty2"; both targets in scope, aarch64 and x86-64, are little-endian).
//!
//! What is refused by name: masked and gathered accesses (their lanes are conditional, and the
//! pass makes no blocks), splitting volatile accesses, loads of `i1` vectors,
//! a lane index past the end, pointer vectors' arithmetic, and a
//! vector crossing an ABI (a call's argument or result, a `return`, the function's own
//! parameter). An `asm!` operand is the one ABI rewritten: a vector of 64 or 128 bits passes
//! as the integer of its width (`Out::asm`).

use super::{LegalizeError, Out};
use crate::{
    Flags, Op, Ty,
    flags::IntCond,
    ty::Scalar,
};

impl Out<'_, '_, '_> {
    /// Input `inst`, an operation with a vector result or a vector operand, unrolled.
    pub(super) fn vector(&mut self, inst: usize, op: Op, ty: Ty) -> Result<(), LegalizeError> {
        let view = self.view;
        let flags = view.flags(inst).0;
        let n = ty.lanes();
        let lane = ty.lane();
        match lowering(op) {
            Lowering::Uninit => {
                self.begin_lanes(inst);
                for _ in 0..n {
                    let value = self.raw(Op::Uninit, 0, lane, 0, 0);
                    self.push_lane(value);
                }
            }
            Lowering::Vconst => self.vconst(inst, ty)?,
            Lowering::Splat => {
                let scalar = self.get(view.operands(inst).value().0, 0);
                self.begin_lanes(inst);
                for _ in 0..n {
                    self.push_lane(scalar);
                }
            }
            Lowering::Insert => {
                let (vector, value, at) = (self.word(inst, 0), self.word(inst, 1), self.word(inst, 2));
                if at >= n {
                    return Err(self.refuse(inst, "an `insert` past the vector's last lane"));
                }
                let value = self.get(value, 0);
                self.begin_lanes(inst);
                for k in 0..n {
                    let it = match k == at {
                        true => value,
                        false => self.get(vector, k),
                    };
                    self.push_lane(it);
                }
            }
            Lowering::Extract => {
                let (vector, at) = (self.word(inst, 0), self.word(inst, 1));
                if at >= self.ty_of(vector).lanes() {
                    return Err(self.refuse(inst, "an `extract` past the vector's last lane"));
                }
                let value = self.get(vector, at);
                self.set(inst, value);
                self.count_scalarized(1);
            }
            Lowering::Shuffle => {
                let mut operands = view.operands(inst);
                let (a, b) = (operands.value().0, operands.value().0);
                let mask = operands.try_mask().ok_or_else(|| self.refuse(inst, "truncated shuffle mask"))?;
                if mask.len() != crate::index(n) {
                    return Err(self.refuse(inst, "a `shuffle` whose mask is not as long as its result"));
                }
                let from_a = self.ty_of(a).lanes();
                self.begin_lanes(inst);
                for &index in mask {
                    let it = match index {
                        index if index < from_a => self.get(a, index),
                        index if index - from_a < self.ty_of(b).lanes() => self.get(b, index - from_a),
                        _ => return Err(self.refuse(inst, "a `shuffle` lane past both vectors")),
                    };
                    self.push_lane(it);
                }
            }
            Lowering::Swizzle => self.swizzle(inst, ty)?,
            Lowering::Load => self.load(inst, flags, ty, lane)?,
            Lowering::Store => self.store(inst, flags, self.ty_of(self.word(inst, 0)).lane())?,
            Lowering::Bitcast => self.bitcast(inst, ty)?,
            Lowering::Reduce(each) => {
                let vector = self.word(inst, 0);
                let flags = if matches!(each, Op::FminNum | Op::FmaxNum) { flags } else { 0 };
                let mut acc = self.get(vector, 0);
                for k in 1..self.ty_of(vector).lanes() {
                    let it = self.get(vector, k);
                    acc = self.lower_scalar(inst, each, flags, 0, ty, ty, &[acc, it])?;
                }
                self.set(inst, acc);
                self.count_scalarized(1);
            }
            // "The start, then the vector: in lane order, unless `reassoc`" (op.rs): lane order
            // is right with or without it.
            Lowering::Seeded(each) => {
                let (start, vector) = (self.word(inst, 0), self.word(inst, 1));
                let mut acc = self.get(start, 0);
                for k in 0..self.ty_of(vector).lanes() {
                    let it = self.get(vector, k);
                    acc = self.lower_scalar(inst, each, flags, 0, ty, ty, &[acc, it])?;
                }
                self.set(inst, acc);
                self.count_scalarized(1);
            }
            // "An integer of each `<n x i1>` lane's bit, lane 0 lowest" (op.rs).
            Lowering::Bitmask => {
                let vector = self.word(inst, 0);
                let lanes = self.ty_of(vector).lanes();
                if ty.bits(self.ptr_bits()) < lanes || !ty.is_int() {
                    return Err(self.refuse(inst, "a `bitmask` whose integer is narrower than its lanes"));
                }
                let acc = self.pack(inst, vector, 0, ty)?;
                self.set(inst, acc);
                self.count_scalarized(1);
            }
            Lowering::Conditional => {
                return Err(self.refuse(inst, "a masked or gathered vector access (its lanes are conditional; legalize makes no blocks)"));
            }
            Lowering::Asm => self.asm(inst, ty)?,
            Lowering::TargetIntrinsic => self.sha256_target_intrinsic(inst, ty)?,
            Lowering::Each => self.lane_by_lane(inst, op, flags, ty)?,
            Lowering::Unsupported => return Err(self.refuse(inst, "a vector operation legalize does not scalarize")),
        }
        Ok(())
    }

    /// An operation done lane by lane: each lane the scalar operation over the operands'
    /// lanes (a scalar operand, a `select`'s `i1` condition, used by every lane).
    fn lane_by_lane(&mut self, inst: usize, op: Op, flags: u8, ty: Ty) -> Result<(), LegalizeError> {
        let (cond, operands, count) = self.plain_args(inst, op)?;
        let [first, ..] = operands;
        let src = if op == Op::Select { ty.lane() } else { self.ty_of(first).lane() };
        self.begin_lanes(inst);
        for k in 0..ty.lanes() {
            let mut args = [0u32; 3];
            let args = args.get_mut(..count).ok_or_else(|| self.refuse(inst, "too many vector operands"))?;
            for (arg, operand) in args.iter_mut().zip(operands) {
                let lane = match self.ty_of(operand).is_vector() {
                    true => k,
                    false => 0,
                };
                *arg = self.get(operand, lane);
            }
            let value = self.lower_scalar(inst, op, flags, cond, ty.lane(), src, args)?;
            self.push_lane(value);
        }
        Ok(())
    }

    /// A vector constant: lane `k` is bits `k * w ..` of its little-endian words.
    fn vconst(&mut self, inst: usize, ty: Ty) -> Result<(), LegalizeError> {
        let lane = ty.lane();
        if lane.is_ptr() {
            return Err(self.refuse(inst, "a vector constant of pointers"));
        }
        let width = lane.bits(self.ptr_bits());
        let words = self.view.operands(inst).try_constant()
            .ok_or_else(|| self.refuse(inst, "truncated vector constant"))?;
        self.begin_lanes(inst);
        for k in 0..ty.lanes() {
            let mut bits = 0u128;
            for i in 0..width {
                let at = k * width + i;
                let word = words.get(crate::index(at / 32)).ok_or_else(|| self.refuse(inst, "short vector constant"))?;
                if (*word >> (at % 32)) & 1 == 1 {
                    bits |= 1 << i;
                }
            }
            let value = match lane.is_float() {
                true => self.fconst(lane, bits),
                false => self.iconst(lane, bits),
            };
            self.push_lane(value);
        }
        Ok(())
    }

    /// `swizzle table, index` (op.rs: "The lanes of the first vector the second's lanes index
    /// (a table lookup); 0 for one out of range"): per lane, a chain of selects over the
    /// table's lanes, starting from 0.
    fn swizzle(&mut self, inst: usize, ty: Ty) -> Result<(), LegalizeError> {
        let (table, index) = (self.word(inst, 0), self.word(inst, 1));
        let index_lane = self.ty_of(index).lane();
        let lane = ty.lane();
        if !index_lane.is_int() {
            return Err(self.refuse(inst, "a `swizzle` whose indices are not integers"));
        }
        let zero = if lane.is_float() {
            self.fconst(lane, 0)
        } else if lane.is_int() {
            self.iconst(lane, 0)
        } else {
            return Err(self.refuse(inst, "a `swizzle` of pointers"));
        };
        // iconst truncates to the index width. An unreachable entry must never
        // compare equal to a lower one (e.g. entry 2 and index 0 for i1).
        let bits = index_lane.bits(self.ptr_bits());
        let lanes = self.ty_of(table).lanes();
        let entries = if bits < u32::BITS { lanes.min(1u32 << bits) } else { lanes };
        self.begin_lanes(inst);
        for k in 0..ty.lanes() {
            let at = self.get(index, k);
            let mut picked = zero;
            for j in 0..entries {
                let j_const = self.iconst(index_lane, u128::from(j));
                let hit = self.icmp(IntCond::Eq, at, j_const);
                let entry = self.get(table, j);
                picked = self.emit(Op::Select, 0, lane, 0, &[hit, entry, picked]);
            }
            self.push_lane(picked);
        }
        Ok(())
    }

    /// The byte size of a lane of `ty` in memory; refused for `i1` lanes (bits, not bytes).
    fn lane_bytes(&self, inst: usize, ty: Ty) -> Result<u32, LegalizeError> {
        match ty.elem() {
            Scalar::I1 => Err(self.refuse(inst, "a load of a vector of `i1` (its lanes are bits)")),
            elem @ (Scalar::None | Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64 | Scalar::I128
            | Scalar::F16 | Scalar::F32 | Scalar::F64 | Scalar::F128 | Scalar::Ptr | Scalar::Tex2d
            | Scalar::Sampler | Scalar::Tlas) => Ok(elem.bits(self.ptr_bits()) / 8),
        }
    }

    /// The offset of lane `k` from an access at `offset`.
    fn lane_offset(&self, inst: usize, offset: u32, k: u32, size: u32) -> Result<(u32, u32), LegalizeError> {
        let overflow = self.refuse(inst, "a vector access whose lane offsets do not fit an `i32`");
        let from = k.checked_mul(size).ok_or(overflow)?;
        let Ok(delta) = i32::try_from(from) else { return Err(overflow) };
        let at = i32::from_ne_bytes(offset.to_ne_bytes()).checked_add(delta).ok_or(overflow)?;
        Ok((u32::from_ne_bytes(at.to_ne_bytes()), from))
    }

    /// `load <n x T>`: one load per register or scalar lane.
    pub(super) fn load(&mut self, inst: usize, flags: u8, ty: Ty, part: Ty) -> Result<(), LegalizeError> {
        if flags & Flags::VOLATILE.0 != 0 {
            return Err(self.refuse(inst, "a volatile vector access (one access may not become several)"));
        }
        let size = self.lane_bytes(inst, ty)? * part.lanes();
        let (ptr, offset) = (self.word(inst, 0), self.word(inst, 1));
        let ptr = self.get(ptr, 0);
        let attrs = *self.view.attrs.get(inst).ok_or_else(|| self.refuse(inst, "missing memory attributes"))?;
        if part.is_vector() {
            self.start_parts(inst);
        } else {
            self.begin_lanes(inst);
        }
        for k in 0..ty.lanes() / part.lanes() {
            let (at, from) = self.lane_offset(inst, offset, k, size)?;
            let lane_attrs = self.lane_attrs(attrs, from)?;
            let start = self.extra_at();
            self.push_value(ptr);
            self.push_word(at);
            let value = self.raw(Op::Load, flags, part, start, lane_attrs);
            self.push_lane(value);
        }
        Ok(())
    }

    /// `store <n x T>`: one store per register, scalar lane or packed mask word.
    pub(super) fn store(&mut self, inst: usize, flags: u8, part: Ty) -> Result<(), LegalizeError> {
        let (value, ptr, offset) = (self.word(inst, 0), self.word(inst, 1), self.word(inst, 2));
        let ty = self.ty_of(value);
        // Lane zero is the least significant bit. Sub-byte masks occupy one byte,
        // and wider masks split only at whole words on our little-endian targets.
        let (word, size, count) = if ty.elem() == Scalar::I1 {
            let bits = ty.lanes().clamp(8, 64);
            let int = Ty::int(bits).ok_or_else(|| self.refuse(inst, "unsupported packed mask width"))?;
            (Some(int), bits / 8, crate::arith::ceil_div_u32(ty.lanes(), bits))
        } else {
            (None, self.lane_bytes(inst, ty)? * part.lanes(), ty.lanes() / part.lanes())
        };
        if flags & Flags::VOLATILE.0 != 0 && count > 1 {
            return Err(self.refuse(inst, "a volatile vector access (one access may not become several)"));
        }
        let ptr = self.get(ptr, 0);
        let attrs = *self.view.attrs.get(inst).ok_or_else(|| self.refuse(inst, "missing memory attributes"))?;
        for k in 0..count {
            let (at, from) = self.lane_offset(inst, offset, k, size)?;
            let lane_attrs = self.lane_attrs(attrs, from)?;
            let lane = if let Some(int) = word {
                self.pack(inst, value, from * 8, int)?
            } else if part.is_vector() {
                self.piece(value, k)
            } else {
                self.get(value, k)
            };
            let start = self.extra_at();
            self.push_value(lane);
            self.push_value(ptr);
            self.push_word(at);
            self.raw(Op::Store, flags, Ty::NONE, start, lane_attrs);
        }
        self.count_scalarized(u32::from(!part.is_vector()));
        Ok(())
    }

    /// `bitcast` to or from a vector: lane by lane when both are vectors of one lane count,
    /// else through one integer of the whole width (at most 128 bits), lane 0 lowest.
    fn bitcast(&mut self, inst: usize, ty: Ty) -> Result<(), LegalizeError> {
        let from = self.word(inst, 0);
        let src = self.ty_of(from);
        let ptr_bits = self.ptr_bits();
        if src.is_ptr() || ty.is_ptr() {
            return Err(self.refuse(inst, "a `bitcast` of pointers"));
        }
        if src.is_vector() && ty.is_vector() && src.lanes() == ty.lanes() {
            self.begin_lanes(inst);
            for k in 0..ty.lanes() {
                let it = self.get(from, k);
                let value = match src.lane() == ty.lane() {
                    true => it,
                    false => self.emit(Op::Bitcast, 0, ty.lane(), 0, &[it]),
                };
                self.push_lane(value);
            }
            return Ok(());
        }
        let total = ty.bits(ptr_bits);
        let Some(int) = Ty::int(total) else {
            return Err(self.refuse(inst, "a `bitcast` between vector shapes of more than 128 bits"));
        };
        let whole = match src.is_vector() {
            true => self.pack(inst, from, 0, int)?,
            false => {
                let it = self.get(from, 0);
                match src.is_float() {
                    true => self.emit(Op::Bitcast, 0, int, 0, &[it]),
                    false => it,
                }
            }
        };
        if !ty.is_vector() {
            let value = match ty.is_float() {
                true => self.emit(Op::Bitcast, 0, ty, 0, &[whole]),
                false => whole,
            };
            self.set(inst, value);
            self.count_scalarized(1);
            return Ok(());
        }
        self.unpack(inst, whole, ty, int)
    }

    /// Pack up to one integer of lanes starting at `first`, lowest lane first.
    fn pack(&mut self, inst: usize, from: u32, first: u32, int: Ty) -> Result<u32, LegalizeError> {
        let src = self.ty_of(from);
        let ptr_bits = self.ptr_bits();
        let total = int.bits(ptr_bits);
        let width = src.lane().bits(ptr_bits);
        let Some(lane_int) = Ty::int(width) else {
            return Err(self.refuse(inst, "a vector whose lanes are no integer width, as one integer (a `bitcast`, an `asm!` operand)"));
        };
        let mut acc = None;
        for k in 0..(src.lanes() - first).min(total / width) {
            let mut it = self.get(from, first + k);
            if src.lane().is_float() {
                it = self.emit(Op::Bitcast, 0, lane_int, 0, &[it]);
            }
            if width < total {
                it = self.emit(Op::Zext, 0, int, 0, &[it]);
            }
            if k > 0 {
                let shift = self.iconst(int, u128::from(k * width));
                it = self.emit(Op::Shl, 0, int, 0, &[it, shift]);
            }
            acc = Some(match acc {
                None => it,
                Some(acc) => self.emit(Op::Or, 0, int, 0, &[acc, it]),
            });
        }
        acc.ok_or(self.refuse(inst, "a vector of no lanes as one integer (a `bitcast`, an `asm!` operand)"))
    }

    /// Input `inst`'s result, a vector of type `ty`, as the lanes of output integer `whole` (of
    /// type `int`, the vector's whole width): [`Out::pack`] undone.
    fn unpack(&mut self, inst: usize, whole: u32, ty: Ty, int: Ty) -> Result<(), LegalizeError> {
        let ptr_bits = self.ptr_bits();
        let total = int.bits(ptr_bits);
        let width = ty.lane().bits(ptr_bits);
        let Some(lane_int) = Ty::int(width) else {
            return Err(self.refuse(inst, "a vector whose lanes are no integer width, from one integer (a `bitcast`, an `asm!` output)"));
        };
        self.begin_lanes(inst);
        for k in 0..ty.lanes() {
            let mut it = whole;
            if k > 0 {
                let shift = self.iconst(int, u128::from(k * width));
                it = self.emit(Op::Lshr, 0, int, 0, &[whole, shift]);
            }
            if width < total {
                it = self.emit(Op::Trunc, 0, lane_int, 0, &[it]);
            }
            if ty.lane().is_float() {
                it = self.emit(Op::Bitcast, 0, ty.lane(), 0, &[it]);
            }
            self.push_lane(it);
        }
        Ok(())
    }

    /// Whether `asm` instruction `inst` takes a vector operand (mod.rs `reads_vector`).
    pub(super) fn asm_reads_vector(&self, inst: usize) -> bool {
        let view = self.view;
        let mut operands = view.operands(inst);
        operands.asm();
        operands.values().iter().any(|value| self.ty_of(value.0).is_vector())
    }

    /// An `asm` instruction with vector operands or a vector result (AArch64's `vreg` takes
    /// `i8x8`..`f64x2`, constant_time_eq's `uint8x16_t`): the block is the same with each
    /// vector as the integer of its whole width, 64 or 128 bits ([`Out::pack`] before it, lane 0
    /// lowest, as a vector register holds it, and [`Out::unpack`] after). The emitter places
    /// that integer in the vector register (blaze-emit pass/asm.rs: `ldr q` of the cell), so
    /// the block sees the vector's bytes in the register's low bits, as the Reference has it.
    /// A vector of another width, and a result holding a vector among several (mod.rs refuses
    /// it before this), are refused by name.
    fn asm(&mut self, inst: usize, ty: Ty) -> Result<(), LegalizeError> {
        let view = self.view;
        let flags = view.flags(inst).0;
        let attrs = *view.attrs.get(inst).ok_or_else(|| self.refuse(inst, "missing asm attributes"))?;
        let mut operands = view.operands(inst);
        let id = operands.asm().0;
        let inputs = operands.try_values().ok_or_else(|| self.refuse(inst, "invalid asm operands"))?;
        let whole = |out: &Self, vector: Ty| match vector.bits(out.ptr_bits()) {
            64 => Ok(Ty::I64),
            128 => Ok(Ty::I128),
            _ => Err(out.refuse(inst, "a vector `asm!` operand of other than 64 or 128 bits (a `vreg` holds a `d` or a `q`)")),
        };
        // The operands first (each pack is instructions of its own), then the block's words.
        let mut renamed = [0u32; 32];
        let Some(renamed) = renamed.get_mut(..inputs.0.len()) else {
            return Err(self.refuse(inst, "an `asm!` block of more than 32 inputs"));
        };
        for (slot, &value) in renamed.iter_mut().zip(inputs.0) {
            let vector = self.ty_of(value);
            *slot = match vector.is_vector() {
                true => {
                    let int = whole(self, vector)?;
                    self.pack(inst, value, 0, int)?
                }
                false => self.get(value, 0),
            };
        }
        let result = match ty.is_vector() {
            true => whole(self, ty)?,
            false => ty,
        };
        let start = self.extra_at();
        self.push_word(id);
        let Ok(count) = u32::try_from(renamed.len()) else {
            return Err(LegalizeError::Full { table: "asm operands" });
        };
        self.push_word(count);
        for &value in renamed.iter() {
            self.push_value(value);
        }
        let made = self.raw(Op::Asm, flags, result, start, attrs);
        match ty.is_vector() {
            true => self.unpack(inst, made, ty, result)?,
            false => self.set(inst, made),
        }
        self.count_scalarized(1);
        Ok(())
    }

    #[inline]
    fn sha_bin(&mut self, op: Op, a: u32, b: u32) -> u32 {
        self.emit(op, 0, Ty::I32, 0, &[a, b])
    }

    #[inline]
    fn sha_ror(&mut self, x: u32, n: u32) -> u32 {
        let by = self.iconst(Ty::I32, u128::from(n));
        self.sha_bin(Op::Rotr, x, by)
    }

    fn sha_big_sigma(&mut self, x: u32, [r0, r1, r2]: [u32; 3]) -> u32 {
        let a = self.sha_ror(x, r0);
        let b = self.sha_ror(x, r1);
        let c = self.sha_ror(x, r2);
        let ab = self.sha_bin(Op::Xor, a, b);
        self.sha_bin(Op::Xor, ab, c)
    }

    fn sha_small_sigma(&mut self, x: u32, r0: u32, r1: u32, shift: u32) -> u32 {
        let a = self.sha_ror(x, r0);
        let b = self.sha_ror(x, r1);
        let by = self.iconst(Ty::I32, u128::from(shift));
        let c = self.sha_bin(Op::Lshr, x, by);
        let ab = self.sha_bin(Op::Xor, a, b);
        self.sha_bin(Op::Xor, ab, c)
    }

    fn sha_lanes(&mut self, v: u32) -> [u32; 4] {
        [self.get(v, 0), self.get(v, 1), self.get(v, 2), self.get(v, 3)]
    }

    /// Scalarizes ARMv8 SHA-256 `target_intrinsic` ops (`llvm.aarch64.crypto.sha256{h,h2,su0,su1}`
    /// and `blaze.a64.sha256{h,h2,su0,su1}`) into exact ARM ARM scalar lane ops when legalizing
    /// vectors for the Reference tier or the LIR evaluator.
    fn sha256_target_intrinsic(&mut self, inst: usize, ty: Ty) -> Result<(), LegalizeError> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Kind {
            H,
            H2,
            Su0,
            Su1,
        }
        let (kind, [arg0, arg1, arg2]) = {
            let mut o = self.view.operands(inst);
            let name = self.view.intrinsic_name(o.intrinsic());
            let kind = match name {
                b"llvm.aarch64.crypto.sha256h" | b"blaze.a64.sha256h" => Kind::H,
                b"llvm.aarch64.crypto.sha256h2" | b"blaze.a64.sha256h2" => Kind::H2,
                b"llvm.aarch64.crypto.sha256su0" | b"blaze.a64.sha256su0" => Kind::Su0,
                b"llvm.aarch64.crypto.sha256su1" | b"blaze.a64.sha256su1" => Kind::Su1,
                _ => {
                    return Err(self.refuse(inst, "a vector `target_intrinsic` legalize does not scalarize"));
                }
            };
            let vals = o.values();
            let want = if kind == Kind::Su0 { 2 } else { 3 };
            if vals.len() != want || ty.lanes() != 4 || ty.lane() != Ty::I32 {
                return Err(self.refuse(inst, "a SHA-256 `target_intrinsic` with unexpected shape or arity"));
            }
            let mut ids = [0u32; 3];
            for (slot, v) in ids.iter_mut().zip(vals.iter()) {
                if self.ty_of(v.0) != ty {
                    return Err(self.refuse(inst, "a SHA-256 `target_intrinsic` operand not `<4 x i32>`"));
                }
                *slot = v.0;
            }
            (kind, ids)
        };

        let out = match kind {
            Kind::H | Kind::H2 => {
                let (x, y) = if kind == Kind::H { (arg0, arg1) } else { (arg1, arg0) };
                let [mut a, mut bb, mut c, mut dd] = self.sha_lanes(x);
                let [mut e, mut ff, mut g, mut h] = self.sha_lanes(y);
                let w = self.sha_lanes(arg2);
                for wk in w {
                    let fg = self.sha_bin(Op::Xor, ff, g);
                    let fge = self.sha_bin(Op::And, fg, e);
                    let ch = self.sha_bin(Op::Xor, fge, g);
                    let ab = self.sha_bin(Op::And, a, bb);
                    let a_or_b = self.sha_bin(Op::Or, a, bb);
                    let abc = self.sha_bin(Op::And, a_or_b, c);
                    let maj = self.sha_bin(Op::Or, ab, abc);
                    let s1 = self.sha_big_sigma(e, [6, 11, 25]);
                    let hs1 = self.sha_bin(Op::Add, h, s1);
                    let hs1_ch = self.sha_bin(Op::Add, hs1, ch);
                    let t = self.sha_bin(Op::Add, hs1_ch, wk);
                    let s0 = self.sha_big_sigma(a, [2, 13, 22]);
                    let s0maj = self.sha_bin(Op::Add, s0, maj);
                    let new_a = self.sha_bin(Op::Add, t, s0maj);
                    let new_e = self.sha_bin(Op::Add, t, dd);
                    (h, g, ff, e) = (g, ff, e, new_e);
                    (dd, c, bb, a) = (c, bb, a, new_a);
                }
                if kind == Kind::H { [a, bb, c, dd] } else { [e, ff, g, h] }
            }
            Kind::Su0 => {
                let dv = self.sha_lanes(arg0);
                let n0 = self.get(arg1, 0);
                let [_, d1, d2, d3] = dv;
                let t = [d1, d2, d3, n0];
                let mut res = [0u32; 4];
                for ((slot, input), d) in res.iter_mut().zip(t).zip(dv) {
                    let s = self.sha_small_sigma(input, 7, 18, 3);
                    *slot = self.sha_bin(Op::Add, s, d);
                }
                res
            }
            Kind::Su1 => {
                let [d0, d1, d2, d3] = self.sha_lanes(arg0);
                let [_, n1, n2, n3] = self.sha_lanes(arg1);
                let [m0, _, m2, m3] = self.sha_lanes(arg2);
                let mut step = |from, d, t| {
                    let s = self.sha_small_sigma(from, 17, 19, 10);
                    let sd = self.sha_bin(Op::Add, s, d);
                    self.sha_bin(Op::Add, sd, t)
                };
                let r0 = step(m2, d0, n1);
                let r1 = step(m3, d1, n2);
                [r0, r1, step(r0, d2, n3), step(r1, d3, m0)]
            }
        };

        self.begin_lanes(inst);
        for lane in out {
            self.push_lane(lane);
        }
        self.count_scalarized(1);
        Ok(())
    }
}

/// Semantics of dividing an operation, independent of target capabilities.
pub(super) enum Lowering {
    Uninit,
    Vconst,
    Splat,
    Insert,
    Extract,
    Shuffle,
    Swizzle,
    Load,
    Store,
    Bitcast,
    Bitmask,
    Asm,
    TargetIntrinsic,
    Each,
    Reduce(Op),
    Seeded(Op),
    Conditional,
    Unsupported,
}

pub(super) fn lowering(op: Op) -> Lowering {
    match op {
        Op::Uninit => Lowering::Uninit,
        Op::Vconst => Lowering::Vconst,
        Op::Splat => Lowering::Splat,
        Op::Insert => Lowering::Insert,
        Op::Extract => Lowering::Extract,
        Op::Shuffle => Lowering::Shuffle,
        Op::Swizzle => Lowering::Swizzle,
        Op::Load => Lowering::Load,
        Op::Store => Lowering::Store,
        Op::Bitcast => Lowering::Bitcast,
        Op::Bitmask => Lowering::Bitmask,
        Op::Asm => Lowering::Asm,
        Op::TargetIntrinsic => Lowering::TargetIntrinsic,
        Op::ReduceAdd => Lowering::Reduce(Op::Add),
        Op::ReduceMul => Lowering::Reduce(Op::Mul),
        Op::ReduceAnd => Lowering::Reduce(Op::And),
        Op::ReduceOr => Lowering::Reduce(Op::Or),
        Op::ReduceXor => Lowering::Reduce(Op::Xor),
        Op::ReduceUmin => Lowering::Reduce(Op::Umin),
        Op::ReduceUmax => Lowering::Reduce(Op::Umax),
        Op::ReduceSmin => Lowering::Reduce(Op::Smin),
        Op::ReduceSmax => Lowering::Reduce(Op::Smax),
        Op::ReduceFadd => Lowering::Seeded(Op::Fadd),
        Op::ReduceFmul => Lowering::Seeded(Op::Fmul),
        Op::ReduceFmin => Lowering::Reduce(Op::FminNum),
        Op::ReduceFmax => Lowering::Reduce(Op::FmaxNum),
        Op::MaskedLoad
        | Op::MaskedStore
        | Op::Gather
        | Op::Scatter => Lowering::Conditional,
        Op::Add
        | Op::Sub
        | Op::Mul
        | Op::Neg
        | Op::Udiv
        | Op::Sdiv
        | Op::Urem
        | Op::Srem
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Not
        | Op::Shl
        | Op::Lshr
        | Op::Ashr
        | Op::Rotl
        | Op::Rotr
        | Op::Umulhi
        | Op::Smulhi
        | Op::UaddSat
        | Op::SaddSat
        | Op::UsubSat
        | Op::SsubSat
        | Op::Umin
        | Op::Umax
        | Op::Smin
        | Op::Smax
        | Op::Clz
        | Op::Ctz
        | Op::Popcnt
        | Op::Bswap
        | Op::Bitrev
        | Op::Icmp
        | Op::Fcmp
        | Op::Select
        | Op::Zext
        | Op::Sext
        | Op::Trunc
        | Op::Fpext
        | Op::Fptrunc
        | Op::FptoUi
        | Op::FptoSi
        | Op::UitoFp
        | Op::SitoFp
        | Op::Fadd
        | Op::Fsub
        | Op::Fmul
        | Op::Fdiv
        | Op::Frem
        | Op::FminNum
        | Op::FmaxNum
        | Op::Fminimum
        | Op::Fmaximum
        | Op::Fcopysign
        | Op::Fneg
        | Op::Fabs
        | Op::Sqrt
        | Op::Floor
        | Op::Ceil
        | Op::Ftrunc
        | Op::Nearest
        | Op::Fround
        | Op::Fma
        | Op::Fmuladd
        | Op::Freeze => Lowering::Each,
        Op::Param
        | Op::Iconst
        | Op::IconstWide
        | Op::Fconst
        | Op::FconstWide
        | Op::Null
        | Op::UaddOverflow
        | Op::SaddOverflow
        | Op::UsubOverflow
        | Op::SsubOverflow
        | Op::UmulOverflow
        | Op::SmulOverflow
        | Op::Assume
        | Op::PtrAdd
        | Op::PtrAddr
        | Op::Expose
        | Op::FromExposed
        | Op::PtrWithAddr
        | Op::FuncAddr
        | Op::DataAddr
        | Op::TlsAddr
        | Op::SlotAddr
        | Op::SlotLive
        | Op::SlotDead
        | Op::Memcpy
        | Op::Memmove
        | Op::Memset
        | Op::Memcmp
        | Op::AtomicLoad
        | Op::AtomicStore
        | Op::AtomicRmw
        | Op::Cmpxchg
        | Op::Fence
        | Op::Call
        | Op::CallIndirect
        | Op::Project
        | Op::FrameAddress
        | Op::ReturnAddress
        | Op::StackPointer
        | Op::Jump
        | Op::Br
        | Op::Switch
        | Op::Return
        | Op::Unreachable
        | Op::Trap
        | Op::Resume
        | Op::Invoke
        | Op::InvokeIndirect
        | Op::TailCall
        | Op::TailCallIndirect
        | Op::AsmBr
        | Op::Suspend
        | Op::Cancelled
        | Op::AddrSpaceCast
        | Op::GpuBarrier
        | Op::SubgroupOp
        | Op::GpuBuiltin
        | Op::GpuDiscard
        | Op::GpuDeriv
        | Op::TexSample
        | Op::RayQuery
        | Op::DynAlloca
        | Op::StackSave
        | Op::StackRestore => Lowering::Unsupported,
    }
}
