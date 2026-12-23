//! Generated LIR functions for tests, one home (rule 30): every random LIR a test of this
//! crate or of a backend draws comes from here, each a function of one `blaze_sim` tape, so a
//! failure shrinks and replays.
//!
//! - [`flat`]: the tier fuzzer's programs (src/tiers.rs; blaze-emit's machine-code tests with
//!   [`BASELINE`]): up to 6 blocks of up to 12 operations, forward edges plus counted
//!   self-loops, every value mixed into an accumulator slot the last block returns.
//! - [`pass_input`]: the inputs of the simplify passes' soundness harness
//!   (src/simplify/sound_tests.rs): structured control flow a loop pass meets in real code
//!   (straight-line code, diamonds and triangles, top- and bottom-tested multi-block loops
//!   nested to depth 3 with `break` exits, two latches and exits passing header or body values
//!   as block arguments, bounds-checked array accesses, switch and compare-chain dispatch,
//!   values used only on edges), loads and stores to a small memory through two pointers that
//!   alias, calls to a pure and an impure callee, and integer operations with overflow, shift
//!   and division edge values. What the function does to memory and to the impure callee's
//!   trace is mixed into what it returns, so a pass that changes an effect changes the result.
//!
//! Every function is valid LIR by construction (`Builder::finish_checked`), and every run of it
//! ends: loop bounds are at most [`MOST_TRIPS`], so a nest of depth 3 runs at most
//! `MOST_TRIPS^3` iterations. A refusal is the generator's bug (its own tests,
//! `every_pass_input_verifies` and its control, in src/simplify/sound_tests.rs).
//!
//! Built in this crate's tests and under the `random` feature (a backend's tests); never in a
//! build. Every buffer is in the allocator the caller names (what `Tape::vec` hands back is
//! blaze-sim's, copied out at once).

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, cap};
use crate::{GuardedVec, guard_vec};
use blaze_sim::Tape;

use crate::{
    View,
    body::{Bodies, BodyId, Target},
    builder::{BuildError, Builder, Full, MemAttrs, Param, Variadic},
    eval::Val,
    flags::{Flags, IntCond},
    func::{Block, BlockKind, Conv, Func, RefId, RefKind, SigId, SlotKind, Value},
    op::Op,
    simplify::{SimplifyError, dce::ValFixup},
    ty::Ty,
};

// ---------------------------------------------------------------------------------------------
// The flat programs (the tier fuzzer's).
// ---------------------------------------------------------------------------------------------

/// One kind of operation [`flat`] draws for a block's body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Draw {
    Const,
    Binary,
    Unary,
    Overflow,
    Cmp,
    Select,
    Convert,
    Freeze,
    Load,
    Store,
}

/// What [`flat`] draws from: a backend's subset of LIR.
#[derive(Clone, Copy, Debug)]
pub struct Vocab {
    /// The integer types of parameters, constants and conversions.
    pub ints: &'static [Ty],
    /// The types loaded and stored.
    pub stored: &'static [Ty],
    pub binary: &'static [Op],
    pub unary: &'static [Op],
    /// The operations of a block's body, one drawn per operation.
    pub draws: &'static [Draw],
    /// The most parameters the function takes.
    pub most_params: usize,
}

/// The whole integer core: what the reference evaluator and the LIR tiers take (src/tiers.rs).
pub const FULL: Vocab = Vocab {
    ints: &[Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128],
    stored: &[Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128],
    binary: &[
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Udiv,
        Op::Sdiv,
        Op::Urem,
        Op::Srem,
        Op::And,
        Op::Or,
        Op::Xor,
        Op::Shl,
        Op::Lshr,
        Op::Ashr,
        Op::Rotl,
        Op::Rotr,
        Op::Umulhi,
        Op::Smulhi,
        Op::UaddSat,
        Op::SaddSat,
        Op::UsubSat,
        Op::SsubSat,
        Op::Umin,
        Op::Umax,
        Op::Smin,
        Op::Smax,
        Op::Add,
    ],
    unary: &[Op::Neg, Op::Not, Op::Clz, Op::Ctz, Op::Popcnt, Op::Bswap, Op::Bitrev],
    draws: &[
        Draw::Const,
        Draw::Binary,
        Draw::Unary,
        Draw::Overflow,
        Draw::Cmp,
        Draw::Select,
        Draw::Convert,
        Draw::Freeze,
        Draw::Load,
        Draw::Store,
    ],
    most_params: 3,
};

/// The baseline machine tiers' subset (blaze-emit's machine-code tests): no `i128`, no
/// overflow pairs, no rotates or high halves.
pub const BASELINE: Vocab = Vocab {
    ints: &[Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64],
    stored: &[Ty::I8, Ty::I16, Ty::I32, Ty::I64],
    binary: &[
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Udiv,
        Op::Sdiv,
        Op::Urem,
        Op::Srem,
        Op::And,
        Op::Or,
        Op::Xor,
        Op::Shl,
        Op::Lshr,
        Op::Ashr,
    ],
    unary: &[Op::Neg, Op::Not, Op::Freeze],
    draws: &[
        Draw::Const,
        Draw::Binary,
        Draw::Unary,
        Draw::Cmp,
        Draw::Select,
        Draw::Convert,
        Draw::Load,
        Draw::Load,
        Draw::Store,
    ],
    most_params: 4,
};

/// The data slot's bytes in [`flat`]'s programs.
const DATA: u32 = 32;
/// The accumulator's multiplier: odd, so a mix loses no bits of what it takes.
pub const MIX: u128 = 0x9E37_79B9_7F4A_7C15;

fn log2(bytes: u32) -> u8 {
    let [log, ..] = bytes.trailing_zeros().to_le_bytes();
    log // u32 has at most 32 trailing zeros.
}

fn draw_index(tape: &Tape, len: usize, label: &'static str) -> Result<usize, BuildError> {
    if len == 0 {
        return Err(generation_error("no candidates for index draw"));
    }
    let Ok(index) = usize::try_from(tape.below(crate::size64(len), label)) else {
        return Err(generation_error("draw exceeds index width"));
    };
    Ok(index)
}

fn word_offset(index: impl TryInto<i32>) -> Result<i32, BuildError> {
    let Ok(index) = index.try_into() else {
        return Err(generation_error("word index exceeds i32"));
    };
    index.checked_mul(8).ok_or_else(|| generation_error("word offset exceeds i32"))
}

fn draw_offset(tape: &Tape, size: u32, room: u32, label: &'static str) -> Result<i32, BuildError> {
    let slots = room.checked_div(size).filter(|&n| n != 0)
        .ok_or_else(|| generation_error("access does not fit memory slot"))?;
    let offset = u64::from(size) * tape.below(u64::from(slots), label);
    let Ok(offset) = i32::try_from(offset) else {
        return Err(generation_error("offset exceeds i32"));
    };
    Ok(offset)
}

/// Select from a nonempty set of candidates. Only the caller's explicit choice
/// of a new constant (or an empty set) should consume a constant draw.
fn select_value(tape: &Tape, pool: &[(Value, Ty)], ty: Ty, odds: u64, new_at: u64) -> Result<Option<Value>, BuildError> {
    let mut candidates = pool.iter().filter(|it| it.1 == ty);
    let count = candidates.clone().count();
    if count == 0 || tape.below(odds, "a new constant") == new_at {
        return Ok(None);
    }
    let k = draw_index(tape, count, "which value")?;
    candidates.nth(k)
        .map(|&(value, _)| Some(value))
        .ok_or_else(|| generation_error("selected value missing from typed pool"))
}

/// Builds one [`flat`] program.
struct Flat<'v, A: Allocator + Copy> {
    vocab: &'v Vocab,
    b: Builder<A, Full>,
    scratch: Alloc<'v>,
    blocks: GuardedVec<'v, Block>,
    block_params: GuardedVec<'v, GuardedVec<'v, Ty>>,
    /// Which blocks loop on themselves, by index.
    loops: GuardedVec<'v, bool>,
    /// The current block's integers: the entry's, its parameters, what it made.
    pool: GuardedVec<'v, (Value, Ty)>,
    /// What the current block made, mixed into the accumulator before it ends. Cleared as each
    /// block opens: what a terminator's arguments made after the mix is the old block's, and
    /// may not dominate the next one (src/tiers.rs keeps the first finding as a test).
    made: GuardedVec<'v, Value>,
    /// Which blocks an edge of a reached block goes to.
    reached: GuardedVec<'v, bool>,
    data: Value,
    acc: Value,
    counters: Value,
}

impl<'v, A: Allocator + Copy> Flat<'v, A> {
    fn ty(&self, tape: &Tape, label: &'static str) -> Ty {
        *tape.one_of(self.vocab.ints, label)
    }

    fn keep(&mut self, value: Value) -> Value {
        let ty = self.b.ty(value);
        self.pool.push((value, ty));
        self.made.push(value);
        value
    }

    fn constant(&mut self, tape: &Tape, ty: Ty) -> Value {
        let value = tape.u128("constant");
        let value = self.b.iconst(ty, value);
        self.keep(value)
    }

    /// A value of `ty` from the pool, or a new constant.
    fn of(&mut self, tape: &Tape, ty: Ty) -> Result<Value, BuildError> {
        match select_value(tape, &self.pool, ty, 8, 0)? {
            Some(value) => Ok(value),
            None => Ok(self.constant(tape, ty)),
        }
    }

    /// Any integer of the pool, or a new constant.
    fn any(&mut self, tape: &Tape) -> Result<Value, BuildError> {
        match self.pool.is_empty() {
            true => {
                let ty = self.ty(tape, "type");
                Ok(self.constant(tape, ty))
            }
            false => {
                let k = draw_index(tape, self.pool.len(), "which value")?;
                self.pool.get(k).map(|it| it.0)
                    .ok_or_else(|| generation_error("selected value missing from pool"))
            }
        }
    }

    fn cond(&mut self, tape: &Tape) -> Result<Value, BuildError> {
        let a = self.any(tape)?;
        let b = self.of(tape, self.b.ty(a))?;
        let cond = *tape.one_of(&IntCond::ALL, "condition");
        let cond = self.b.icmp(cond, a, b);
        Ok(self.keep(cond))
    }

    /// One operation of the block's body.
    fn op(&mut self, tape: &Tape) -> Result<(), BuildError> {
        match *tape.one_of(self.vocab.draws, "operation") {
            Draw::Const => {
                let ty = self.ty(tape, "constant type");
                self.constant(tape, ty);
            }
            Draw::Binary => {
                let op = *tape.one_of(self.vocab.binary, "binary");
                let a = self.any(tape)?;
                let ty = self.b.ty(a);
                let mut b = self.of(tape, ty)?;
                let divides = matches!(op, Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem);
                if divides && tape.below(8, "a zero divisor may stay") != 0 {
                    let one = self.b.iconst(ty, 1);
                    b = self.b.binary(Op::Or, Flags::NONE, b, one);
                }
                let value = self.b.binary(op, Flags::NONE, a, b);
                self.keep(value);
            }
            Draw::Unary => {
                let op = *tape.one_of(self.vocab.unary, "unary");
                let a = self.any(tape)?;
                let value = self.b.unary(op, Flags::NONE, a);
                self.keep(value);
            }
            Draw::Overflow => {
                let op = *tape.one_of(&OVERFLOW, "overflow");
                let a = self.any(tape)?;
                let b = self.of(tape, self.b.ty(a))?;
                let pair = self.b.overflow(op, a, b);
                let (value, flag) = (self.b.project(pair, 0), self.b.project(pair, 1));
                self.keep(value);
                self.keep(flag);
            }
            Draw::Cmp => {
                self.cond(tape)?;
            }
            Draw::Select => {
                let cond = self.of(tape, Ty::I1)?;
                let a = self.any(tape)?;
                let b = self.of(tape, self.b.ty(a))?;
                let value = self.b.select(Flags::NONE, cond, a, b);
                self.keep(value);
            }
            Draw::Convert => {
                let a = self.any(tape)?;
                let (from, to) = (self.b.ty(a), self.ty(tape, "conversion type"));
                let op = match (to.bits(64), from.bits(64)) {
                    (to, from) if to == from => return Ok(()),
                    (to, from) if to < from => Op::Trunc,
                    _ if tape.bool("sign") => Op::Sext,
                    _ => Op::Zext,
                };
                let value = self.b.convert(op, Flags::NONE, to, a);
                self.keep(value);
            }
            Draw::Freeze => {
                let a = self.any(tape)?;
                let value = self.b.unary(Op::Freeze, Flags::NONE, a);
                self.keep(value);
            }
            Draw::Load => {
                let ty = *tape.one_of(self.vocab.stored, "load type");
                let size = ty.bits(64) / 8;
                let at = draw_offset(tape, size, DATA, "load offset")?;
                let value = self.b.load(ty, Flags::NONE, self.data, at, MemAttrs::aligned(log2(size)));
                self.keep(value);
            }
            Draw::Store => {
                let ty = *tape.one_of(self.vocab.stored, "store type");
                let size = ty.bits(64) / 8;
                let value = self.of(tape, ty)?;
                let at = draw_offset(tape, size, DATA, "store offset")?;
                let attrs = MemAttrs::aligned(log2(size));
                self.b.store(Flags::NONE, value, self.data, at, attrs);
            }
        }
        Ok(())
    }

    /// Mixes what the block made into the accumulator: `acc = (acc ^ v) * MIX` for each.
    fn mix(&mut self) -> Value {
        let attrs = MemAttrs::aligned(3);
        let mut acc = self.b.load(Ty::I64, Flags::NONE, self.acc, 0, attrs);
        let mix = self.b.iconst(Ty::I64, MIX);
        for &value in self.made.iter() {
            let bits = self.b.ty(value).bits(64);
            let wide = match bits {
                64 => value,
                ..64 => self.b.convert(Op::Zext, Flags::NONE, Ty::I64, value),
                _ => self.b.convert(Op::Trunc, Flags::NONE, Ty::I64, value),
            };
            let xored = self.b.binary(Op::Xor, Flags::NONE, acc, wide);
            acc = self.b.binary(Op::Mul, Flags::NONE, xored, mix);
            if bits == 128 {
                // The high half too.
                let shift = self.b.iconst(Ty::I128, 64);
                let high = self.b.binary(Op::Lshr, Flags::NONE, value, shift);
                let high = self.b.convert(Op::Trunc, Flags::NONE, Ty::I64, high);
                let xored = self.b.binary(Op::Xor, Flags::NONE, acc, high);
                acc = self.b.binary(Op::Mul, Flags::NONE, xored, mix);
            }
        }
        self.made.clear();
        self.b.store(Flags::NONE, acc, self.acc, 0, attrs);
        acc
    }

    /// The arguments block `to` takes, from the pool.
    fn args(&mut self, tape: &Tape, to: usize) -> Result<GuardedVec<'v, Value>, BuildError> {
        let tys = self.block_params.get(to).ok_or_else(|| generation_error("missing block parameters"))?;
        let mut args = crate::scratch_vec(tys.len(), self.scratch);
        for at in 0..tys.len() {
            let ty = *self.block_params.get(to).and_then(|params| params.get(at))
                .ok_or_else(|| generation_error("missing parameter type"))?;
            let value = self.of(tape, ty)?;
            args.push(value);
        }
        Ok(args)
    }

    /// A forward target of block `from`. The first edge of a block whose next block nothing
    /// reaches yet goes there, so every block has a predecessor that is itself reached (by
    /// induction from the entry): no block is unreachable.
    fn forward(&mut self, tape: &Tape, from: usize, first: bool) -> Result<usize, BuildError> {
        let next = from.checked_add(1).ok_or_else(|| generation_error("block index overflow"))?;
        let tail = self.reached.get_mut(next..).ok_or_else(|| generation_error("missing successor list"))?;
        let delta = if first && tail.first() == Some(&false) {
            0
        } else {
            draw_index(tape, tail.len(), "target")?
        };
        *tail.get_mut(delta).ok_or_else(|| generation_error("missing successor"))? = true;
        Ok(next + delta)
    }

    fn block_id(&self, at: usize) -> Result<Block, BuildError> {
        self.blocks.get(at).copied().ok_or_else(|| generation_error("missing generated block"))
    }

    /// Block `at`, after its parameters and counter: its body and its end.
    fn block(&mut self, tape: &Tape, at: usize) -> Result<(), BuildError> {
        let last = at + 1 == self.blocks.len();
        let counted = match *self.loops.get(at).ok_or_else(|| generation_error("missing loop flag"))? {
            true => {
                let attrs = MemAttrs::aligned(3);
                let offset = word_offset(at)?;
                let count = self.b.load(Ty::I64, Flags::NONE, self.counters, offset, attrs);
                let zero = self.b.iconst(Ty::I64, 0);
                let again = self.b.icmp(IntCond::Ne, count, zero);
                let one = self.b.iconst(Ty::I64, 1);
                let less = self.b.binary(Op::Sub, Flags::NONE, count, one);
                self.b.store(Flags::NONE, less, self.counters, offset, attrs);
                Some(again)
            }
            false => None,
        };
        let ops = tape.int_in(0usize..=12, "operations");
        for _ in 0..ops {
            self.op(tape)?;
        }
        let acc = self.mix();
        if last {
            self.b.ret(&[acc]);
            return Ok(());
        }
        if let Some(again) = counted {
            // The back edge passes the block's own parameters, shuffled: what a swap is.
            let (back, on) = (self.args(tape, at)?, self.forward(tape, at, true)?);
            let forth = self.args(tape, on)?;
            let (this, next) = (self.block_id(at)?, self.block_id(on)?);
            self.b.br(Flags::NONE, again, (this, &back), (next, &forth));
            return Ok(());
        }
        // A trap only where the next block has a predecessor already.
        match tape.below(8, "terminator") {
            0 if self.reached.get(at + 1) == Some(&true) => self.b.trap(tape.int_in(0u32..=3, "trap code")),
            0..=3 => {
                let on = self.forward(tape, at, true)?;
                let args = self.args(tape, on)?;
                let target = self.block_id(on)?;
                self.b.jump((target, &args));
            }
            4..=5 => {
                let cond = self.of(tape, Ty::I1)?;
                let (a, b) = (self.forward(tape, at, true)?, self.forward(tape, at, false)?);
                let (then, otherwise) = (self.args(tape, a)?, self.args(tape, b)?);
                let targets = (self.block_id(a)?, self.block_id(b)?);
                self.b.br(Flags::NONE, cond, (targets.0, &then), (targets.1, &otherwise));
            }
            _ => {
                let ty = *tape.one_of(self.vocab.stored, "scrutinee type");
                let scrutinee = self.of(tape, ty)?;
                let default = self.forward(tape, at, true)?;
                let default_args = self.args(tape, default)?;
                let cases = tape.int_in(0usize..=3, "cases");
                let mut targets = crate::scratch_vec(cases, self.scratch);
                for case in 0..cases {
                    let on = self.forward(tape, at, false)?;
                    // Small, distinct case values, so drawn scrutinees meet them.
                    let value = u128::from(crate::size64(case)) * 3 + u128::from(tape.below(3, "case"));
                    let args = self.args(tape, on)?;
                    targets.push((value, on, args));
                }
                let mut cases: GuardedVec<'_, (u128, (Block, &[Value]))> = crate::scratch_vec(targets.len(), self.scratch);
                for (value, on, args) in targets.iter() {
                    cases.push((*value, (self.block_id(*on)?, args)));
                }
                let target = self.block_id(default)?;
                self.b.switch(scrutinee, (target, &default_args), &cases);
            }
        }
        Ok(())
    }
}

const OVERFLOW: [Op; 6] = [
    Op::UaddOverflow,
    Op::SaddOverflow,
    Op::UsubOverflow,
    Op::SsubOverflow,
    Op::UmulOverflow,
    Op::SmulOverflow,
];

/// A generated function paired with arguments allocated by the same allocator.
pub struct FlatProgram<A: Allocator> {
    func: Func<A>,
    args: cap::Vec<Val>,
}

impl<A: Allocator> FlatProgram<A> {
    pub fn func(&self) -> &Func<A> {
        &self.func
    }

    pub fn args(&self) -> &[Val] {
        self.args.as_slice()
    }

    /// Release the arguments and keep the generated function.
    pub fn into_func(mut self) -> Func<A>
    where
        A: Copy,
    {
        {
            let arena = Erased::new(self.func.allocator());
            with alloc = arena.handle() { self.args.clear_and_free() }
        }
        let empty = Func::new_in(self.func.head, *self.func.allocator());
        core::mem::replace(&mut self.func, empty)
    }
}

impl<A: Allocator> Drop for FlatProgram<A> {
    fn drop(&mut self) {
        let arena = Erased::new(self.func.allocator());
        with alloc = arena.handle() { self.args.clear_and_free() }
    }
}

/// A random program of `vocab` and the arguments of its run, each its parameter's bits; valid
/// by construction, so a refusal is the generator's bug. Up to 6 blocks of up to 12
/// operations, forward edges plus counted self-loops (a counter in a stack slot, run at most 6
/// times), every value mixed into an accumulator slot the last block returns.
pub fn flat<A: Allocator + Copy>(tape: &Tape, vocab: &Vocab, alloc: A) -> Result<FlatProgram<A>, BuildError> {
    // Switch terminators draw from stored even in a vocabulary without loads or stores.
    if vocab.ints.is_empty() || vocab.stored.is_empty() || vocab.draws.is_empty()
        || (vocab.draws.contains(&Draw::Binary) && vocab.binary.is_empty())
        || (vocab.draws.contains(&Draw::Unary) && vocab.unary.is_empty())
    {
        return Err(generation_error("empty selectable list in flat vocabulary"));
    }
    if vocab.draws.contains(&Draw::Binary) && vocab.binary.iter().any(|op| !FULL.binary.contains(op)) {
        return Err(generation_error("invalid binary integer operation in flat vocabulary"));
    }
    if vocab.draws.contains(&Draw::Unary)
        && vocab.unary.iter().any(|op| *op != Op::Freeze && !FULL.unary.contains(op))
    {
        return Err(generation_error("invalid unary integer operation in flat vocabulary"));
    }
    if vocab.most_params > usize::from(u16::MAX) {
        return Err(BuildError::Full { table: "parameters of a signature" });
    }
    for &ty in vocab.ints.iter().chain(vocab.stored) {
        let bits = ty.bits(64);
        if bits > 128 || Ty::int(bits) != Some(ty) {
            return Err(generation_error("flat values require scalar integers up to 128 bits"));
        }
    }
    if vocab.stored.iter().any(|ty| ty.bits(64) % 8 != 0) {
        return Err(generation_error("flat memory accesses require whole bytes"));
    }
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let params = tape.vec(0..=vocab.most_params, "parameters", |tape| *tape.one_of(vocab.ints, "parameter"));
    let n = tape.int_in(1usize..=6, "blocks");
    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let mut sig_params = crate::scratch_vec(params.len(), scratch);
    sig_params.extend_from_iter(params.iter().map(|&ty| Param::of(ty)));
    let sig = b.sig(Conv::C, Variadic::No, &sig_params, &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let data_slot = b.slot(DATA, 4, SlotKind::Temp);
    let acc_slot = b.slot(8, 3, SlotKind::Temp);
    let Ok(counter_bytes) = u32::try_from(word_offset(n)?) else {
        return Err(generation_error("invalid counter size"));
    };
    let counter_slot = b.slot(counter_bytes, 3, SlotKind::Temp);
    let mut blocks = crate::scratch_vec(n, scratch);
    for _ in 0..n {
        blocks.push(b.create_block(BlockKind::Normal));
    }
    let mut block_params = crate::scratch_vec(n, scratch);
    block_params.push(guard_vec(with alloc = scratch { cap::Vec::from_slice(&params) }, scratch));
    for _ in 1..n {
        let drawn = tape.vec(0..=3, "block parameters", |tape| *tape.one_of(vocab.ints, "block parameter"));
        block_params.push(guard_vec(with alloc = scratch { cap::Vec::from_slice(&drawn) }, scratch));
    }
    let mut loops = crate::scratch_vec(n, scratch);
    for at in 0..n {
        loops.push(at > 0 && at + 1 < n && tape.bool("loops"));
    }
    let mut args = guard_vec(cap::Vec::new(), scratch);
    args.try_reserve_exact(params.len()).map_err(|cause| BuildError::Allocation {
        inst: b.view().len(),
        table: "flat program arguments",
        cause,
    })?;
    for ty in params.iter() {
        let bits = ty.bits(64);
        let value = tape.u128("argument");
        args.push(Val::Int(if bits == 128 { value } else { value & ((1 << bits) - 1) }));
    }
    // The entry block: its parameters, the slots' addresses, the slots' first bytes.
    b.begin(*blocks.first().ok_or_else(|| generation_error("missing entry block"))?);
    let mut entry = crate::scratch_vec(params.len(), scratch);
    for &ty in params.iter() {
        entry.push((b.param(ty), ty));
    }
    let (data, acc, counters) = (b.slot_addr(data_slot), b.slot_addr(acc_slot), b.slot_addr(counter_slot));
    let zero = b.iconst(Ty::I64, 0);
    for at in 0..DATA / 8 {
        b.store(Flags::NONE, zero, data, word_offset(at)?, MemAttrs::aligned(3));
    }
    b.store(Flags::NONE, zero, acc, 0, MemAttrs::aligned(3));
    for at in 0..n {
        let count = b.iconst(Ty::I64, u128::from(tape.int_in(0u64..=5, "loop count")));
        b.store(Flags::NONE, count, counters, word_offset(at)?, MemAttrs::aligned(3));
    }
    let mut reached = crate::scratch_vec(n, scratch);
    reached.extend_from_iter((0..n).map(|at| at == 0));
    let mut g = Flat {
        vocab,
        b,
        scratch,
        blocks,
        block_params,
        loops,
        pool: entry,
        made: guard_vec(cap::Vec::new(), scratch),
        reached,
        data,
        acc,
        counters,
    };
    g.made.extend_from_iter(g.pool.iter().map(|it| it.0));
    g.block(tape, 0)?;
    // What the entry block made dominates every block after it.
    let entry_len = g.pool.len();
    for at in 1..n {
        let block = g.block_id(at)?;
        g.b.begin(block);
        g.pool.truncate(entry_len);
        g.made.clear();
        let params = g.block_params.get(at).ok_or_else(|| generation_error("missing block parameters"))?;
        for &ty in params.iter() {
            let value = g.b.param(ty);
            g.pool.push((value, ty));
            g.made.push(value);
        }
        g.block(tape, at)?;
    }
    if !g.reached.iter().all(|&it| it) {
        return Err(generation_error("a block no edge reaches"));
    }
    let func = g.b.finish_checked()?;
    let args = {
        let out_arena = Erased::new(func.allocator());
        with alloc = out_arena.handle() {
            cap::Vec::try_from_slice(args.as_slice()).map_err(|cause| BuildError::Allocation {
                inst: func.view().len(),
                table: "flat program arguments",
                cause,
            })?
        }
    };
    Ok(FlatProgram { func, args })
}

// ---------------------------------------------------------------------------------------------
// The pass inputs (the soundness harness's).
// ---------------------------------------------------------------------------------------------

/// The parameters of every [`pass_input`] function: `f(n: i64, x: i64, y: i32) -> i64`.
pub const PASS_PARAMS: [Ty; 3] = [Ty::I64, Ty::I64, Ty::I32];
/// The most iterations one loop of a [`pass_input`] runs: every bound is `umin(n, c)`, a
/// constant or an enclosing loop's counter, each at most this.
pub const MOST_TRIPS: u64 = 7;
/// The function under test, as the evaluator names it (`eval::run_in`'s root).
pub const ROOT: BodyId = BodyId([0; 32]);
/// The pure callee `pure(a: i64, b: i64) -> i64 = ((a * 3) ^ b) + 1`.
pub const PURE: BodyId = BodyId([1; 32]);
/// The impure callee `log(p: ptr, x: i64) -> i64`: `old = *p; *p = (old ^ x) * MIX; old`.
pub const LOG: BodyId = BodyId([2; 32]);
/// The reference rows of the two callees in every [`pass_input`] function.
pub const PURE_REF: RefId = RefId(0);
pub const LOG_REF: RefId = RefId(1);
/// The memory every load and store of a [`pass_input`] reaches: `mem` and `alias = mem + 8`.
const MEM_BYTES: u32 = 64;
/// The bounds-checked array's elements, each an `i64`.
const ARR_LEN: u32 = 8;
/// The most dynamic part of an address into `mem` (`(v & 3) * 8`).
const MOST_DYNAMIC: u32 = 24;

/// One generated function and the callees its calls reach.
pub struct PassInput<A: Allocator> {
    pub func: Func<A>,
    pub pure: Func<A>,
    pub log: Func<A>,
}

impl<A: Allocator> PassInput<A> {
    /// The callees, for `eval::run_calls_in`.
    pub fn callees(&self) -> Callees<'_> {
        Callees { pure: self.pure.view(), log: self.log.view() }
    }
}

/// What a [`pass_input`]'s calls run: [`PURE_REF`] and [`LOG_REF`], from any body.
#[derive(Clone, Copy)]
pub struct Callees<'a> {
    pub pure: View<'a>,
    pub log: View<'a>,
}

impl Bodies for Callees<'_> {
    fn callee(&self, _from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        match reference.0 {
            0 => Some((PURE, self.pure)),
            1 => Some((LOG, self.log)),
            _ => None,
        }
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        self.callee(from, reference).map(|(id, _)| Target::Func(id))
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        if id == PURE {
            Some(self.pure)
        } else if id == LOG {
            Some(self.log)
        } else {
            None
        }
    }
}

/// The argument vectors a harness runs every [`pass_input`] on: zero, one, small counts, a
/// bound's edge (7, 8), sign and width boundaries and the largest values, crossed so `n`, `x`
/// and `y` meet different ones.
pub fn pass_args() -> [[Val; 3]; 10] {
    const WORDS: [u128; 10] = [0, 1, 2, 3, 7, 8, 0x7f, 0x8000_0000, (1u128 << 64) - 1, 1 << 63];
    let [a, b, c, d, e, f, g, h, i, j] = WORDS;
    // For row k, use (3k + 1) mod 10 and (7k + 5) mod 10 for x and y.
    [
        (a, b, f), (b, e, c), (c, h, j), (d, a, g), (e, d, d),
        (f, g, a), (g, j, h), (h, c, e), (i, f, b), (j, i, i),
    ].map(|(n, x, y)| [Val::Int(n), Val::Int(x), Val::Int(y & 0xffff_ffff)])
}

blaze_sim::points! {
    /// The shapes [`pass_input`] makes, each noted on the tape where it is built, so a test can
    /// require that its cases met every one (`Config::must_reach_points(<Shape as Point>::IDS)`).
    pub enum Shape {
        /// An `if`/`else` joining in a block that takes the result and an edge-only value.
        Diamond,
        /// An `if` with no `else`: one edge goes straight to the join.
        Triangle,
        /// `while i < bound { .. }`: the header tests, the body is one or more blocks.
        TopTestedLoop,
        /// `do { .. } while i < bound`: the latch tests.
        BottomTestedLoop,
        /// A loop inside two others.
        DepthThree,
        /// A `break` out of a loop body, carrying a body value as a block argument.
        Break,
        /// A loop with two latches.
        TwoLatches,
        /// A loop whose header passes a second carried value.
        Carried,
        /// A carried value passed back unchanged: an invariant parameter, a copy.
        InvariantCarried,
        /// A branch on a constant.
        ConstantCondition,
        /// A join whose parameter gets the same value on every edge.
        SameOnEveryEdge,
        /// A loop's value reaching the code after it as the exit's block argument.
        ExitArgument,
        /// A header value read as an operand of the exit block.
        ExitOperand,
        /// A header value passed on the exit block's own `jump` (the `rotate_loops` shape of
        /// 2026-11-28).
        ExitJumpArgument,
        /// `if idx < 8 { arr[idx] } else { trap }`.
        CheckedAccess,
        /// A checked access whose index is not masked into bounds.
        UncheckedIndex,
        /// A `switch` dispatch.
        Switch,
        /// A dispatch as a chain of `br (s == k)`.
        CompareChain,
        /// A call of the pure callee.
        PureCall,
        /// A call of the impure callee into its trace.
        ImpureCall,
        /// A call of the impure callee into `mem`, which aliases the function's accesses.
        ImpureCallIntoMemory,
        /// A value made in one block and passed only on the edge to the next.
        EdgeHop,
        /// An access through `alias` (`mem + 8`).
        AliasAccess,
        /// An access at a run-time offset.
        DynamicOffset,
        /// An `i128` value.
        Wide,
        /// Non-entry blocks permuted out of RPO so dominating defs sit at higher block indices.
        NonRpoLayout,
        /// A narrow-integer (`i1`/`i8`/`i16`) bitwise or additive reduction in a diamond or loop.
        NarrowBitwiseReduction,
        /// A `switch` or compare chain on a narrow (`i1`/`i8`/`i16`) scrutinee.
        NarrowSwitch,
        /// A dense `switch` with 4 to 8 cases.
        DenseSwitch8,
        /// An indirect call (`func_addr` + `call_indirect`) to the pure callee.
        IndirectCall,
    }
}

/// Integer types of the straight-line operations (including `i1` so strength reduction, constant
/// masking, and narrow bitwise folds are directly exercised). `i64` twice: the loops' and the
/// result's type, which most values should meet.
const PASS_INTS: [Ty; 7] = [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I64, Ty::I128];

/// The alignment an access of `size` bytes into `mem` claims: its size, at most 8 (`alias` and
/// the dynamic offsets are 8-aligned only).
fn mem_align(size: u32) -> MemAttrs {
    MemAttrs::aligned(log2(size).min(3))
}
const PASS_BINARY: [Op; 21] = [
    Op::Add,
    Op::Sub,
    Op::Mul,
    Op::And,
    Op::Or,
    Op::Xor,
    Op::Shl,
    Op::Lshr,
    Op::Ashr,
    Op::Udiv,
    Op::Sdiv,
    Op::Urem,
    Op::Srem,
    Op::Rotl,
    Op::Umin,
    Op::Smax,
    Op::UaddSat,
    Op::SsubSat,
    Op::Umulhi,
    Op::Add,
    Op::Xor,
];

fn pass_sigs<A: Allocator + Copy>(b: &mut Builder<A, Full>) -> (SigId, SigId) {
    let pure = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let log = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    (pure, log)
}

/// `pure(a, b) = ((a * 3) ^ b) + 1`.
fn pure_callee<A: Allocator + Copy>(alloc: A) -> Result<Func<A>, BuildError> {
    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let (sig, _) = pass_sigs(&mut b);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I64), b.param(Ty::I64));
    let three = b.iconst(Ty::I64, 3);
    let t = b.binary(Op::Mul, Flags::NONE, x, three);
    let u = b.binary(Op::Xor, Flags::NONE, t, y);
    let one = b.iconst(Ty::I64, 1);
    let r = b.binary(Op::Add, Flags::NONE, u, one);
    b.ret(&[r]);
    b.finish_checked()
}

/// `log(p, x)`: `old = *p; *p = (old ^ x) * MIX; old`: the trace of its calls, in order, is
/// what `*p` holds after them.
fn log_callee<A: Allocator + Copy>(alloc: A) -> Result<Func<A>, BuildError> {
    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let (_, sig) = pass_sigs(&mut b);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (p, x) = (b.param(Ty::PTR), b.param(Ty::I64));
    let old = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
    let t = b.binary(Op::Xor, Flags::NONE, old, x);
    let mix = b.iconst(Ty::I64, MIX);
    let new = b.binary(Op::Mul, Flags::NONE, t, mix);
    b.store(Flags::NONE, new, p, 0, MemAttrs::aligned(3));
    b.ret(&[old]);
    b.finish_checked()
}

/// Builds one [`pass_input`].
struct Structured<'t, A: Allocator + Copy> {
    tape: &'t Tape,
    b: Builder<A, Full>,
    /// The values that dominate the point being built, with their types. A region that
    /// branches truncates it back on leaving: what it made does not dominate its join.
    pool: GuardedVec<'t, (Value, Ty)>,
    /// The running `i64` result: every region takes it and hands on its successor.
    acc: Value,
    /// The entry's pointers, which dominate every block: `mem` and `alias` (`mem + 8`, the
    /// same bytes), the bounds-checked `arr` and the impure callee's `trace`.
    mem: Value,
    alias: Value,
    arr: Value,
    trace: Value,
    /// `i64` values a loop may run below: the entry's `umin(n, c)` and constants, and every
    /// enclosing loop's counter (a triangular nest).
    bounds: GuardedVec<'t, Value>,
    /// Out-of-bounds blocks, filled after the return: each takes the index and traps.
    cold: GuardedVec<'t, Block>,
    /// Regions left to draw: bounds the function's size.
    regions: u32,
    pure_sig: SigId,
    log_sig: SigId,
}

impl<A: Allocator + Copy> Structured<'_, A> {
    fn keep(&mut self, value: Value) -> Value {
        let ty = self.b.ty(value);
        self.pool.push((value, ty));
        value
    }

    /// A constant of `ty`, often an edge value: 0, 1, all ones, the sign bit, the largest
    /// signed, or a shift amount at the width's edge.
    fn constant(&mut self, ty: Ty) -> Value {
        let bits = ty.bits(64);
        let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
        let value = match self.tape.below(10, "constant kind") {
            0 => 0,
            1 => 1,
            2 => mask,
            3 => 1u128 << (bits - 1),
            4 => mask >> 1,
            5 => u128::from(bits - 1),
            6 => u128::from(bits),
            7 => u128::from(bits + 1),
            _ => self.tape.u128("constant") & mask,
        };
        self.b.iconst(ty, value & mask)
    }

    /// A value of `ty` from the pool, or a new constant.
    fn of(&mut self, ty: Ty) -> Result<Value, BuildError> {
        match select_value(self.tape, &self.pool, ty, 6, 5)? {
            Some(value) => Ok(value),
            None => Ok(self.constant(ty)),
        }
    }

    fn int_ty(&self, label: &'static str) -> Ty {
        let ty = *self.tape.one_of(&PASS_INTS, label);
        if ty == Ty::I128 {
            self.tape.reach(Shape::Wide);
        }
        ty
    }

    /// `v` as an `i64`: zero- or sign-extended, itself, or (an `i128`) its low half.
    fn widen(&mut self, v: Value) -> Value {
        match self.b.ty(v).bits(64) {
            64 => v,
            65.. => self.b.convert(Op::Trunc, Flags::NONE, Ty::I64, v),
            _ if self.tape.coin("sign-extend") => self.b.convert(Op::Sext, Flags::NONE, Ty::I64, v),
            _ => self.b.convert(Op::Zext, Flags::NONE, Ty::I64, v),
        }
    }

    /// `acc = (acc ^ widen(v)) * MIX`, and the high half of an `i128` too.
    fn mix(&mut self, v: Value) {
        let wide = self.widen(v);
        self.mix_word(wide);
        if self.b.ty(v).bits(64) > 64 {
            let shift = self.b.iconst(Ty::I128, 64);
            let high = self.b.binary(Op::Lshr, Flags::NONE, v, shift);
            let high = self.b.convert(Op::Trunc, Flags::NONE, Ty::I64, high);
            self.mix_word(high);
        }
    }

    fn mix_word(&mut self, wide: Value) {
        let xored = self.b.binary(Op::Xor, Flags::NONE, self.acc, wide);
        let mix = self.b.iconst(Ty::I64, MIX);
        self.acc = self.b.binary(Op::Mul, Flags::NONE, xored, mix);
    }

    fn cond(&mut self) -> Result<Value, BuildError> {
        let ty = self.int_ty("compared type");
        let (a, b) = (self.of(ty)?, self.of(ty)?);
        let cond = *self.tape.one_of(&IntCond::ALL, "condition");
        let c = self.b.icmp(cond, a, b);
        Ok(self.keep(c))
    }

    /// An address into `mem` or `alias` for an access of `size` bytes and its constant
    /// offset; the two bases are the same bytes 8 apart, and a dynamic part `(v & 3) * 8` may
    /// make two accesses meet only at run time.
    fn address(&mut self, size: u32) -> Result<(Value, i32), BuildError> {
        let (base, room) = match self.tape.coin("through the alias") {
            false => (self.mem, MEM_BYTES),
            true => {
                self.tape.reach(Shape::AliasAccess);
                (self.alias, MEM_BYTES - 8)
            }
        };
        let offset = draw_offset(self.tape, size, room - MOST_DYNAMIC, "offset")?;
        let base = match self.tape.coin("a dynamic offset") {
            false => base,
            true => {
                self.tape.reach(Shape::DynamicOffset);
                let v = self.of(Ty::I64)?;
                let three = self.b.iconst(Ty::I64, 3);
                let low = self.b.binary(Op::And, Flags::NONE, v, three);
                let eight = self.b.iconst(Ty::I64, 8);
                let off = self.b.binary(Op::Mul, Flags::NONE, low, eight);
                self.b.ptr_add(Flags::NONE, base, off)
            }
        };
        Ok((base, offset))
    }

    /// One straight-line operation.
    fn op(&mut self) -> Result<(), BuildError> {
        match self.tape.below(10, "operation") {
            0 => {
                let ty = self.int_ty("binary type");
                let op = *self.tape.one_of(&PASS_BINARY, "binary");
                let a = self.of(ty)?;
                let mut b = if self.tape.below(8, "self-operand") == 0 { a } else { self.of(ty)? };
                let divides = matches!(op, Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem);
                if divides && self.tape.below(8, "a zero divisor may stay") != 7 {
                    let one = self.b.iconst(ty, 1);
                    b = self.b.binary(Op::Or, Flags::NONE, b, one);
                }
                let v = self.b.binary(op, Flags::NONE, a, b);
                self.keep(v);
                self.mix(v);
            }
            1 => {
                let ty = self.int_ty("unary type");
                let op = *self.tape.one_of(&[Op::Neg, Op::Not, Op::Clz, Op::Ctz, Op::Popcnt, Op::Bswap], "unary");
                let a = self.of(ty)?;
                let v = self.b.unary(op, Flags::NONE, a);
                self.keep(v);
                self.mix(v);
            }
            2 => {
                let ty = self.int_ty("overflow type");
                let op = *self.tape.one_of(&OVERFLOW, "overflow");
                let (a, b) = (self.of(ty)?, self.of(ty)?);
                let pair = self.b.overflow(op, a, b);
                let (value, flag) = (self.b.project(pair, 0), self.b.project(pair, 1));
                self.keep(value);
                self.keep(flag);
                self.mix(flag);
            }
            3 => {
                let c = self.cond()?;
                let ty = self.int_ty("selected type");
                let (a, b) = (self.of(ty)?, self.of(ty)?);
                let v = self.b.select(Flags::NONE, c, a, b);
                self.keep(v);
                self.mix(v);
            }
            4 => {
                let from = self.int_ty("converted type");
                let to = self.int_ty("conversion type");
                let a = self.of(from)?;
                let op = match (to.bits(64), from.bits(64)) {
                    (to, from) if to == from => return Ok(()),
                    (to, from) if to < from => Op::Trunc,
                    _ if self.tape.coin("sign") => Op::Sext,
                    _ => Op::Zext,
                };
                let v = self.b.convert(op, Flags::NONE, to, a);
                self.keep(v);
            }
            5 | 6 => {
                let raw_ty = self.int_ty("load type");
                let ty = if raw_ty == Ty::I1 { Ty::I8 } else { raw_ty };
                let size = ty.bits(64) / 8;
                let (ptr, offset) = self.address(size)?;
                let v = self.b.load(ty, Flags::NONE, ptr, offset, mem_align(size));
                self.keep(v);
                self.mix(v);
            }
            7 | 8 => {
                let raw_ty = self.int_ty("store type");
                let ty = if raw_ty == Ty::I1 { Ty::I8 } else { raw_ty };
                let size = ty.bits(64) / 8;
                let v = if self.tape.coin("store the running result") && ty == Ty::I64 {
                    self.acc
                } else {
                    self.of(ty)?
                };
                let (ptr, offset) = self.address(size)?;
                self.b.store(Flags::NONE, v, ptr, offset, mem_align(size));
            }
            _ => {
                let c = self.cond()?;
                self.mix(c);
            }
        }
        Ok(())
    }

    fn straight(&mut self) -> Result<(), BuildError> {
        let ops = self.tape.int_in(0usize..=6, "operations");
        for _ in 0..ops {
            self.op()?;
        }
        Ok(())
    }

    /// One to three regions in sequence.
    fn seq(&mut self, depth: u32) -> Result<(), BuildError> {
        let n = self.tape.int_in(1usize..=3, "regions");
        for _ in 0..n {
            self.region(depth)?;
        }
        Ok(())
    }

    /// One region at loop depth `depth`: it starts and ends in the block being built, taking
    /// `acc` and leaving its successor in `acc`.
    fn region(&mut self, depth: u32) -> Result<(), BuildError> {
        if self.regions == 0 {
            return self.straight();
        }
        self.regions -= 1;
        match self.tape.below(9, "region") {
            1 => self.diamond(depth),
            2 if depth < 3 => self.top_tested_loop(depth),
            3 if depth < 3 => self.bottom_tested_loop(depth),
            4 => self.checked_access(),
            5 => self.dispatch(depth),
            6 => self.calls(),
            7 => self.edge_hop(),
            _ => self.straight(),
        }
    }

    /// A value made here and used only as a block argument of the edge that follows.
    fn edge_value(&mut self) -> Result<Value, BuildError> {
        let a = self.of(Ty::I64)?;
        let k = self.constant(Ty::I64);
        let op = *self.tape.one_of(&[Op::Add, Op::Xor, Op::Mul, Op::Sub], "edge value op");
        Ok(self.b.binary(op, Flags::NONE, a, k))
    }

    /// `if c { .. } else { .. }` (or a triangle with no else) joining in `join(acc, v)`, `v` a
    /// value each side passes only on its edge.
    fn diamond(&mut self, depth: u32) -> Result<(), BuildError> {
        let c = match self.tape.below(6, "a constant condition") {
            0 => {
                self.tape.reach(Shape::ConstantCondition);
                let taken = u128::from(self.tape.coin("the constant"));
                self.b.iconst(Ty::I1, taken)
            }
            _ => self.cond()?,
        };
        let triangle = self.tape.coin("a triangle");
        self.tape.reach(if triangle { Shape::Triangle } else { Shape::Diamond });
        if self.tape.below(3, "narrow bitwise reduction diamond") == 0 {
            self.tape.reach(Shape::NarrowBitwiseReduction);
            let rty = *self.tape.one_of(&[Ty::I1, Ty::I8, Ty::I16], "narrow reduction type");
            let rop = *self.tape.one_of(&[Op::And, Op::Or, Op::Xor, Op::Add], "narrow reduction op");
            let acc0_n = self.of(rty)?;
            let then = self.b.create_block(BlockKind::Normal);
            let join = self.b.create_block(BlockKind::Normal);
            let mark = self.pool.len();
            if triangle {
                self.b.br(Flags::NONE, c, (then, &[]), (join, &[acc0_n]));
                self.b.begin(then);
                let rhs = self.of(rty)?;
                let upd = self.b.binary(rop, Flags::NONE, acc0_n, rhs);
                self.b.jump((join, &[upd]));
                self.pool.truncate(mark);
            } else {
                let other = self.b.create_block(BlockKind::Normal);
                self.b.br(Flags::NONE, c, (then, &[]), (other, &[]));
                self.b.begin(then);
                let rhs1 = self.of(rty)?;
                let upd1 = self.b.binary(rop, Flags::NONE, acc0_n, rhs1);
                self.b.jump((join, &[upd1]));
                self.pool.truncate(mark);
                self.b.begin(other);
                let rhs2 = self.of(rty)?;
                let upd2 = self.b.binary(rop, Flags::NONE, acc0_n, rhs2);
                self.b.jump((join, &[upd2]));
                self.pool.truncate(mark);
            }
            self.b.begin(join);
            let joined = self.b.param(rty);
            self.keep(joined);
            self.mix(joined);
            return Ok(());
        }
        // One value made before the branch passed by every edge into the join: a parameter
        // that is a copy.
        let shared = match self.tape.below(4, "one value on every edge") {
            0 => {
                self.tape.reach(Shape::SameOnEveryEdge);
                Some(self.edge_value()?)
            }
            _ => None,
        };
        let then = self.b.create_block(BlockKind::Normal);
        let other = (!triangle).then(|| self.b.create_block(BlockKind::Normal));
        let join = self.b.create_block(BlockKind::Normal);
        let (mark, acc0) = (self.pool.len(), self.acc);
        match other {
            Some(other) => self.b.br(Flags::NONE, c, (then, &[]), (other, &[])),
            None => {
                let v = match shared {
                    Some(v) => v,
                    None => self.edge_value()?,
                };
                self.b.br(Flags::NONE, c, (then, &[]), (join, &[acc0, v]));
            }
        }
        for arm in [Some(then), other].into_iter().flatten() {
            self.b.begin(arm);
            match self.tape.coin("a nested region") {
                true => self.region(depth)?,
                false => self.straight()?,
            }
            let v = match shared {
                Some(v) => v,
                None => self.edge_value()?,
            };
            self.b.jump((join, &[self.acc, v]));
            self.pool.truncate(mark);
            self.acc = acc0;
        }
        self.b.begin(join);
        self.acc = self.b.param(Ty::I64);
        let v = self.b.param(Ty::I64);
        if self.tape.coin("the joined value is read") {
            self.keep(v);
            self.mix(v);
        }
        Ok(())
    }

    /// Notes a loop of `kind` at `depth` whose value leaves it by `exit_style`.
    fn loop_shape(&self, kind: Shape, depth: u32, exit_style: u64) {
        self.tape.reach(kind);
        if depth == 2 {
            self.tape.reach(Shape::DepthThree);
        }
        self.tape.reach(match exit_style {
            0 => Shape::ExitArgument,
            1 => Shape::ExitOperand,
            _ => Shape::ExitJumpArgument,
        });
    }

    /// A loop bound: an entry `umin(n, c)` or constant, or an enclosing loop's counter.
    fn bound(&mut self) -> Result<Value, BuildError> {
        let k = draw_index(self.tape, self.bounds.len(), "bound")?;
        self.bounds.get(k).copied().ok_or_else(|| generation_error("missing loop bound"))
    }

    /// `while i < bound { body; i += 1 }` over `header(i, acc[, c])`: a multi-block body
    /// (nested regions, loops to depth 3), one or two latches or a `break` exit carrying a body
    /// value, and an exit that takes the header's `acc` as an argument, reads it as an operand,
    /// or passes it on its own `jump` (the `rotate_loops` shape of 2026-11-28).
    fn top_tested_loop(&mut self, depth: u32) -> Result<(), BuildError> {
        let bound = self.bound()?;
        let shape = self.tape.below(3, "loop shape: plain, break, two latches");
        let exit_style = self.tape.below(3, "exit: argument, operand, jump argument");
        let carried = self.tape.coin("a second carried value");
        self.loop_shape(Shape::TopTestedLoop, depth, exit_style);
        match shape {
            1 => self.tape.reach(Shape::Break),
            2 => self.tape.reach(Shape::TwoLatches),
            _ => {}
        }
        if carried {
            self.tape.reach(Shape::Carried);
        }
        let narrow_carried = carried && self.tape.coin("narrow carried reduction");
        let cty = if narrow_carried {
            self.tape.reach(Shape::NarrowBitwiseReduction);
            *self.tape.one_of(&[Ty::I1, Ty::I8, Ty::I16], "narrow carried type")
        } else {
            Ty::I64
        };
        let header = self.b.create_block(BlockKind::Normal);
        let body = self.b.create_block(BlockKind::Normal);
        let exit = self.b.create_block(BlockKind::Normal);
        let brk = (shape == 1).then(|| self.b.create_block(BlockKind::Normal));
        let join = self.b.create_block(BlockKind::Normal);
        let (mark, bounds_mark) = (self.pool.len(), self.bounds.len());
        let zero = self.b.iconst(Ty::I64, 0);
        let c0 = self.of(cty)?;
        match carried {
            true => self.b.jump((header, &[zero, self.acc, c0])),
            false => self.b.jump((header, &[zero, self.acc])),
        }

        self.b.begin(header);
        let i = self.b.param(Ty::I64);
        let a = self.b.param(Ty::I64);
        let c = carried.then(|| self.b.param(cty));
        self.keep(i);
        self.keep(a);
        let keep = self.b.icmp(IntCond::Ult, i, bound);
        match exit_style {
            0 => self.b.br(Flags::NONE, keep, (body, &[]), (exit, &[a])),
            _ => self.b.br(Flags::NONE, keep, (body, &[]), (exit, &[])),
        }
        let header_mark = self.pool.len();

        self.b.begin(body);
        self.acc = a;
        self.bounds.push(i);
        self.seq(depth + 1)?;
        // The carried value changes each iteration, or (an invariant parameter, a copy of its
        // entry value) is passed back as it came.
        let c2 = match c {
            Some(c) if self.tape.coin("the carried value is invariant") => {
                self.tape.reach(Shape::InvariantCarried);
                Some(c)
            }
            Some(c) if cty == Ty::I64 => Some(self.b.binary(Op::Xor, Flags::NONE, c, self.acc)),
            Some(c) => {
                let rop = *self.tape.one_of(&[Op::And, Op::Or, Op::Xor, Op::Add], "narrow carried op");
                let rhs = self.b.convert(Op::Trunc, Flags::NONE, cty, self.acc);
                Some(self.b.binary(rop, Flags::NONE, c, rhs))
            }
            None => None,
        };
        let one = self.b.iconst(Ty::I64, 1);
        let back = |builder: &mut Builder<A, Full>, acc: Value, i2: Value| match c2 {
            Some(c2) => builder.jump((header, &[i2, acc, c2])),
            None => builder.jump((header, &[i2, acc])),
        };
        match brk {
            Some(brk) => {
                let seven = self.b.iconst(Ty::I64, 7);
                let three = self.b.iconst(Ty::I64, 3);
                let low = self.b.binary(Op::And, Flags::NONE, self.acc, seven);
                let out = self.b.icmp(IntCond::Eq, low, three);
                let latch = self.b.create_block(BlockKind::Normal);
                self.b.br(Flags::NONE, out, (brk, &[self.acc]), (latch, &[]));
                self.b.begin(latch);
                let i2 = self.b.binary(Op::Add, Flags::NONE, i, one);
                back(&mut self.b, self.acc, i2);
            }
            None if shape == 2 => {
                let bit = self.b.binary(Op::And, Flags::NONE, i, one);
                let odd = self.b.icmp(IntCond::Eq, bit, one);
                let (first, second) = (self.b.create_block(BlockKind::Normal), self.b.create_block(BlockKind::Normal));
                self.b.br(Flags::NONE, odd, (first, &[]), (second, &[]));
                self.b.begin(first);
                let i2 = self.b.binary(Op::Add, Flags::NONE, i, one);
                back(&mut self.b, self.acc, i2);
                self.b.begin(second);
                let i2 = self.b.binary(Op::Add, Flags::NONE, i, one);
                let u = self.b.binary(Op::Xor, Flags::NONE, self.acc, one);
                back(&mut self.b, u, i2);
            }
            None => {
                let i2 = self.b.binary(Op::Add, Flags::NONE, i, one);
                back(&mut self.b, self.acc, i2);
            }
        }
        self.pool.truncate(header_mark);
        self.bounds.truncate(bounds_mark);

        // The exit: dominated by the header, so its parameters are in reach.
        self.b.begin(exit);
        match exit_style {
            0 => {
                let r = self.b.param(Ty::I64);
                self.b.jump((join, &[r]));
            }
            1 => {
                let mut r = self.b.binary(Op::Xor, Flags::NONE, a, i);
                if let Some(c) = c {
                    let cw = self.widen(c);
                    r = self.b.binary(Op::Add, Flags::NONE, r, cw);
                }
                self.b.jump((join, &[r]));
            }
            _ => self.b.jump((join, &[a])),
        }
        if let Some(brk) = brk {
            self.b.begin(brk);
            let bv = self.b.param(Ty::I64);
            self.b.jump((join, &[bv]));
        }
        self.pool.truncate(mark);
        self.b.begin(join);
        self.acc = self.b.param(Ty::I64);
        Ok(())
    }

    /// `do { body; i += 1 } while i < bound` over `header(i, acc)`: the latch is the body's
    /// last block, and the exit takes the latch's `acc` as an argument, reads it, or passes
    /// it on its own `jump`.
    fn bottom_tested_loop(&mut self, depth: u32) -> Result<(), BuildError> {
        let bound = self.bound()?;
        let exit_style = self.tape.below(3, "exit: argument, operand, jump argument");
        self.loop_shape(Shape::BottomTestedLoop, depth, exit_style);
        let header = self.b.create_block(BlockKind::Normal);
        let exit = self.b.create_block(BlockKind::Normal);
        let join = self.b.create_block(BlockKind::Normal);
        let (mark, bounds_mark) = (self.pool.len(), self.bounds.len());
        let zero = self.b.iconst(Ty::I64, 0);
        self.b.jump((header, &[zero, self.acc]));

        self.b.begin(header);
        let i = self.b.param(Ty::I64);
        let a = self.b.param(Ty::I64);
        self.keep(i);
        self.keep(a);
        self.acc = a;
        self.bounds.push(i);
        self.seq(depth + 1)?;
        let one = self.b.iconst(Ty::I64, 1);
        let i2 = self.b.binary(Op::Add, Flags::NONE, i, one);
        let again = self.b.icmp(IntCond::Ult, i2, bound);
        let acc = self.acc;
        match exit_style {
            0 => self.b.br(Flags::NONE, again, (header, &[i2, acc]), (exit, &[acc])),
            _ => self.b.br(Flags::NONE, again, (header, &[i2, acc]), (exit, &[])),
        }
        self.bounds.truncate(bounds_mark);

        // The exit's one predecessor is the latch, so the latch's values are in reach.
        self.b.begin(exit);
        match exit_style {
            0 => {
                let r = self.b.param(Ty::I64);
                self.b.jump((join, &[r]));
            }
            1 => {
                let r = self.b.binary(Op::Xor, Flags::NONE, acc, i2);
                self.b.jump((join, &[r]));
            }
            _ => self.b.jump((join, &[acc])),
        }
        self.pool.truncate(mark);
        self.b.begin(join);
        self.acc = self.b.param(Ty::I64);
        Ok(())
    }

    /// `if idx < 8 { arr[idx] .. } else { log(trace, idx); trap }`, the index usually masked
    /// into bounds (so the check is redundant and a pass may drop or hoist it), sometimes not.
    fn checked_access(&mut self) -> Result<(), BuildError> {
        self.tape.reach(Shape::CheckedAccess);
        let raw = self.of(Ty::I64)?;
        let idx = match self.tape.below(4, "an index that may be out of bounds") {
            3 => {
                self.tape.reach(Shape::UncheckedIndex);
                raw
            }
            _ => {
                let seven = self.b.iconst(Ty::I64, u128::from(ARR_LEN) - 1);
                self.b.binary(Op::And, Flags::NONE, raw, seven)
            }
        };
        let len = self.b.iconst(Ty::I64, u128::from(ARR_LEN));
        let ok = self.b.icmp(IntCond::Ult, idx, len);
        let inb = self.b.create_block(BlockKind::Normal);
        let oob = self.b.create_block(BlockKind::Normal);
        self.b.br(Flags::NONE, ok, (inb, &[]), (oob, &[idx]));
        self.cold.push(oob);
        self.b.begin(inb);
        let eight = self.b.iconst(Ty::I64, 8);
        let off = self.b.binary(Op::Mul, Flags::NONE, idx, eight);
        let p = self.b.ptr_add(Flags::INBOUNDS, self.arr, off);
        let v = self.b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
        self.keep(v);
        self.mix(v);
        if self.tape.coin("store back") {
            self.b.store(Flags::NONE, self.acc, p, 0, MemAttrs::aligned(3));
        }
        Ok(())
    }

    /// Dispatch on `s` (`i1`, `i8`, `i16`, or `i64`) into two to eight arms and a default, joining
    /// in `join(acc)` (or a narrow join param): a `switch`, or a chain of `br (s == k)` (what a
    /// `match` lowers to before a pass makes it a switch, and what an interpreter's dispatch looks
    /// like).
    fn dispatch(&mut self, depth: u32) -> Result<(), BuildError> {
        let narrow = self.tape.coin("narrow switch scrutinee");
        let sty = if narrow {
            self.tape.reach(Shape::NarrowSwitch);
            *self.tape.one_of(&[Ty::I1, Ty::I8, Ty::I16], "narrow switch type")
        } else {
            Ty::I64
        };
        let s = if sty == Ty::I1 {
            self.of(Ty::I1)?
        } else {
            let s0 = self.of(sty)?;
            let seven = self.b.iconst(sty, 7);
            self.b.binary(Op::And, Flags::NONE, s0, seven)
        };
        let arms = if sty == Ty::I1 { 2 } else { self.tape.int_in(2usize..=8, "arms") };
        let chain = self.tape.coin("a compare chain");
        self.tape.reach(if chain { Shape::CompareChain } else { Shape::Switch });
        if !chain && arms >= 4 {
            self.tape.reach(Shape::DenseSwitch8);
        }
        let mut blocks: [Block; 8] = [Block(0); 8];
        for slot in blocks.iter_mut().take(arms) {
            *slot = self.b.create_block(BlockKind::Normal);
        }
        let default = self.b.create_block(BlockKind::Normal);
        let join = self.b.create_block(BlockKind::Normal);
        let narrow_join = narrow && self.tape.coin("narrow switch join");
        let (jty, base_j) = if narrow_join {
            let jt = *self.tape.one_of(&[Ty::I1, Ty::I8, Ty::I16], "narrow switch join type");
            let bj = self.of(jt)?;
            (jt, bj)
        } else {
            (Ty::I64, self.acc)
        };
        let (mark, acc0) = (self.pool.len(), self.acc);
        match chain {
            false => {
                let mut key = 0u128;
                let cases = blocks.map(|block| {
                    let case: (u128, (Block, &[Value])) = (key, (block, &[]));
                    key += 1;
                    case
                });
                let active = cases.get(..arms).ok_or_else(|| generation_error("too many switch arms"))?;
                self.b.switch(s, (default, &[]), active);
            }
            true => {
                for (k, &arm) in blocks.iter().take(arms).enumerate() {
                    let kv = self.b.iconst(sty, u128::from(crate::size64(k)));
                    let hit = self.b.icmp(IntCond::Eq, s, kv);
                    let next = match k + 1 == arms {
                        true => default,
                        false => self.b.create_block(BlockKind::Normal),
                    };
                    self.b.br(Flags::NONE, hit, (arm, &[]), (next, &[]));
                    if next != default {
                        self.b.begin(next);
                    }
                }
            }
        }
        if narrow_join {
            let jmask = if jty == Ty::I1 { 1u128 } else { (1u128 << jty.bits(64)) - 1 };
            for (k, &arm) in blocks.iter().take(arms).enumerate() {
                self.b.begin(arm);
                let kv = self.b.iconst(jty, (0x10 + u128::from(crate::size64(k))) & jmask);
                let op = *self.tape.one_of(&[Op::Add, Op::Xor, Op::And, Op::Or], "narrow arm op");
                let v = self.b.binary(op, Flags::NONE, base_j, kv);
                self.b.jump((join, &[v]));
                self.pool.truncate(mark);
            }
            self.b.begin(default);
            self.b.jump((join, &[base_j]));
            self.b.begin(join);
            let joined = self.b.param(jty);
            self.keep(joined);
            self.mix(joined);
        } else {
            for (k, &arm) in blocks.iter().take(arms).enumerate() {
                self.b.begin(arm);
                let kv = self.b.iconst(Ty::I64, 0x10 + u128::from(crate::size64(k)));
                let op = *self.tape.one_of(&[Op::Add, Op::Xor, Op::Mul, Op::Sub], "arm op");
                self.acc = self.b.binary(op, Flags::NONE, self.acc, kv);
                if self.tape.coin("a nested region in the arm") {
                    self.region(depth)?;
                }
                self.b.jump((join, &[self.acc]));
                self.pool.truncate(mark);
                self.acc = acc0;
            }
            self.b.begin(default);
            self.b.jump((join, &[acc0]));
            self.b.begin(join);
            self.acc = self.b.param(Ty::I64);
        }
        Ok(())
    }

    /// A call of the pure callee (direct or indirect), of the impure one (into the trace, or into
    /// `mem`, which then aliases every access), or both.
    fn calls(&mut self) -> Result<(), BuildError> {
        let which = self.tape.below(4, "calls: pure, indirect, impure, both");
        if which == 0 || which == 3 {
            self.tape.reach(Shape::PureCall);
            let (x, y) = (self.of(Ty::I64)?, self.of(Ty::I64)?);
            let r = self.b.call(Flags::NONE, PURE_REF, self.pure_sig, &[x, y]);
            self.keep(r);
            self.mix(r);
        }
        if which == 1 || (which == 3 && self.tape.coin("also indirect call")) {
            self.tape.reach(Shape::IndirectCall);
            let (x, y) = (self.of(Ty::I64)?, self.of(Ty::I64)?);
            let fp = self.b.func_addr(PURE_REF);
            let r = self.b.call_indirect(Flags::NONE, fp, self.pure_sig, &[x, y]);
            self.keep(r);
            self.mix(r);
        }
        if which == 2 || which == 3 {
            let into = match self.tape.coin("log into the memory") {
                false => {
                    self.tape.reach(Shape::ImpureCall);
                    self.trace
                }
                true => {
                    self.tape.reach(Shape::ImpureCallIntoMemory);
                    self.mem
                }
            };
            let x = self.of(Ty::I64)?;
            let r = self.b.call(Flags::NONE, LOG_REF, self.log_sig, &[into, x]);
            self.keep(r);
            self.mix(r);
        }
        Ok(())
    }

    /// `jump next(acc, v)` with `v` made here and read nowhere but on the edge; `next` reads
    /// its parameter or leaves it dead.
    fn edge_hop(&mut self) -> Result<(), BuildError> {
        self.tape.reach(Shape::EdgeHop);
        let v = self.edge_value()?;
        let next = self.b.create_block(BlockKind::Normal);
        self.b.jump((next, &[self.acc, v]));
        self.b.begin(next);
        self.acc = self.b.param(Ty::I64);
        let p = self.b.param(Ty::I64);
        if self.tape.coin("the hopped value is read") {
            self.keep(p);
            self.mix(p);
        }
        Ok(())
    }
}

fn generation_error(rule: &'static str) -> BuildError {
    BuildError::Verify(crate::VerifyError { at: crate::verify::At::Func, rule })
}

/// Reorders blocks `1..blocks` of `func` according to `order` (a permutation of `0..blocks` with
/// `order[0] == 0`), keeping SSA dominance and semantics identical while placing dominating defs
/// at higher block indices than their uses.
fn permute_non_entry_blocks<A: Allocator + Copy>(
    func: Func<A>,
    order: &[u32],
    alloc: A,
) -> Result<Func<A>, BuildError> {
    let view = func.view();
    let blocks = view.blocks();
    let len = view.len();
    if order.len() != blocks || order.first().copied() != Some(0) {
        return Err(generation_error("invalid block permutation length or entry"));
    }

    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let mut blk_map = crate::guard_filled(blocks, crate::simplify::dce::NONE, scratch);
    for (new_idx, &old_blk) in order.iter().enumerate() {
        let slot = blk_map.get_mut(crate::index(old_blk))
            .ok_or(BuildError::NoSuchBlock { block: Block(old_blk) })?;
        if *slot != crate::simplify::dce::NONE {
            return Err(BuildError::Begun { block: Block(old_blk) });
        }
        let Ok(new_block) = u32::try_from(new_idx) else {
            return Err(BuildError::Full { table: "blocks" });
        };
        *slot = new_block;
    }

    let mut out = view.to_func_in(alloc);
    out.ops.clear();
    out.flags.clear();
    out.tys.clear();
    out.data.clear();
    out.extra.clear();
    out.attrs.clear();
    out.locs.clear();
    out.block_starts.clear();
    out.block_kinds.clear();

    let mut val_map = crate::guard_filled(len, crate::simplify::dce::NONE, scratch);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, scratch);

    for &old_blk in order {
        let Ok(start) = u32::try_from(out.ops.len()) else {
            return Err(BuildError::Full { table: "instructions" });
        };
        out.block_starts.push(start);
        let &kind = view.block_kinds.get(crate::index(old_blk))
            .ok_or_else(|| generation_error("missing block kind in permutation"))?;
        out.block_kinds.push(kind);
        for inst in view.block(Block(old_blk)) {
            let mapped = crate::simplify::dce::copy_remapped_with_fixups(
                &view,
                inst,
                &val_map,
                Some(&blk_map),
                &mut out,
                &mut fixups,
            );
            *val_map.get_mut(inst).ok_or_else(|| generation_error("invalid permuted instruction"))? = mapped;
        }
    }
    for fixup in fixups.iter() {
        crate::simplify::dce::apply_val_fixups(
            &mut out,
            &val_map,
            core::slice::from_ref(fixup),
            "unmapped operand in block permutation",
        )
        .map_err(|error| match error {
            SimplifyError::Build(error) => error,
            SimplifyError::Verify(error) => BuildError::Verify(error),
            SimplifyError::Refused { inst, what } => {
                let table = match fixup {
                    ValFixup::Data { .. } => "data",
                    ValFixup::Extra { .. } => "extra",
                };
                match u32::try_from(inst) {
                    Ok(row) => BuildError::Verify(crate::VerifyError {
                        at: crate::verify::At::Row { table, row },
                        rule: what,
                    }),
                    Err(_) => BuildError::Full { table },
                }
            }
        })?;
    }
    crate::verify::verify_in(out.view(), alloc).map_err(BuildError::Verify)?;
    Ok(out)
}

/// One generated function `f(n: i64, x: i64, y: i32) -> i64` and its callees (module docs).
/// The entry block fills `mem`, `arr` and `trace`; the return block mixes every word of them
/// into the result, so the memory image and the impure callee's trace are part of what `f`
/// returns. Run it on [`pass_args`] with [`PassInput::callees`].
pub fn pass_input<A: Allocator + Copy>(tape: &Tape, alloc: A) -> Result<PassInput<A>, BuildError> {
    let mut b = Builder::<A, Full>::new_in(64, alloc);
    // The references first, so they are rows 0 and 1 (`PURE_REF`, `LOG_REF`).
    let pure_ref = b.reference(RefKind::Func, 0);
    let log_ref = b.reference(RefKind::Func, 1);
    if pure_ref != PURE_REF || log_ref != LOG_REF {
        return Err(generation_error("unexpected callee reference rows"));
    }
    let (pure_sig, log_sig) = pass_sigs(&mut b);
    let params = PASS_PARAMS.map(Param::of);
    let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let mem_slot = b.slot(MEM_BYTES, 3, SlotKind::Temp);
    let arr_slot = b.slot(8 * ARR_LEN, 3, SlotKind::Temp);
    let trace_slot = b.slot(8, 3, SlotKind::Temp);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (n, x, y) = (b.param(Ty::I64), b.param(Ty::I64), b.param(Ty::I32));
    let (mem, arr, trace) = (b.slot_addr(mem_slot), b.slot_addr(arr_slot), b.slot_addr(trace_slot));
    for k in 0..MEM_BYTES / 8 {
        let word = b.iconst(Ty::I64, 0x0101_0101_0101_0101 * u128::from(k));
        b.store(Flags::NONE, word, mem, word_offset(k)?, MemAttrs::aligned(3));
    }
    for k in 0..ARR_LEN {
        let word = b.iconst(Ty::I64, u128::from(k) * 3 + 1);
        b.store(Flags::NONE, word, arr, word_offset(k)?, MemAttrs::aligned(3));
    }
    let zero = b.iconst(Ty::I64, 0);
    b.store(Flags::NONE, zero, trace, 0, MemAttrs::aligned(3));
    let non_rpo = tape.coin("non-rpo block layout");
    if non_rpo {
        // Put derived setup values (`alias`, `bounds`, `seed`, narrow seeds) into `Block(1)` so
        // permuting blocks `1..blocks` moves dominating defs to higher indices than their uses.
        let setup = b.create_block(BlockKind::Normal);
        b.jump((setup, &[]));
        b.begin(setup);
    }
    let eight = b.iconst(Ty::I64, 8);
    let alias = b.ptr_add(Flags::NONE, mem, eight);
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let mut bounds = crate::scratch_vec(8, scratch);
    for _ in 0..tape.int_in(1usize..=2, "bounds of n") {
        let c = b.iconst(Ty::I64, u128::from(tape.int_in(0..=MOST_TRIPS, "a bound's cap")));
        bounds.push(b.binary(Op::Umin, Flags::NONE, n, c));
    }
    bounds.push(b.iconst(Ty::I64, u128::from(tape.int_in(0..=MOST_TRIPS, "a constant bound"))));
    let mut pool = crate::scratch_vec(64, scratch);
    let x1 = b.convert(Op::Trunc, Flags::NONE, Ty::I1, x);
    let x8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, x);
    let x16 = b.convert(Op::Trunc, Flags::NONE, Ty::I16, x);
    let y1 = b.convert(Op::Trunc, Flags::NONE, Ty::I1, y);
    let y8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, y);
    pool.extend_from_iter([
        (n, Ty::I64),
        (x, Ty::I64),
        (y, Ty::I32),
        (x1, Ty::I1),
        (x8, Ty::I8),
        (x16, Ty::I16),
        (y1, Ty::I1),
        (y8, Ty::I8),
    ]);
    let seed = b.iconst(Ty::I64, u128::from(tape.int_in(0u64..=255, "seed")));
    let mut g = Structured {
        tape,
        b,
        pool,
        acc: seed,
        mem,
        alias,
        arr,
        trace,
        bounds,
        cold: guard_vec(cap::Vec::new(), scratch),
        regions: tape.int_in(1u32..=8, "regions in all"),
        pure_sig,
        log_sig,
    };
    g.mix(x);
    g.seq(0)?;
    // The return: the memory image and the trace, word by word, into the result.
    for k in 0..MEM_BYTES / 8 {
        let w = g.b.load(Ty::I64, Flags::NONE, g.mem, word_offset(k)?, MemAttrs::aligned(3));
        g.mix(w);
    }
    for k in 0..ARR_LEN {
        let w = g.b.load(Ty::I64, Flags::NONE, g.arr, word_offset(k)?, MemAttrs::aligned(3));
        g.mix(w);
    }
    let t = g.b.load(Ty::I64, Flags::NONE, g.trace, 0, MemAttrs::aligned(3));
    g.mix(t);
    g.b.ret(&[g.acc]);
    // The out-of-bounds blocks: the index into the trace, then a trap.
    for &oob in g.cold.iter() {
        g.b.begin(oob);
        let idx = g.b.param(Ty::I64);
        g.b.call(Flags::NONE, LOG_REF, g.log_sig, &[g.trace, idx]);
        g.b.trap(2);
    }
    let func = g.b.finish_checked()?;
    let func = if non_rpo && func.view().blocks() >= 3 {
        let n = func.view().blocks();
        let mut order = crate::scratch_vec(n, scratch);
        for blk in 0..n {
            let Ok(block) = u32::try_from(blk) else {
                return Err(BuildError::Full { table: "blocks" });
            };
            order.push(block);
        }
        if tape.coin("full reverse non-entry blocks") {
            order.get_mut(1..).ok_or_else(|| generation_error("missing entry"))?.reverse();
        } else {
            for i in (2..n).rev() {
                let j = 1 + draw_index(tape, i, "shuffle block")?;
                order.swap(i, j);
            }
            if order.iter().skip(1).enumerate().all(|(k, &blk)| crate::index(blk) == k + 1) {
                order.swap(1, n - 1);
            }
        }
        tape.reach(Shape::NonRpoLayout);
        permute_non_entry_blocks(func, &order, alloc)?
    } else {
        func
    };
    Ok(PassInput { func, pure: pure_callee(alloc)?, log: log_callee(alloc)? })
}
