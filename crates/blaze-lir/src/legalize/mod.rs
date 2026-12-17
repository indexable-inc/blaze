//! Reference and Fast expand fixed vectors into scalar lanes. Optimized targets can retain
//! native operations and split wider values into equal register-sized parts. Only crossings
//! between these representations need lane extraction or insertion. Block parameters and
//! incoming arguments use the same partition, including on backedges. Scalable vectors fail.
//!
//! - **`f16` widened** ([`half`]): `+ - * /`, `sqrt`, `%`, min/max and rounding to an integer
//!   are done in `f32` and truncated back, which is exact: `f32` has 24 >= 2 * 11 + 2
//!   significand bits, so the double rounding is innocuous (Figueroa, "When is double rounding
//!   innocuous?", 1995). Sign operations work on the bits.
//! - **`f128` to calls** ([`quad`]): every `f128` operation becomes a call to the pinned
//!   compiler_builtins' `#[no_mangle]` routine for it ([`SoftFloat`]), bound by the caller
//!   ([`QuadRoutines`]); a missing one is [`LegalizeError::NoRoutine`].
//!
//! What the tiers must still take after this pass: `f16` and `f128` values that are only moved
//! (loaded, stored, selected, passed, bitcast), `fpext f16 -> f32` and `fptrunc f32 -> f16`,
//! and `i128` bit operations.
//!
//! Target-aware lowering first plans the representation of each definition. Emission then
//! walks layout order and patches uses preceding their definitions before verification.
//! Every buffer is in the caller's allocator.
//!
//! A change to what this pass emits for an unchanged input is a change of [`VERSION`], which
//! all tiers include in their code record keys.

use core::fmt;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, Vec};

use crate::{
    Func, Op, Ty, View, VerifyError,
    flags::{FloatCond, IntCond},
    func::{Block, Conv, Ext, MemAttrsRec, NONE, ParamKind, ParamRec, RefId, RefKind, RefRec, SigId, SigRec},
    op::{Field, Layout},
    ty::{Form, Scalar},
    verify,
};

mod half;
mod quad;
mod parts;
pub use parts::VectorTarget;
mod vector;

#[cfg(test)]
mod tests;

pub use quad::SoftFloat;

/// The version of scalar and target-aware legalization.
pub const VERSION: u32 = 3;

/// Bind a code record key to the lowering rules used to produce its instructions.
pub fn hash_version(key: &mut blaze_ids::Hasher) {
    key.part(&VERSION.to_le_bytes());
}

/// Where the program's own compiler_builtins routines are: the function's `refs` row of each
/// one the caller bound (`builtins_shim`, INTRINSICS.md 3.5), `None` for one it did not.
pub trait QuadRoutines {
    fn routine(&self, r: SoftFloat) -> Option<RefId>;
}

/// What [`legalize`] did: for a tier's profile span and for the binder of routines.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Legalized {
    /// Vector instructions made scalar.
    pub scalarized: u32,
    /// `f16` operations done in `f32` or on their bits.
    pub widened: u32,
    /// Routine calls made.
    pub calls: u32,
    /// The routines called: bit [`SoftFloat::bit`] of each.
    pub routines: u32,
}

/// Why [`legalize`] refused a function. Every refusal names the form; the caller names the
/// instance.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LegalizeError {
    /// The routine an `f128` (or `f16`) operation needs was not bound by the caller.
    NoRoutine(SoftFloat),
    /// A scalable vector (SVE): the Reference and Fast tiers have no form for one
    /// (INTRINSICS.md 3.6: "SVE: refused").
    Scalable,
    /// Instruction `inst` of the input, of operation `op`, is a form this pass does not take:
    /// `what` says which.
    Refused { inst: usize, op: Op, what: &'static str },
    /// The output would not fit LIR's columns.
    Full { table: &'static str },
    /// The input or rewritten function breaks a verifier rule.
    Verify(VerifyError),
}

impl fmt::Display for LegalizeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LegalizeError::NoRoutine(r) => {
                write!(f, "legalize: the routine `{}` is not bound (compiler_builtins of the program)", r.symbol())
            }
            LegalizeError::Scalable => f.write_str("legalize: a scalable vector (refused before the Optimized tier)"),
            LegalizeError::Refused { inst, op, what } => {
                write!(f, "legalize: instruction v{inst} (`{}`): {what}", op.name())
            }
            LegalizeError::Full { table } => write!(f, "legalize: the output's {table} is full"),
            LegalizeError::Verify(error) => write!(f, "legalize: invalid LIR: {error}"),
        }
    }
}

impl core::error::Error for LegalizeError {}

/// Rewrites `func` in place so it holds no vector, `f16` arithmetic or `f128` arithmetic (see
/// the module), its new columns in `alloc`, verified. A function with none of them is left
/// as it is.
pub fn legalize<'a>(
    func: &mut Func<Alloc<'a>>,
    routines: &dyn QuadRoutines,
    alloc: Alloc<'a>,
) -> Result<Legalized, LegalizeError> {
    rewrite_for(func, Bindings::Local(routines), alloc, None)
}

/// Preserve the selector's native vectors, or scalarize all vectors for a scalar tier.
/// Resolve external places on demand so unused routines add no references.
pub fn legalize_for<'a>(
    func: &mut Func<Alloc<'a>>,
    place: &dyn Fn(SoftFloat) -> Option<u32>,
    alloc: Alloc<'a>,
    target: Option<&dyn VectorTarget>,
) -> Result<Legalized, LegalizeError> {
    rewrite_for(func, Bindings::External(place), alloc, target)
}

enum Bindings<'r> {
    Local(&'r dyn QuadRoutines),
    External(&'r dyn Fn(SoftFloat) -> Option<u32>),
}

fn rewrite_for<'a>(
    func: &mut Func<Alloc<'a>>,
    routines: Bindings<'_>,
    alloc: Alloc<'a>,
    target: Option<&dyn VectorTarget>,
) -> Result<Legalized, LegalizeError> {
    let made = {
        let view = func.view();
        crate::verify::verify_in(view, alloc).map_err(LegalizeError::Verify)?;
        if !needs(&view)? {
            return Ok(Legalized::default());
        }
        let mut out = Out::new(view, routines, alloc);
        if let Some(target) = target {
            out.plan(target);
        }
        out.run()?;
        out.finish()?
    };
    let (new, stats) = made;
    crate::verify::verify_in(new.view(), new.allocator()).map_err(LegalizeError::Verify)?;
    *func = new;
    Ok(stats)
}

/// Whether [`legalize`] would rewrite `view` (it holds a vector, or an `f16` or `f128` value):
/// a caller that keeps its input when nothing needs rewriting (the record emitter) asks this
/// before copying the function. A scalable vector is refused here.
pub fn needed(view: &View<'_>) -> Result<bool, LegalizeError> {
    crate::verify::structure(*view).map_err(LegalizeError::Verify)?;
    needs(view)
}

/// Whether any instruction's type is a vector, an `f16` or `f128` scalar, or a compound: the
/// forms the pass rewrites or must refuse. A scalable vector is refused here.
fn needs(view: &View<'_>) -> Result<bool, LegalizeError> {
    let mut any = false;
    for &bits in view.tys {
        let ty = Ty(bits);
        match ty.form() {
            Form::Scalable => return Err(LegalizeError::Scalable),
            Form::Vector => any = true,
            Form::Compound => {
                for &member in view.members(ty) {
                    match Ty(member).form() {
                        Form::Scalable => return Err(LegalizeError::Scalable),
                        Form::Vector => any = true,
                        Form::Scalar | Form::Compound => {}
                    }
                }
            }
            Form::Scalar => any |= matches!(ty.elem(), Scalar::F16 | Scalar::F128),
        }
    }
    Ok(any)
}

/// A use not yet named: the high bit of a value word marks it, the rest is its row of
/// `pending`. A real value is below it ([`Out::finish`] refuses a longer output).
const PENDING: u32 = 1 << 31;

/// Where a word holding a [`PENDING`] value sits in the output.
#[derive(Clone, Copy)]
struct Hole {
    /// In `data` (else in `extra`).
    data: bool,
    at: u32,
}

const _: () = {
    // `cond as u32` is the word `IntCond::from_word`/`FloatCond::from_word` read: both index
    // `ALL`, which must list the variants in declaration order.
    let mut k = 0;
    while k < IntCond::ALL.len() {
        assert!(IntCond::ALL[k] as usize == k);
        k += 1;
    }
    let mut k = 0;
    while k < FloatCond::ALL.len() {
        assert!(FloatCond::ALL[k] as usize == k);
        k += 1;
    }
};

/// The output being made.
pub(super) struct Out<'v, 'r, 'a> {
    view: View<'v>,
    routines: Bindings<'r>,
    func: Func<Alloc<'a>>,
    /// Per input instruction: its output value (a scalar) or the row of `lanes` where its
    /// lanes start (a vector); [`NONE`] until made. A scalar may be a [`PENDING`] word (an
    /// `extract` of a lane not yet made).
    map: Vec<u32, Alloc<'a>>,
    /// Per-instruction representation, empty for the scalar-only tiers.
    parts: Vec<parts::Part, Alloc<'a>>,
    /// Vector slots hold register parts or lanes, followed by any boundary conversions.
    lanes: Vec<u32, Alloc<'a>>,
    /// Last scalar comparison emitted for each retained mask and lane.
    mask_lanes: Map<(u32, u32), u32, FixedState, Alloc<'a>>,
    /// Per pending use: the input value and the lane.
    pending: Vec<(u32, u32), Alloc<'a>>,
    holes: Vec<Hole, Alloc<'a>>,
    /// The `locs` word of the input instruction being rewritten.
    loc: u32,
    /// Unrepresentable generated operation. Discard the rewrite at the instruction boundary.
    bad_layout: Option<&'static str>,
    stats: Legalized,
}

impl<'v, 'r, 'a> Out<'v, 'r, 'a> {
    fn new(view: View<'v>, routines: Bindings<'r>, alloc: Alloc<'a>) -> Out<'v, 'r, 'a> {
        let mut func = view.to_func_in(alloc);
        func.ops.clear();
        func.flags.clear();
        func.tys.clear();
        func.data.clear();
        func.extra.clear();
        func.attrs.clear();
        func.locs.clear();
        func.block_starts.clear();
        func.block_kinds.clear();
        let mut map = Vec::with_capacity_in(view.len(), alloc);
        for _ in 0..view.len() {
            map.push(NONE);
        }
        Out {
            view,
            routines,
            func,
            map,
            parts: Vec::new_in(alloc),
            lanes: Vec::new_in(alloc),
            mask_lanes: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            pending: Vec::new_in(alloc),
            holes: Vec::new_in(alloc),
            loc: 0,
            bad_layout: None,
            stats: Legalized::default(),
        }
    }

    fn run(&mut self) -> Result<(), LegalizeError> {
        let view = self.view;
        for b in 0..view.blocks() {
            self.func.block_starts.push(self.func.ops.len() as u32);
            self.func.block_kinds.push(view.block_kinds[b]);
            let block = Block(b as u32);
            let params = view.params(block);
            // Emit the entire parameter prefix before inserting any conversions.
            let mut first = self.func.ops.len() as u32;
            for inst in params.clone() {
                self.loc = view.locs[inst];
                let ty = Ty(view.tys[inst]);
                let (part, count) = self.param_layout(inst);
                if b == 0 && part != ty {
                    return Err(self.refuse(inst, "a vector parameter of the function (its signature is its ABI)"));
                }
                let flags = if part == ty { view.flags[inst] } else { 0 };
                for _ in 0..count {
                    self.raw(Op::Param, flags, part, 0, 0);
                }
            }
            // Record each parameter and its conversions contiguously in the slot map.
            for inst in params.clone() {
                self.loc = view.locs[inst];
                let ty = Ty(view.tys[inst]);
                if !ty.is_vector() {
                    self.set(inst, first);
                    first += 1;
                    continue;
                }
                let (part, count) = self.param_layout(inst);
                if part.is_vector() {
                    self.start_parts(inst);
                } else {
                    self.begin_lanes(inst);
                }
                for _ in 0..count {
                    self.push_lane(first);
                    first += 1;
                }
                self.pack_checked(inst)?;
            }
            for inst in params.end..view.block(block).end {
                self.loc = view.locs[inst];
                self.inst(inst)?;
                self.pack_checked(inst)?;
            }
        }
        Ok(())
    }

    fn pack_checked(&mut self, inst: usize) -> Result<(), LegalizeError> {
        if self.bad_layout.is_none() {
            self.pack_result(inst);
        }
        if let Some(what) = self.bad_layout {
            return Err(self.refuse(inst, what));
        }
        Ok(())
    }

    /// Names every pending use, and hands back the output.
    fn finish(mut self) -> Result<(Func<Alloc<'a>>, Legalized), LegalizeError> {
        if self.func.ops.len() >= PENDING as usize || self.func.extra.len() > u32::MAX as usize {
            return Err(LegalizeError::Full { table: "instructions" });
        }
        for h in 0..self.holes.len() {
            let hole = self.holes[h];
            let word = match hole.data {
                true => self.func.data[hole.at as usize],
                false => self.func.extra[hole.at as usize],
            };
            let value = self.resolve(word)?;
            match hole.data {
                true => self.func.data[hole.at as usize] = value,
                false => self.func.extra[hole.at as usize] = value,
            }
        }
        Ok((self.func, self.stats))
    }

    /// The output value a [`PENDING`] word stands for: a chain of aliases (an `extract` of a
    /// `splat` of a later value). Compress shared tails after checking for cycles.
    fn resolve(&mut self, first: u32) -> Result<u32, LegalizeError> {
        let mut word = first;
        let mut steps = 0usize;
        while word & PENDING != 0 && word != NONE {
            if steps >= self.pending.len() {
                return Err(self.refuse(0, "a use that names itself (a cycle of aliases)"));
            }
            steps += 1;
            let (old, lane) = self.pending[(word & !PENDING) as usize];
            let at = self.map[old as usize];
            if at == NONE {
                return Err(self.refuse(old as usize, "a use of a value that is never defined"));
            }
            word = match Ty(self.view.tys[old as usize]).is_vector() {
                true => self.lanes[at as usize + lane as usize],
                false => at,
            };
        }
        if word == NONE {
            return Err(self.refuse(0, "a use of a value that is never defined"));
        }
        // Only scalar map entries and individual vector slots hold aliases.
        // The final slot already contains the resolved word.
        let mut alias = first;
        for _ in 1..steps {
            let (old, lane) = self.pending[(alias & !PENDING) as usize];
            let at = &mut self.map[old as usize];
            let slot = if Ty(self.view.tys[old as usize]).is_vector() {
                &mut self.lanes[*at as usize + lane as usize]
            } else {
                at
            };
            alias = core::mem::replace(slot, word);
        }
        Ok(word)
    }

    pub(super) fn refuse(&self, inst: usize, what: &'static str) -> LegalizeError {
        let op = match inst < self.view.len() {
            true => self.view.op(inst),
            false => Op::Param,
        };
        LegalizeError::Refused { inst, op, what }
    }

    // Reading the input.

    pub(super) fn ptr_bits(&self) -> u32 {
        self.view.head.ptr_bits
    }

    /// The type of input value `value`.
    pub(super) fn ty_of(&self, value: u32) -> Ty {
        Ty(self.view.tys[value as usize])
    }

    /// The `k`th operand word of input instruction `inst`, for an operation whose layout is
    /// one `Value` in `data` (`k` = 0) or whose operands start with `k + 1` single words.
    pub(super) fn word(&self, inst: usize, k: usize) -> u32 {
        match self.view.op(inst).info().layout {
            Layout::Data(_) => self.view.data[inst],
            Layout::None | Layout::Extra(_) => self.view.extra[self.view.data[inst] as usize + k],
        }
    }

    /// Lane `lane` of input value `old` as an output value word: the value itself for a
    /// scalar, its lane for a vector; a [`PENDING`] word when it is not made yet.
    pub(super) fn get(&mut self, old: u32, lane: u32) -> u32 {
        let ty = self.ty_of(old);
        if ty.is_vector() && self.kept(old as usize) {
            return self.extract_lane(old, lane, ty);
        }
        self.slot(old, lane)
    }

    fn slot(&mut self, old: u32, lane: u32) -> u32 {
        let at = self.map[old as usize];
        if at != NONE {
            return match self.ty_of(old).is_vector() {
                true => self.lanes[at as usize + lane as usize],
                false => at,
            };
        }
        let id = self.pending.len() as u32;
        self.pending.push((old, lane));
        PENDING | id
    }

    /// Records input `inst`'s output: a scalar value.
    pub(super) fn set(&mut self, inst: usize, value: u32) {
        self.map[inst] = value;
    }

    /// Starts input `inst`'s output, a vector: its lanes follow by [`Out::push_lane`], in
    /// order, with no other vector's between.
    pub(super) fn begin_lanes(&mut self, inst: usize) {
        self.start_parts(inst);
        self.stats.scalarized += 1;
    }

    fn start_parts(&mut self, inst: usize) {
        self.map[inst] = self.lanes.len() as u32;
    }

    pub(super) fn push_lane(&mut self, value: u32) {
        self.lanes.push(value);
    }

    // Writing the output.

    /// Appends one instruction; its value.
    pub(super) fn raw(&mut self, op: Op, flags: u8, ty: Ty, data: u32, attrs: u32) -> u32 {
        let at = self.func.ops.len() as u32;
        self.func.ops.push(op as u8);
        self.func.flags.push(flags);
        self.func.tys.push(ty.0);
        self.func.data.push(data);
        self.func.attrs.push(attrs);
        self.func.locs.push(self.loc);
        at
    }

    /// Appends a value word to `extra`, noting it when it is pending.
    pub(super) fn push_value(&mut self, value: u32) {
        if value & PENDING != 0 {
            self.holes.push(Hole { data: false, at: self.func.extra.len() as u32 });
        }
        self.func.extra.push(value);
    }

    pub(super) fn extra_at(&self) -> u32 {
        self.func.extra.len() as u32
    }

    pub(super) fn push_word(&mut self, word: u32) {
        self.func.extra.push(word);
    }

    /// An instruction of a plain operation over `args`: one `Value` in `data`, or `extra`
    /// fields of values and at most one condition (`cond`, its word).
    pub(super) fn emit(&mut self, op: Op, flags: u8, ty: Ty, cond: u32, args: &[u32]) -> u32 {
        let mut args = args.iter().copied();
        match op.info().layout {
            Layout::Data(Field::Value) => {
                let Some(value) = args.next() else {
                    self.bad_layout = Some("missing plain operation value");
                    return NONE;
                };
                let at = self.func.ops.len() as u32;
                if value & PENDING != 0 {
                    self.holes.push(Hole { data: true, at });
                }
                self.raw(op, flags, ty, value, 0)
            }
            Layout::None | Layout::Data(_) => self.raw(op, flags, ty, 0, 0),
            Layout::Extra(fields) => {
                let start = self.extra_at();
                for &field in fields {
                    match field {
                        Field::IntCond | Field::FloatCond => self.push_word(cond),
                        Field::Imm | Field::Value => {
                            let Some(value) = args.next() else {
                                self.bad_layout = Some("missing plain operation operand");
                                return NONE;
                            };
                            if field == Field::Value {
                                self.push_value(value);
                            } else {
                                self.push_word(value);
                            }
                        }
                        Field::Offset | Field::Rmw | Field::Ref | Field::Sig | Field::Slot
                        | Field::Intrinsic | Field::Asm | Field::Block | Field::Target | Field::Values
                        | Field::Blocks | Field::Mask | Field::Const | Field::Cases => {
                            self.bad_layout = Some("unexpected plain operation operand layout");
                            return NONE;
                        }
                    }
                }
                self.raw(op, flags, ty, start, 0)
            }
        }
    }

    /// An integer constant of scalar type `ty`, encoded as [`crate::Builder::iconst`] does.
    pub(super) fn iconst(&mut self, ty: Ty, value: u128) -> u32 {
        let bits = ty.bits(self.ptr_bits());
        let value = match bits {
            128.. => value,
            bits => value & ((1u128 << bits) - 1),
        };
        if bits <= 32 {
            return self.raw(Op::Iconst, 0, ty, value as u32, 0);
        }
        let shift = 128 - bits;
        let signed = ((value << shift) as i128) >> shift;
        match i32::try_from(signed) {
            Ok(small) => self.raw(Op::Iconst, 0, ty, small as u32, 0),
            Err(_) => {
                let start = self.extra_at();
                for word in 0..ty.const_words() {
                    self.push_word((value >> (32 * word)) as u32);
                }
                self.raw(Op::IconstWide, 0, ty, start, 0)
            }
        }
    }

    /// A float constant of scalar type `ty` of the bits `bits`, as [`crate::Builder::fconst`]
    /// encodes one.
    pub(super) fn fconst(&mut self, ty: Ty, bits: u128) -> u32 {
        if ty == Ty::F16 {
            return self.raw(Op::Fconst, 0, ty, bits as u16 as u32, 0);
        }
        if ty == Ty::F32 {
            return self.raw(Op::Fconst, 0, ty, bits as u32, 0);
        }
        let start = self.extra_at();
        for word in 0..ty.const_words() {
            self.push_word((bits >> (32 * word)) as u32);
        }
        self.raw(Op::FconstWide, 0, ty, start, 0)
    }

    /// `icmp cond a, b`.
    pub(super) fn icmp(&mut self, cond: IntCond, a: u32, b: u32) -> u32 {
        self.emit(Op::Icmp, 0, Ty::I1, cond as u32, &[a, b])
    }

    /// A call of routine `r` with `args`: its one result.
    pub(super) fn routine(&mut self, inst: usize, r: SoftFloat, args: &[u32]) -> Result<u32, LegalizeError> {
        let callee = match &self.routines {
            Bindings::Local(rows) => rows.routine(r).ok_or(LegalizeError::NoRoutine(r))?,
            Bindings::External(resolve) => {
                let place = resolve(r).ok_or(LegalizeError::NoRoutine(r))?;
                let rec = RefRec { place, kind: RefKind::Func as u32 };
                let refs = &mut self.func.refs;
                let row = refs.iter().position(|&entry| entry == rec).unwrap_or(refs.len());
                if row >= NONE as usize {
                    return Err(LegalizeError::Full { table: "references" });
                }
                if row == refs.len() {
                    refs.push(rec);
                }
                RefId(row as u32)
            }
        };
        if callee.index() >= self.func.refs.len() {
            return Err(self.refuse(inst, "a routine bound to a reference the function does not have"));
        }
        let (params, ret) = r.signature();
        if params.len() != args.len() {
            return Err(self.refuse(inst, "a routine called with another number of arguments than it takes"));
        }
        let sig = self.sig_of(params, ret)?;
        let start = self.extra_at();
        self.push_word(callee.0);
        self.push_word(sig.0);
        self.push_word(args.len() as u32);
        for &arg in args {
            self.push_value(arg);
        }
        self.stats.calls += 1;
        self.stats.routines |= r.bit();
        Ok(self.raw(Op::Call, 0, ret, start, 0))
    }

    /// The row of the C signature `(params) -> (ret)`, made once.
    fn sig_of(&mut self, params: &[Ty], ret: Ty) -> Result<SigId, LegalizeError> {
        let rec = |ty: Ty| ParamRec { facts: 0, ty: ty.0, ext: Ext::None as u8, kind: ParamKind::Value as u8 };
        for (row, have) in self.func.sigs.iter().enumerate() {
            if have.conv != Conv::C as u8 || have.bits != 0 || have.params as usize != params.len() || have.rets != 1 {
                continue;
            }
            let recs = &self.func.sig_params[have.first as usize..][..params.len() + 1];
            let same = params.iter().zip(recs).all(|(&ty, have)| *have == rec(ty)) && recs[params.len()] == rec(ret);
            if same {
                return Ok(SigId(row as u32));
            }
        }
        let row = u32::try_from(self.func.sigs.len()).map_err(|_| LegalizeError::Full { table: "signatures" })?;
        let first =
            u32::try_from(self.func.sig_params.len()).map_err(|_| LegalizeError::Full { table: "signature parameters" })?;
        for &ty in params {
            self.func.sig_params.push(rec(ty));
        }
        self.func.sig_params.push(rec(ret));
        self.func.sigs.push(SigRec {
            first,
            params: params.len() as u16,
            rets: 1,
            conv: Conv::C as u8,
            bits: 0,
            pad: [0; 2],
        });
        Ok(SigId(row))
    }

    /// The `attrs` word of lane access at byte `offset` from a vector access with `attrs`:
    /// its alignment claim lowered to what the lane's address keeps, its range dropped (a
    /// promise of the whole vector's scalar, which a lane does not have; dropping a promise
    /// never makes code wrong), the rest kept (each holds of every lane).
    pub(super) fn lane_attrs(&mut self, attrs: u32, offset: u32) -> u32 {
        let Some(rec) = attrs.checked_sub(1).map(|row| self.view.mem_attrs[row as usize]) else {
            return 0;
        };
        let align = match offset {
            0 => rec.align,
            offset => rec.align.min(offset.trailing_zeros() as u8),
        };
        let lane = MemAttrsRec { range: 0, align, src_align: 0, pointee_align: rec.pointee_align, bits: rec.bits };
        // A row that claims nothing is written as none (verify.rs, `mem_attrs`): a byte lane
        // at an odd offset keeps no alignment, and may keep nothing else.
        if lane == MemAttrsRec::default() {
            return 0;
        }
        if let Some(row) = self.func.mem_attrs.iter().position(|have| *have == lane) {
            return row as u32 + 1;
        }
        self.func.mem_attrs.push(lane);
        self.func.mem_attrs.len() as u32
    }

    // The instructions.

    fn inst(&mut self, inst: usize) -> Result<(), LegalizeError> {
        let view = self.view;
        let op = view.op(inst);
        let ty = Ty(view.tys[inst]);
        if let Form::Compound = ty.form() {
            for &member in view.members(ty) {
                if Ty(member).is_vector() {
                    return Err(self.refuse(inst, "a result holding a vector among several (an overflow operation on vectors, a call's results)"));
                }
            }
        }
        if ty.is_vector() || self.reads_vector(inst, op) {
            if self.kept(inst) {
                return self.native_inst(inst, op, ty);
            }
            return self.vector(inst, op, ty);
        }
        self.scalar_inst(inst, op, ty)
    }

    /// Whether `op` at `inst` has a scalar result made from a vector operand: the forms
    /// [`Out::vector`] takes beside those with a vector result.
    fn reads_vector(&self, inst: usize, op: Op) -> bool {
        let first = |k: usize| self.ty_of(self.word(inst, k)).is_vector();
        use vector::Lowering;
        match vector::lowering(op) {
            Lowering::Extract | Lowering::Bitmask | Lowering::Bitcast | Lowering::Store
            | Lowering::Conditional | Lowering::Reduce(_) => first(0),
            Lowering::Seeded(_) => first(1),
            Lowering::Asm => self.asm_reads_vector(inst),
            Lowering::Uninit | Lowering::Vconst | Lowering::Splat | Lowering::Insert
            | Lowering::Shuffle | Lowering::Swizzle | Lowering::Load | Lowering::Each
            | Lowering::TargetIntrinsic | Lowering::Unsupported => false,
        }
    }

    /// A scalar instruction: an `f16` or `f128` operation lowered, anything else copied with
    /// its operands renamed.
    fn scalar_inst(&mut self, inst: usize, op: Op, ty: Ty) -> Result<(), LegalizeError> {
        if !float_kind(op) {
            return self.copy(inst, op, ty);
        }
        let (cond, mut args, n) = self.plain_args(inst, op)?;
        let src = self.ty_of(args[0]);
        for arg in &mut args[..n] {
            *arg = self.get(*arg, 0);
        }
        let value = self.lower_scalar(inst, op, self.view.flags[inst], cond, ty, src, &args[..n])?;
        self.set(inst, value);
        Ok(())
    }

    /// Original operands shared by scalar soft-float and lane-wise lowering.
    fn plain_args(&self, inst: usize, op: Op) -> Result<(u32, [u32; 3], usize), LegalizeError> {
        let mut args = [0u32; 3];
        let mut n = 0;
        let mut cond = 0;
        let unexpected = || self.refuse(inst, "an unexpected operand layout for a plain operation");
        for (k, &field) in op.info().layout.fields().iter().enumerate() {
            match field {
                Field::IntCond | Field::FloatCond => cond = self.word(inst, k),
                Field::Value => {
                    *args.get_mut(n).ok_or_else(unexpected)? = self.word(inst, k);
                    n += 1;
                }
                Field::Imm | Field::Offset | Field::Rmw | Field::Ref | Field::Sig | Field::Slot
                | Field::Intrinsic | Field::Asm | Field::Block | Field::Target | Field::Values
                | Field::Blocks | Field::Mask | Field::Const | Field::Cases => return Err(unexpected()),
            }
        }
        if n == 0 {
            return Err(unexpected());
        }
        Ok((cond, args, n))
    }

    /// One scalar operation `op` of result type `ty` over `args` (the first of type `src`):
    /// through [`quad`] when it touches `f128`, [`half`] when it touches `f16`, else as is.
    pub(super) fn lower_scalar(
        &mut self,
        inst: usize,
        op: Op,
        flags: u8,
        cond: u32,
        ty: Ty,
        src: Ty,
        args: &[u32],
    ) -> Result<u32, LegalizeError> {
        let touches = |s: Scalar| ty.elem() == s || src.elem() == s;
        if touches(Scalar::F128) {
            if let Some(value) = self.quad(inst, op, cond, ty, src, args)? {
                return Ok(value);
            }
        } else if touches(Scalar::F16) {
            if let Some(value) = self.half(inst, op, flags, cond, ty, src, args)? {
                return Ok(value);
            }
        }
        Ok(self.emit(op, flags, ty, cond, args))
    }

    /// Copies a scalar instruction with its operands renamed; a vector argument of a block
    /// edge becomes its lanes, any other vector operand is refused.
    fn copy(&mut self, inst: usize, op: Op, ty: Ty) -> Result<(), LegalizeError> {
        let value = self.copy_part(inst, op, ty, 0)?;
        self.set(inst, value);
        Ok(())
    }

    fn copy_part(&mut self, inst: usize, op: Op, ty: Ty, piece: u32) -> Result<u32, LegalizeError> {
        let view = self.view;
        let flags = view.flags[inst];
        let attrs = view.attrs[inst];
        let value = match op.info().layout {
            Layout::None => self.raw(op, flags, ty, 0, attrs),
            Layout::Data(Field::Value) => {
                let operand = view.data[inst];
                let renamed = self.operand(inst, operand, piece)?;
                let at = self.func.ops.len() as u32;
                if renamed & PENDING != 0 {
                    self.holes.push(Hole { data: true, at });
                }
                self.raw(op, flags, ty, renamed, attrs)
            }
            Layout::Data(_) => self.raw(op, flags, ty, view.data[inst], attrs),
            Layout::Extra(fields) => {
                let start = self.extra_at();
                self.rewrite(inst, fields, piece)?;
                self.raw(op, flags, ty, start, attrs)
            }
        };
        Ok(value)
    }

    /// Appends the operands `fields` of `inst`, renamed: blocks keep their numbers (the pass
    /// adds none), a block edge's vector argument becomes its lanes.
    fn rewrite(&mut self, inst: usize, fields: &[Field], piece: u32) -> Result<(), LegalizeError> {
        let view = self.view;
        let words = view.extra;
        let mut at = view.data[inst] as usize;
        let mut scrutinee = None;
        for &field in fields {
            match field {
                Field::Value => {
                    let value = words[at];
                    scrutinee = Some(value);
                    let renamed = self.operand(inst, value, piece)?;
                    self.push_value(renamed);
                    at += 1;
                }
                Field::Imm
                | Field::Offset
                | Field::IntCond
                | Field::FloatCond
                | Field::Rmw
                | Field::Ref
                | Field::Sig
                | Field::Slot
                | Field::Intrinsic
                | Field::Asm
                | Field::Block => {
                    self.push_word(words[at]);
                    at += 1;
                }
                Field::Target => {
                    let n = words[at + 1] as usize;
                    self.target(words[at], &words[at + 2..at + 2 + n])?;
                    at += 2 + n;
                }
                Field::Values => {
                    let n = words[at] as usize;
                    self.push_word(n as u32);
                    for k in 0..n {
                        let value = words[at + 1 + k];
                        let renamed = self.operand(inst, value, piece)?;
                        self.push_value(renamed);
                    }
                    at += 1 + n;
                }
                Field::Blocks | Field::Mask => {
                    let n = words[at] as usize;
                    for k in 0..=n {
                        self.push_word(words[at + k]);
                    }
                    at += 1 + n;
                }
                Field::Const => {
                    let n = Ty(view.tys[inst]).const_words() as usize;
                    for k in 0..n {
                        self.push_word(words[at + k]);
                    }
                    at += n;
                }
                Field::Cases => {
                    let width = scrutinee.map_or(0, |it| self.ty_of(it).const_words()) as usize;
                    let n = words[at] as usize;
                    self.push_word(n as u32);
                    at += 1;
                    for _ in 0..n {
                        for k in 0..width {
                            self.push_word(words[at + k]);
                        }
                        at += width;
                        let args = words[at + 1] as usize;
                        self.target(words[at], &words[at + 2..at + 2 + args])?;
                        at += 2 + args;
                    }
                }
            }
        }
        Ok(())
    }

    /// Match the destination's parameter partition without interleaving any instructions
    /// with the target's argument words.
    fn target(&mut self, block: u32, args: &[u32]) -> Result<(), LegalizeError> {
        self.push_word(block);
        let count_at = self.func.extra.len();
        self.push_word(0);
        let mut count = 0u32;
        let first = self.view.block(Block(block)).start;
        for (index, &value) in args.iter().enumerate() {
            let ty = self.ty_of(value);
            let (start, pieces) = match ty.form() {
                Form::Vector => self.edge_slots(value, first + index)?,
                Form::Scalable => return Err(LegalizeError::Scalable),
                Form::Scalar | Form::Compound => (0, 1),
            };
            for k in 0..pieces {
                let renamed = self.slot(value, start + k);
                self.push_value(renamed);
            }
            count += pieces;
        }
        self.func.extra[count_at] = count;
        Ok(())
    }
}

/// Whether `op` is one [`Out::lower_scalar`] may rewrite for `f16` or `f128`: float
/// arithmetic, comparison and conversion.
fn float_kind(op: Op) -> bool {
    matches!(
        op,
        Op::Fadd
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
            | Op::Fcmp
            | Op::Fpext
            | Op::Fptrunc
            | Op::FptoUi
            | Op::FptoSi
            | Op::UitoFp
            | Op::SitoFp
    )
}
