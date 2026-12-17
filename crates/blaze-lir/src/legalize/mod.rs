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
use blaze_own::{Alloc, AllocFailure, cap};
use crate::{GuardedVec, guard_vec};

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

/// Why an output table could not grow.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TableFailure {
    Limit(&'static str),
    Allocation { table: &'static str, cause: AllocFailure },
}

impl fmt::Display for TableFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(table) => f.write_str(table),
            Self::Allocation { table, cause } => write!(f, "{table} ({cause})"),
        }
    }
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
    Full { table: TableFailure },
    /// The input or rewritten function breaks a verifier rule.
    Verify(VerifyError),
}

impl LegalizeError {
    fn full(table: &'static str) -> Self {
        Self::Full { table: TableFailure::Limit(table) }
    }

    fn allocation(table: &'static str, cause: AllocFailure) -> Self {
        Self::Full { table: TableFailure::Allocation { table, cause } }
    }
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

impl core::error::Error for LegalizeError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Full { table: TableFailure::Allocation { cause, .. } } => Some(cause),
            Self::Verify(error) => Some(error),
            Self::Full { table: TableFailure::Limit(_) }
            | Self::NoRoutine(_) | Self::Scalable | Self::Refused { .. } => None,
        }
    }
}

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
        let mut out = Out::new(view, routines, alloc)?;
        if let Some(target) = target {
            out.plan(target)?;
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
    // The word emitted for every predicate must round-trip through the decoder.
    let mut ints: &[IntCond] = &IntCond::ALL;
    let mut k = 0u32;
    while let [cond, rest @ ..] = ints {
        assert!(cond.word() == k);
        assert!(matches!(IntCond::from_word(k), Some(decoded) if decoded.word() == k));
        ints = rest;
        k += 1;
    }
    let mut floats: &[FloatCond] = &FloatCond::ALL;
    let mut k = 0u32;
    while let [cond, rest @ ..] = floats {
        assert!(cond.to_word() == k);
        assert!(matches!(FloatCond::from_word(k), Some(decoded) if decoded.to_word() == k));
        floats = rest;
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
    map: GuardedVec<'a, u32>,
    /// Per-instruction representation, empty for the scalar-only tiers.
    parts: GuardedVec<'a, parts::Part>,
    /// Vector slots hold register parts or lanes, followed by any boundary conversions.
    lanes: GuardedVec<'a, u32>,
    /// Last scalar comparison emitted for each retained mask and lane.
    mask_lanes: Map<(u32, u32), u32, FixedState, Alloc<'a>>,
    /// Per pending use: the input value and the lane.
    pending: GuardedVec<'a, (u32, u32)>,
    holes: GuardedVec<'a, Hole>,
    /// The `locs` word of the input instruction being rewritten.
    loc: u32,
    /// Unrepresentable generated operation. Discard the rewrite at the instruction boundary.
    bad_layout: Option<&'static str>,
    stats: Legalized,
}

impl<'v, 'r, 'a> Out<'v, 'r, 'a> {
    fn new(view: View<'v>, routines: Bindings<'r>, alloc: Alloc<'a>) -> Result<Out<'v, 'r, 'a>, LegalizeError> {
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
        let mut map = guard_vec(cap::Vec::new(), alloc);
        map.try_reserve_exact(view.len()).map_err(|cause| LegalizeError::allocation("value map", cause))?;
        for _ in 0..view.len() {
            map.push(NONE);
        }
        Ok(Out {
            view,
            routines,
            func,
            map,
            parts: guard_vec(cap::Vec::new(), alloc),
            lanes: guard_vec(cap::Vec::new(), alloc),
            mask_lanes: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            pending: guard_vec(cap::Vec::new(), alloc),
            holes: guard_vec(cap::Vec::new(), alloc),
            loc: 0,
            bad_layout: None,
            stats: Legalized::default(),
        })
    }

    fn run(&mut self) -> Result<(), LegalizeError> {
        if let Some(what) = self.bad_layout {
            return Err(self.refuse(0, what));
        }
        let view = self.view;
        for (b, &kind) in view.block_kinds.iter().enumerate() {
            let full = LegalizeError::full("instructions");
            let Ok(mut first) = u32::try_from(self.func.ops.len()) else { return Err(full) };
            self.func.block_starts.push(first);
            self.func.block_kinds.push(kind);
            let Ok(id) = u32::try_from(b) else { return Err(LegalizeError::full("blocks")) };
            let block = Block(id);
            let params = view.params(block);
            // Emit the entire parameter prefix before inserting any conversions.
            for inst in params.clone() {
                self.loc = *view.locs.get(inst).ok_or_else(|| self.refuse(inst, "missing location"))?;
                let ty = Ty(*view.tys.get(inst).ok_or_else(|| self.refuse(inst, "missing type"))?);
                let (part, count) = self.param_layout(inst);
                if b == 0 && part != ty {
                    return Err(self.refuse(inst, "a vector parameter of the function (its signature is its ABI)"));
                }
                let flags = if part == ty { view.flags(inst).0 } else { 0 };
                for _ in 0..count {
                    self.raw(Op::Param, flags, part, 0, 0);
                }
            }
            // Record each parameter and its conversions contiguously in the slot map.
            for inst in params.clone() {
                self.loc = *view.locs.get(inst).ok_or_else(|| self.refuse(inst, "missing location"))?;
                let ty = Ty(*view.tys.get(inst).ok_or_else(|| self.refuse(inst, "missing type"))?);
                if !ty.is_vector() {
                    self.set(inst, first);
                    first = first.checked_add(1).ok_or(full)?;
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
                    first = first.checked_add(1).ok_or(full)?;
                }
                self.pack_checked(inst)?;
            }
            for inst in params.end..view.block(block).end {
                self.loc = *view.locs.get(inst).ok_or_else(|| self.refuse(inst, "missing location"))?;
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
        if self.func.ops.len() >= crate::index(PENDING) || self.func.extra.len() > crate::index(u32::MAX) {
            return Err(LegalizeError::full("instructions"));
        }
        while let Some(hole) = self.holes.pop() {
            let missing = LegalizeError::full("pending operand");
            let at = crate::index(hole.at);
            let word = if hole.data { self.func.data.get(at) } else { self.func.extra.get(at) };
            let word = *word.ok_or(missing)?;
            let value = self.resolve(word)?;
            let slot = if hole.data { self.func.data.get_mut(at) } else { self.func.extra.get_mut(at) };
            *slot.ok_or(missing)? = value;
        }
        Ok((self.func, self.stats))
    }

    /// The output value a [`PENDING`] word stands for: a chain of aliases (an `extract` of a
    /// `splat` of a later value). Compress shared tails after checking for cycles.
    fn resolve(&mut self, first: u32) -> Result<u32, LegalizeError> {
        let missing = LegalizeError::full("pending alias");
        let mut word = first;
        let mut steps = 0usize;
        while word & PENDING != 0 && word != NONE {
            if steps >= self.pending.len() {
                return Err(self.refuse(0, "a use that names itself (a cycle of aliases)"));
            }
            steps += 1;
            let (old, lane) = *self.pending.get(crate::index(word & !PENDING)).ok_or(missing)?;
            let at = *self.map.get(crate::index(old)).ok_or(missing)?;
            if at == NONE {
                return Err(self.refuse(crate::index(old), "a use of a value that is never defined"));
            }
            word = match self.view.ty(crate::Value(old)).is_vector() {
                true => *self.lanes.get(crate::index(at)..).and_then(|s| s.get(crate::index(lane))).ok_or(missing)?,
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
            let (old, lane) = *self.pending.get(crate::index(alias & !PENDING)).ok_or(missing)?;
            let at = self.map.get_mut(crate::index(old)).ok_or(missing)?;
            let slot = if self.view.ty(crate::Value(old)).is_vector() {
                self.lanes.get_mut(crate::index(*at)..).and_then(|s| s.get_mut(crate::index(lane))).ok_or(missing)?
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
        self.view.ty(crate::Value(value))
    }

    /// The `k`th operand word of input instruction `inst`, for an operation whose layout is
    /// one `Value` in `data` (`k` = 0) or whose operands start with `k + 1` single words.
    pub(super) fn word(&self, inst: usize, k: usize) -> u32 {
        let mut operands = self.view.operands(inst);
        for _ in 0..k {
            operands.word();
        }
        operands.word()
    }

    /// Lane `lane` of input value `old` as an output value word: the value itself for a
    /// scalar, its lane for a vector; a [`PENDING`] word when it is not made yet.
    pub(super) fn get(&mut self, old: u32, lane: u32) -> u32 {
        let ty = self.ty_of(old);
        if ty.is_vector() && self.kept(crate::index(old)) {
            return self.extract_lane(old, lane, ty);
        }
        self.slot(old, lane)
    }

    fn slot(&mut self, old: u32, lane: u32) -> u32 {
        let Some(&at) = self.map.get(crate::index(old)) else {
            self.bad_layout = Some("missing input value");
            return NONE;
        };
        if at != NONE {
            if !self.ty_of(old).is_vector() {
                return at;
            }
            let Some(&word) = self.lanes.get(crate::index(at)..).and_then(|s| s.get(crate::index(lane))) else {
                self.bad_layout = Some("missing vector lane");
                return NONE;
            };
            return word;
        }
        let Ok(id) = u32::try_from(self.pending.len()) else {
            self.bad_layout = Some("pending operand table overflow");
            return NONE;
        };
        if id >= PENDING - 1 {
            self.bad_layout = Some("pending operand collides with reserved value");
            return NONE;
        }
        self.pending.push((old, lane));
        PENDING | id
    }

    /// Records input `inst`'s output: a scalar value.
    pub(super) fn set(&mut self, inst: usize, value: u32) {
        if let Some(slot) = self.map.get_mut(inst) {
            *slot = value;
        } else {
            self.bad_layout = Some("missing output value slot");
        }
    }

    /// Starts input `inst`'s output, a vector: its lanes follow by [`Out::push_lane`], in
    /// order, with no other vector's between.
    pub(super) fn begin_lanes(&mut self, inst: usize) {
        self.start_parts(inst);
        self.count_scalarized(1);
    }

    fn count_scalarized(&mut self, count: u32) {
        match self.stats.scalarized.checked_add(count) {
            Some(total) => self.stats.scalarized = total,
            None => self.bad_layout = Some("scalarization count overflow"),
        }
    }

    fn start_parts(&mut self, inst: usize) {
        match u32::try_from(self.lanes.len()) {
            Ok(at) if at != NONE => self.set(inst, at),
            Ok(_) | Err(_) => self.bad_layout = Some("vector lane table overflow"),
        }
    }

    pub(super) fn push_lane(&mut self, value: u32) {
        self.lanes.push(value);
    }

    // Writing the output.

    /// Appends one instruction; its value.
    pub(super) fn raw(&mut self, op: Op, flags: u8, ty: Ty, data: u32, attrs: u32) -> u32 {
        let Ok(at) = u32::try_from(self.func.ops.len()) else {
            self.bad_layout = Some("instruction table overflow");
            return NONE;
        };
        if at >= PENDING {
            self.bad_layout = Some("instruction collides with pending operand");
            return NONE;
        }
        self.func.ops.push(op.to_byte());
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
            let at = self.extra_at();
            self.holes.push(Hole { data: false, at });
        }
        self.func.extra.push(value);
    }

    pub(super) fn extra_at(&mut self) -> u32 {
        u32::try_from(self.func.extra.len()).unwrap_or_else(|_| {
            self.bad_layout = Some("operand table overflow");
            NONE
        })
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
                let at = self.raw(op, flags, ty, value, 0);
                if value & PENDING != 0 {
                    self.holes.push(Hole { data: true, at });
                }
                at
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
            return self.raw(Op::Iconst, 0, ty, crate::arith::low_u32(value), 0);
        }
        let shift = 128 - bits;
        let signed = i128::from_ne_bytes((value << shift).to_ne_bytes()) >> shift;
        match i32::try_from(signed) {
            Ok(small) => self.raw(Op::Iconst, 0, ty, u32::from_ne_bytes(small.to_ne_bytes()), 0),
            Err(_) => {
                let start = self.extra_at();
                for word in 0..ty.const_words() {
                    self.push_word(crate::arith::low_u32(value >> (32 * word)));
                }
                self.raw(Op::IconstWide, 0, ty, start, 0)
            }
        }
    }

    /// A float constant of scalar type `ty` of the bits `bits`, as [`crate::Builder::fconst`]
    /// encodes one.
    pub(super) fn fconst(&mut self, ty: Ty, bits: u128) -> u32 {
        if ty == Ty::F16 {
            return self.raw(Op::Fconst, 0, ty, crate::arith::low_u32(bits) & 0xffff, 0);
        }
        if ty == Ty::F32 {
            return self.raw(Op::Fconst, 0, ty, crate::arith::low_u32(bits), 0);
        }
        let start = self.extra_at();
        for word in 0..ty.const_words() {
            self.push_word(crate::arith::low_u32(bits >> (32 * word)));
        }
        self.raw(Op::FconstWide, 0, ty, start, 0)
    }

    /// `icmp cond a, b`.
    pub(super) fn icmp(&mut self, cond: IntCond, a: u32, b: u32) -> u32 {
        self.emit(Op::Icmp, 0, Ty::I1, cond.word(), &[a, b])
    }

    /// A call of routine `r` with `args`: its one result.
    pub(super) fn routine(&mut self, inst: usize, r: SoftFloat, args: &[u32]) -> Result<u32, LegalizeError> {
        let callee = match &self.routines {
            Bindings::Local(rows) => rows.routine(r).ok_or(LegalizeError::NoRoutine(r))?,
            Bindings::External(resolve) => {
                let place = resolve(r).ok_or(LegalizeError::NoRoutine(r))?;
                let rec = RefRec { place, kind: RefKind::Func.to_word() };
                let refs = &mut self.func.refs;
                let row = refs.iter().position(|&entry| entry == rec).unwrap_or(refs.len());
                if row >= crate::index(NONE) {
                    return Err(LegalizeError::full("references"));
                }
                if row == refs.len() {
                    refs.push(rec);
                }
                let Ok(id) = u32::try_from(row) else { return Err(LegalizeError::full("references")) };
                RefId(id)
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
        let Ok(count) = u32::try_from(args.len()) else { return Err(LegalizeError::full("arguments")) };
        self.push_word(count);
        for &arg in args {
            self.push_value(arg);
        }
        self.stats.calls = self.stats.calls.checked_add(1).ok_or(LegalizeError::full("routine calls"))?;
        self.stats.routines |= r.bit();
        Ok(self.raw(Op::Call, 0, ret, start, 0))
    }

    /// The row of the C signature `(params) -> (ret)`, made once.
    fn sig_of(&mut self, params: &[Ty], ret: Ty) -> Result<SigId, LegalizeError> {
        let full = LegalizeError::full("signature parameters");
        let Ok(count) = u16::try_from(params.len()) else { return Err(full) };
        let rec = |ty: Ty| ParamRec { facts: 0, ty: ty.0, ext: Ext::None.to_byte(), kind: ParamKind::Value.to_byte() };
        for (row, have) in self.func.sigs.iter().enumerate() {
            if have.conv != Conv::C.to_byte() || have.bits != 0 || usize::from(have.params) != params.len() || have.rets != 1 {
                continue;
            }
            let recs = self.func.sig_params.get(crate::index(have.first)..).ok_or(full)?;
            let result = recs.get(params.len()).ok_or(full)?;
            let same = params.iter().zip(recs).all(|(&ty, have)| *have == rec(ty)) && *result == rec(ret);
            if same {
                let Ok(id) = u32::try_from(row) else { return Err(LegalizeError::full("signatures")) };
                return Ok(SigId(id));
            }
        }
        let Ok(row) = u32::try_from(self.func.sigs.len()) else { return Err(LegalizeError::full("signatures")) };
        let Ok(first) = u32::try_from(self.func.sig_params.len()) else { return Err(LegalizeError::full("signature parameters")) };
        for &ty in params {
            self.func.sig_params.push(rec(ty));
        }
        self.func.sig_params.push(rec(ret));
        self.func.sigs.push(SigRec {
            first,
            params: count,
            rets: 1,
            conv: Conv::C.to_byte(),
            bits: 0,
            pad: [0; 2],
        });
        Ok(SigId(row))
    }

    /// The `attrs` word of lane access at byte `offset` from a vector access with `attrs`:
    /// its alignment claim lowered to what the lane's address keeps, its range dropped (a
    /// promise of the whole vector's scalar, which a lane does not have; dropping a promise
    /// never makes code wrong), the rest kept (each holds of every lane).
    pub(super) fn lane_attrs(&mut self, attrs: u32, offset: u32) -> Result<u32, LegalizeError> {
        let Some(row) = attrs.checked_sub(1) else { return Ok(0) };
        let full = LegalizeError::full("memory attributes");
        let rec = self.view.mem_attrs.get(crate::index(row)).ok_or(full)?;
        let align = match offset {
            0 => rec.align,
            offset => {
                let Ok(zeros) = u8::try_from(offset.trailing_zeros()) else { return Err(full) };
                rec.align.min(zeros)
            }
        };
        let lane = MemAttrsRec { range: 0, align, src_align: 0, pointee_align: rec.pointee_align, bits: rec.bits };
        // A row that claims nothing is written as none (verify.rs, `mem_attrs`): a byte lane
        // at an odd offset keeps no alignment, and may keep nothing else.
        if lane == MemAttrsRec::default() {
            return Ok(0);
        }
        if let Some(row) = self.func.mem_attrs.iter().position(|have| *have == lane) {
            let Ok(row) = u32::try_from(row) else { return Err(full) };
            return row.checked_add(1).ok_or(full);
        }
        self.func.mem_attrs.push(lane);
        let Ok(count) = u32::try_from(self.func.mem_attrs.len()) else { return Err(full) };
        Ok(count)
    }

    // The instructions.

    fn inst(&mut self, inst: usize) -> Result<(), LegalizeError> {
        let view = self.view;
        let op = view.op(inst);
        let ty = Ty(*view.tys.get(inst).ok_or_else(|| self.refuse(inst, "missing type"))?);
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
        let [first, ..] = args;
        let src = self.ty_of(first);
        let args = args.get_mut(..n).ok_or_else(|| self.refuse(inst, "too many scalar operands"))?;
        for arg in args.iter_mut() {
            *arg = self.get(*arg, 0);
        }
        let value = self.lower_scalar(inst, op, self.view.flags(inst).0, cond, ty, src, args)?;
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
        let flags = view.flags(inst).0;
        let attrs = *view.attrs.get(inst).ok_or_else(|| self.refuse(inst, "missing attributes"))?;
        let value = match op.info().layout {
            Layout::None => self.raw(op, flags, ty, 0, attrs),
            Layout::Data(Field::Value) => {
                let operand = view.operands(inst).word();
                let renamed = self.operand(inst, operand, piece)?;
                let at = self.raw(op, flags, ty, renamed, attrs);
                if renamed & PENDING != 0 {
                    self.holes.push(Hole { data: true, at });
                }
                at
            }
            Layout::Data(_) => self.raw(op, flags, ty, view.operands(inst).word(), attrs),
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
        let invalid = self.refuse(inst, "malformed operand list");
        let start = *view.data.get(inst).ok_or(invalid)?;
        let words = view.extra.get(crate::index(start)..).ok_or(invalid)?;
        let ty = Ty(*view.tys.get(inst).ok_or(invalid)?);
        crate::op::rewrite_fields(words, fields, ty, view.tys, &mut Piece { out: self, inst, piece })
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
            count = count.checked_add(pieces).ok_or(LegalizeError::full("target arguments"))?;
        }
        *self.func.extra.get_mut(count_at).ok_or(LegalizeError::full("target arguments"))? = count;
        Ok(())
    }
}

/// Rename a single register part. Only block arguments change arity.
struct Piece<'s, 'v, 'r, 'a> {
    out: &'s mut Out<'v, 'r, 'a>,
    inst: usize,
    piece: u32,
}

impl crate::op::RewriteSink for Piece<'_, '_, '_, '_> {
    type Error = LegalizeError;

    fn put_value(&mut self, value: u32) -> Result<(), Self::Error> {
        let renamed = self.out.operand(self.inst, value, self.piece)?;
        self.out.push_value(renamed);
        Ok(())
    }

    fn put_target(&mut self, block: u32, args: &[u32]) -> Result<(), Self::Error> {
        self.out.target(block, args)
    }

    fn put_block(&mut self, block: u32) -> Result<(), Self::Error> {
        self.out.push_word(block);
        Ok(())
    }

    fn put_slot(&mut self, slot: u32) -> Result<(), Self::Error> {
        self.out.push_word(slot);
        Ok(())
    }

    fn push_word(&mut self, word: u32) {
        self.out.push_word(word);
    }

    fn push_words(&mut self, words: &[u32]) {
        self.out.func.extra.extend_from_slice(words);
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
