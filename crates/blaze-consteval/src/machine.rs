//! The machine: one evaluation runs code (`code`), each body compiled once at its instance into
//! a flat list of operations over numbered registers, with a stack of frames and no recursion
//! on the input (consteval.md, "The machine"). Each operation run is one step of the bound;
//! each byte allocated counts against the memory bound; each call against the depth.

mod code;
mod portable;
mod late;
#[cfg(test)]
mod late_tests;

use core::alloc::Allocator;

use blaze_air::const_eval_seam::{ConstTryFailure, ConstTryPayload};
use blaze_build::code_hash::{self, FnCode, FnCodeHashError};
use blaze_build::data::DataRead;
use blaze_build::vtable::{VtableKey, VtableRef, vtable_key};
use blaze_build::{Instance, InstanceKey, instance_key};
use blaze_hash::{HashMap, HashSet, cap::OrderSet};
use blaze_ids::{ContentId, Hasher};
use blaze_own::{Alloc, AllocFailure, DropWith, LenIdx, LinearGuard, Vec, cap};
use blaze_ty::unified::{ConstValId, ConstValRef};
use blaze_typeck::{AdtKind, BinOp, FloatTy, IntTy, ItemKey, List, Mutbl, Name, PNode, PTy, PTys, PortableTys, UintTy, UnOp};

pub use code::Codes;
use code::{Code, CodeTable, EnumFacts, Meta, Num, Op, Reg, StrKind, TyInfo, Valid};
pub(crate) use portable::type_list;

// The rules on bits live in `arith` (rule 30); `code`, `late` and the tests reach them here.
pub(crate) use crate::arith::{Plant, int_binop, mask, sext};
use crate::arith::{int_info_for_layout, num_cast_for_layout, smax, smin, umax};
use crate::error::{At, ConstError, Op as Arith, PanicPart, Refusal};
use crate::layout::{self, IntRepr, Layout, LayoutCx, PtrBytes, TargetLayout};
#[cfg(test)]
use crate::mem::PTR;
use crate::mem::{AllocId, INT_META, Memory, NO_ALLOC, Origin, Pointer, Scalar};
use crate::record::{ConstFn, ConstRecord, ConstTypeId, ConstVtable, DataAlloc, DataRecord, DataReloc, DataTarget, RecordKey, TypeIdTarget, frt_hash};
use crate::soft::Format;
use crate::{ConstWorld, Intrinsic, Limits, host_count, host_index};

#[inline]
fn code_row<'a, T: Copy>(rows: &[T], index: u32, what: &'static str) -> R<'a, T> {
    rows.get(host_index(index)).copied().ok_or(malformed(what))
}

/// Part and argument ranges are encoded in u32 rows, even on a wider host.
fn code_rows<'a, 'c, T>(rows: &'c [T], (start, len): (u32, u32)) -> R<'a, &'c [T]> {
    let end = start.checked_add(len).ok_or(malformed("code row range overflow"))?;
    rows.get(host_index(start)..host_index(end)).ok_or(malformed("row range past its code table"))
}

/// What a record or body an evaluation lacks is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NeedKind {
    /// Another constant's (or static's) value record: evaluate it first.
    Value,
    /// A body not checked yet: check it first.
    Body,
}

/// The one thing an evaluation stopped for: the item and its ground arguments (a list of the
/// caller's ground table).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Need {
    pub kind: NeedKind,
    pub item: ItemKey,
    pub args: List,
}

/// A result, or what it needs first.
#[derive(Debug, PartialEq, Eq)]
pub enum Answer<T> {
    Done(T),
    Need(Need),
}

/// What [`value_of`] gives.
pub type Outcome<'a> = Answer<ConstRecord<Alloc<'a>>>;

/// How an evaluation stopped early.
enum Stop<'a> {
    Need(Need),
    Refused(Refusal<'a>),
}

impl<'a> From<Refusal<'a>> for Stop<'a> {
    fn from(r: Refusal<'a>) -> Stop<'a> {
        Stop::Refused(r)
    }
}

/// A layout that reads a discriminant not made yet: the discriminant's value is the need.
impl<'a> From<layout::Stop> for Stop<'a> {
    fn from(s: layout::Stop) -> Stop<'a> {
        match s {
            layout::Stop::Refused(r) => Stop::Refused(r),
            layout::Stop::Need(item) => Stop::Need(Need { kind: NeedKind::Value, item, args: List::EMPTY }),
        }
    }
}

type R<'a, T> = Result<T, Stop<'a>>;

const SCRATCH_CAPACITY: &str = "constant evaluation scratch capacity overflow";
const SCRATCH_REFUSED: &str = "allocator refused constant evaluation scratch storage";

pub(crate) fn scratch_failure<'a>(error: AllocFailure) -> Refusal<'a> {
    match error {
        AllocFailure::CapacityOverflow { .. } => Refusal::Unsupported { what: SCRATCH_CAPACITY },
        AllocFailure::Refused { .. } => Refusal::Unsupported { what: SCRATCH_REFUSED },
    }
}

impl From<AllocFailure> for Stop<'_> {
    fn from(error: AllocFailure) -> Self {
        Stop::Refused(scratch_failure(error))
    }
}

impl<T> From<blaze_own::Refused<T>> for Stop<'_> {
    fn from(error: blaze_own::Refused<T>) -> Self {
        error.why.into()
    }
}

// Keep teardown on every early return, including a suspended evaluation.
pub(crate) fn scratch_vec<'a, T: 'a>(alloc: Alloc<'a>) -> LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'a> {
    LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc))
}

// Inlined: `ok_or(malformed(..))` on the step loop's paths then builds nothing (a call each
// was 3% of LVL's samples).
#[inline(always)]
const fn malformed<'a>(what: &'static str) -> Stop<'a> {
    Stop::Refused(Refusal::Malformed { what })
}

// TryFromIntError has no payload. Keep the failed width and its use in
// the diagnostic, even when the target width depends on the host.
fn malformed_integer<'a>(what: &'static str) -> impl FnOnce(core::num::TryFromIntError) -> Stop<'a> {
    move |_| malformed(what)
}

pub(super) fn ground_failure<'a>(error: blaze_typeck::CheckError) -> Refusal<'a> {
    use blaze_typeck::{CheckError, Limit};
    if let CheckError::Limit(Limit::Allocation(cause)) = error {
        scratch_failure(cause)
    } else if let CheckError::Limit(Limit::Table) = error {
        Refusal::Malformed { what: "the ground table is full" }
    } else if let CheckError::Limit(_) = error {
        Refusal::Unsupported { what: "ground type table limit exceeded" }
    } else {
        Refusal::Malformed { what: "invalid ground type or argument list" }
    }
}

fn key_failure<'a>(error: blaze_build::BuildError) -> Stop<'a> {
    use blaze_build::BuildError;
    use blaze_build::vtable::VtableError;
    if let BuildError::Erasure(cause) = error {
        Stop::Refused(ground_failure(cause))
    } else if let BuildError::Vtable { error: VtableError::Allocation(cause), .. } = error {
        Stop::Refused(scratch_failure(cause))
    } else if let BuildError::Malformed { what } = error {
        malformed(what)
    } else if let BuildError::UnsupportedSig { what } = error {
        unsupported(what)
    } else {
        Stop::Refused(layout::ground_refusal(&error, None, Refusal::Malformed { what: "invalid instance key inputs" }))
    }
}

fn data_failure<'a>(error: blaze_build::data::DataError) -> Stop<'a> {
    use blaze_build::data::DataError;
    match error {
        DataError::Empty => malformed("a record with no allocation"),
        DataError::Align { .. } => malformed("a record allocation with excessive alignment"),
        DataError::Reloc { .. } => malformed("an out-of-bounds, overlapping or unordered relocation"),
        DataError::Local { .. } => malformed("a relocation past the record's allocations"),
        DataError::NoStatic { static_ } => Stop::Refused(Refusal::Missing { what: "static", item: static_ }),
        DataError::Twice { .. } => malformed("duplicate records for a static"),
        DataError::TooLarge => malformed("a record exceeding the data format's size limit"),
        DataError::Memory(cause) => Stop::Refused(scratch_failure(cause)),
        DataError::NoFn { .. } => malformed("a missing function address"),
        DataError::Placement => malformed("invalid record placement"),
        DataError::NoVtable { .. } => malformed("a missing vtable address"),
    }
}

#[inline(always)]
const fn unsupported<'a>(what: &'static str) -> Stop<'a> {
    Stop::Refused(Refusal::Unsupported { what })
}

/// Ground argument keys alone do not cover a caller-defined type's layout
/// or method implementations. Walk the portable type DAG once for their owners.
fn reflected_arguments<'a>(
    args: List, ground: PTys<'_>, alloc: Alloc<'a>,
) -> R<'a, LinearGuard<cap::Vec<ItemKey>, impl FnOnce(cap::Vec<ItemKey>) + 'a>> {
    let mut owners = scratch_vec(alloc);
    let mut result = Ok(());
    code_hash::visit_arguments(args, ground, alloc, |item| {
        if result.is_ok() {
            result = with alloc = alloc { owners.try_push(item) };
        }
    }).map_err(|error| unsupported(error.what()))?;
    result?;
    Ok(owners)
}

// A missing identity must be rejected *before* mixing in a closure ordinal or
// generic arguments. Even an empty argument list hashes zero to a nonzero key.
fn reflected_instance<'a>(
    code: ContentId,
    ordinal: Option<u32>,
    args: List,
    ground: PTys<'_>,
    alloc: Alloc<'_>,
) -> R<'a, [u8; 32]> {
    if code.0 == [0; 32] {
        return Err(unsupported(FnCodeHashError::MissingBody.what()));
    }
    let digest = blaze_build::intrinsics::fn_code_id(code, ordinal, args, ground, alloc)
        .map_err(key_failure)?;
    if digest == [0; 32] {
        return Err(malformed("code reflection produced a zero instance identity"));
    }
    Ok(digest)
}

#[cfg(test)]
#[test]
fn reflection_visits_nested_nominal_arguments_once() {
    let alloc = blaze_own::testing::heap().alloc();
    let nodes = [PNode::Adt(ItemKey(7), List::EMPTY), PNode::Ref(Mutbl::Not, PTy(0))];
    let args = [PTy(1), PTy(1), PTy(0)];
    let ground = PTys::flat(&nodes, &args);
    let Ok(owners) = reflected_arguments(List { start: 0, len: 3 }, ground, alloc) else {
        panic!("expected the nominal argument walk to succeed");
    };
    assert_eq!(owners.as_slice(), &[ItemKey(7)]);
    assert!(reflected_arguments(List { start: 0, len: 4 }, ground, alloc).is_err());
    let cycle = [PNode::Slice(PTy(0))];
    assert!(reflected_arguments(List { start: 2, len: 1 }, PTys::flat(&cycle, &args), alloc).is_err());
    let projected = [
        PNode::Bool,
        PNode::ExProj { trait_: ItemKey(u128::MAX), name: Name(1), args: List::EMPTY, term: PTy(0) },
    ];
    assert!(reflected_arguments(List { start: 0, len: 1 }, PTys::flat(&projected, &args), alloc).is_err());
}

#[cfg(test)]
#[test]
fn a_symbol_alone_cannot_authorize_reflection() {
    let world = crate::fixture::World::new();
    let item = ItemKey(7);
    assert_ne!(world.code_id(item), ContentId([0; 32]));
    assert_eq!(world.transitive_code_id(item, &[]), Err(FnCodeHashError::MissingWorld));
}

#[cfg(test)]
#[test]
fn reflection_refuses_zero_before_specializing_functions_and_closures() {
    let heap = blaze_own::testing::heap();
    for ordinal in [None, Some(0)] {
        assert!(matches!(
            reflected_instance(ContentId([0; 32]), ordinal, List::EMPTY, PTys::EMPTY, heap.alloc()),
            Err(Stop::Refused(Refusal::Unsupported { .. }))
        ));
        assert!(reflected_instance(ContentId([1; 32]), ordinal, List::EMPTY, PTys::EMPTY, heap.alloc()).is_ok());
    }
}

fn evaluation_target<'a>(layout: &impl Layout, item: ItemKey) -> Result<TargetLayout, ConstError<'a>> {
    layout.target_layout().ok_or(ConstError {
        constant: item,
        at: None,
        refusal: Refusal::Malformed { what: "an unsupported target pointer width" },
    })
}

/// The value of `item` (a const, a static, an inline const, an explicit discriminant) at
/// ground arguments `args` (a list of `ground`), as its record. The builder's seam
/// (consteval.md, "Seams"): one call per constant used, its record placed as data. `codes` is
/// the unit's compiled bodies: it lives as long as `ground` and `layout`, whose ids it holds.
pub fn value_of<'a, W: ConstWorld, L: Layout, A: Allocator + Copy>(
    world: &W,
    layout: &mut L,
    codes: &mut Codes<A>,
    item: ItemKey,
    args: List,
    ground: &mut PortableTys<'_>,
    limits: Limits,
    alloc: Alloc<'a>,
) -> Result<Outcome<'a>, ConstError<'a>> {
    let Codes { table, work } = codes;
    let target = evaluation_target(layout, item)?;
    let mut m = Machine::new(world, layout, target, ground, limits, alloc, work);
    let out = m.evaluate(table, item, args);
    let at = m.at;
    match out {
        Ok(record) => Ok(Answer::Done(record)),
        Err(Stop::Need(n)) => Ok(Answer::Need(n)),
        Err(Stop::Refused(refusal)) => Err(ConstError { constant: item, at, refusal }),
    }
}

/// Execute a resolved, monomorphic predicate with ordinary call registers.
/// A missing dependency, refusal or non-boolean result leaves the runtime check intact.
pub(crate) fn eval_predicate<'a>(
    world: &impl ConstWorld,
    rule: crate::const_requires::RequiresPredicate<'a>,
    args: &[blaze_air::const_eval_seam::RequiresArgBinding<'_>],
) -> Option<bool> {
    use blaze_air::const_eval_seam::RequiresConstVal as Arg;

    let Ok(Some(body)) = world.body(rule.item) else { return None };
    let target = rule.target_layout()?;
    if body.body.params.len() != args.len() {
        return None;
    }
    let alloc = rule.alloc;
    let mut layout = crate::Layouts::with_target_in(rule.ptr_bytes, rule.arch, alloc);
    let mut ground = PortableTys::new_in(alloc);
    let Codes { mut table, mut work } = Codes::new_in(alloc);
    let mut m = Machine::new(world, &mut layout, target, &mut ground, Limits::DEFAULT, alloc, &mut work);
    let result = (|| -> R<'a, Val> {
        table.begin_evaluation(target)?;
        let ci = m.code(&mut table, rule.item, List::EMPTY, &[])?;
        let code = table.list.get(host_index(ci)).ok_or(malformed("missing predicate code"))?;
        if m.node(code.ret)? != PNode::Bool || host_index(code.params) != args.len() || code.params > code.regs {
            return Err(malformed("invalid predicate signature"));
        }
        m.enter(&table, ci, 0, 0)?;
        let mismatch = || malformed("predicate binding does not match its parameter");
        for (reg, (&pat, arg)) in (0..code.params).zip(body.body.params.iter().zip(args)) {
            let ty = *body.pat_ty.get(pat.ix()).ok_or_else(mismatch)?;
            let node = portable::node(body.types, ty)?;
            let value = match arg.value {
                Arg::Bool(b) if node == PNode::Bool => Val::int(u128::from(b)),
                Arg::Char(c) if node == PNode::Char => Val::int(u128::from(u32::from(c))),
                Arg::Unit if matches!(node, PNode::Tuple(list) if list.len == 0) => Val::Zst,
                Arg::Int(i) if matches!(node, PNode::Int(_)) => {
                    let (bits, _) = int_info_for_layout(node, m.target).ok_or_else(mismatch)?;
                    if !(smin(bits)..=smax(bits)).contains(&i) { return Err(mismatch()) }
                    Val::int(mask(u128::from_ne_bytes(i.to_ne_bytes()), bits))
                }
                Arg::Uint(i) if matches!(node, PNode::Uint(_)) => {
                    let (bits, _) = int_info_for_layout(node, m.target).ok_or_else(mismatch)?;
                    if i > umax(bits) { return Err(mismatch()) }
                    Val::int(i)
                }
                Arg::Str(s) => {
                    let PNode::Ref(Mutbl::Not, inner) = node else { return Err(mismatch()) };
                    if portable::node(body.types, inner)? != PNode::Str { return Err(mismatch()) }
                    m.static_str(s.as_bytes())?
                }
                Arg::Bytes(bytes) => {
                    let PNode::Ref(Mutbl::Not, inner) = node else { return Err(mismatch()) };
                    let PNode::Slice(elem) = portable::node(body.types, inner)? else { return Err(mismatch()) };
                    if portable::node(body.types, elem)? != PNode::Uint(UintTy::U8) { return Err(mismatch()) }
                    m.static_str(bytes)?
                }
                Arg::Bool(_) | Arg::Char(_) | Arg::Unit | Arg::Int(_) | Arg::Uint(_) => return Err(mismatch()),
            };
            m.set(0, reg, Out::val(value))?;
        }
        m.run(&mut table)
    })();
    let Ok(value) = result else { return None };
    let bits = value.as_int()?;
    (bits <= 1).then_some(bits == 1)
}

/// An array length or a const generic argument of type `usize`: the value of the anonymous
/// const `item` (the length's expression) as a `u64`, and its record to keep. The checker's
/// seam: `World::const_value` answers from the record.
pub fn eval_len<'a, W: ConstWorld, L: Layout, A: Allocator + Copy>(
    world: &W,
    layout: &mut L,
    codes: &mut Codes<A>,
    item: ItemKey,
    ground: &mut PortableTys<'_>,
    limits: Limits,
    alloc: Alloc<'a>,
) -> Result<Answer<(u64, ConstRecord<Alloc<'a>>)>, ConstError<'a>> {
    Ok(match value_of(world, layout, codes, item, List::EMPTY, ground, limits, alloc)? {
        Answer::Done(record) => {
            let target = evaluation_target(layout, item)?;
            let n = len_of(&record, target.ptr_bytes).map_err(|refusal| ConstError { constant: item, at: None, refusal })?;
            Answer::Done((n, record))
        }
        Answer::Need(n) => Answer::Need(n),
    })
}

/// A `usize` constant's value from its record.
fn len_of<'a, A: core::alloc::Allocator>(record: &ConstRecord<A>, ptr_bytes: PtrBytes) -> Result<u64, Refusal<'a>> {
    let width = ptr_bytes.bytes_u64();
    let root = record.data.allocs.first().ok_or(Refusal::Malformed { what: "a record with no root" })?;
    if !root.relocs.is_empty() {
        return Err(Refusal::PointerAsInt);
    }
    if host_count(root.bytes.len()) != width {
        return Err(Refusal::Malformed { what: "a length of the wrong target width" });
    }
    if record.init_masks.len() != record.data.allocs.len() {
        return Err(Refusal::Malformed { what: "a length record with mismatched initialization masks" });
    }
    let first = record.init_masks.first().ok_or(Refusal::Malformed { what: "a length without an initialization mask" })?;
    let &[mask] = first.as_slice() else {
        return Err(Refusal::Malformed { what: "a length without exactly one initialization word" });
    };
    if u64::from(mask.trailing_ones()) < width {
        return Err(Refusal::Uninit { offset: u64::from(mask.trailing_ones()) });
    }
    let mut b = [0; 8];
    b.get_mut(..root.bytes.len())
        .ok_or(Refusal::Malformed { what: "a length wider than 64 bits" })?
        .copy_from_slice(&root.bytes);
    Ok(u64::from_le_bytes(b))
}

/// The discriminant of variant `variant` of enum `adt` (the Reference, "Enumerations":
/// "Discriminants"): its explicit value, or the previous variant's plus one, the first's 0,
/// in the declared integer type, C int for bare `repr(C)`, or target `isize` otherwise.
pub fn eval_discriminant<'a, W: ConstWorld>(world: &W, layout: &impl Layout, adt: ItemKey, variant: u32, alloc: Alloc<'a>) -> Result<Answer<i128>, ConstError<'a>> {
    discriminant_with_plant(world, layout, adt, variant, Plant::None, alloc)
}

pub(crate) fn discriminant_with_plant<'a, W: ConstWorld>(world: &W, layout: &impl Layout, adt: ItemKey, variant: u32, plant: Plant, alloc: Alloc<'a>) -> Result<Answer<i128>, ConstError<'a>> {
    let mut reads = scratch_vec(alloc);
    match discriminant_planted(world, layout, adt, variant, &mut reads, alloc, plant) {
        Ok(v) => Ok(Answer::Done(v)),
        Err(Stop::Need(n)) => Ok(Answer::Need(n)),
        Err(Stop::Refused(refusal)) => Err(ConstError { constant: adt, at: None, refusal }),
    }
}

/// The discriminant of `variant` of `adt` (`eval_discriminant`'s rule), reading explicit
/// discriminants' records.
fn discriminant_planted<'a, W: ConstWorld>(
    world: &W,
    layout: &impl Layout,
    adt: ItemKey,
    variant: u32,
    reads: &mut cap::Vec<ContentId>,
    alloc: Alloc<'a>,
    plant: Plant,
) -> R<'a, i128> {
    let def = world.adt(adt).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: adt }))?;
    if def.kind != AdtKind::Enum {
        return Err(malformed("an enum discriminant requested for a non-enum ADT"));
    }
    if host_index(variant) >= def.variants.len() {
        return Err(malformed("a discriminant past its enum"));
    }
    let variant = if plant == Plant::DiscriminantOffByOne { variant.saturating_sub(1) } else { variant };
    let target = layout.target_layout().ok_or_else(|| unsupported("an unsupported integer pointer width"))?;
    if target.ptr_bytes.bytes_u64() != layout.ptr_bytes() {
        return Err(unsupported("an unsupported integer pointer width"));
    }
    let repr = discriminant_repr(world, target, adt)?;
    let mut base: i128 = 0;
    let mut from = 0u32;
    let mut j = variant;
    loop {
        if let Some(d) = explicit_discriminant(world, target, adt, j, repr, reads, alloc)? {
            base = d;
            from = j;
            break;
        }
        if j == 0 {
            break;
        }
        j -= 1;
    }
    let value = advance_discriminant(base, variant - from, repr)
        .ok_or(Stop::Refused(Refusal::DiscriminantOverflow { variant }))?;
    discriminant_fits(value, variant, repr)
}

#[cfg(test)]
#[test]
fn discriminant_requires_an_enum_variant() {
    let alloc = blaze_own::testing::heap().alloc();
    let layouts = crate::Layouts::new_in(alloc);
    let mut world = crate::fixture::World::new();
    let s = world.strukt("S", &[("x", "u8")]);
    let e = world.enum_("E", None, &[("A", &[], None)]);
    world.assert_build();
    for (adt, variant) in [(s, 0), (e, 1)] {
        assert!(matches!(eval_discriminant(&world, &layouts, adt, variant, alloc),
            Err(ConstError { refusal: Refusal::Malformed { .. }, .. })));
    }
}

// Unsigned 128-bit discriminants use the entire i128 bit pattern. Advancing
// through the sign bit is valid for them, but advancing past u128::MAX is not.
fn advance_discriminant(value: i128, by: u32, (bits, signed): (u32, bool)) -> Option<i128> {
    if !signed && bits == 128 {
        u128::from_ne_bytes(value.to_ne_bytes()).checked_add(u128::from(by)).map(|v| i128::from_ne_bytes(v.to_ne_bytes()))
    } else {
        value.checked_add(i128::from(by))
    }
}

/// Every discriminant of enum `adt` (`n` variants), in one pass from the first, pushed on
/// `out`: what `discriminant_planted` gives each variant, without walking back per variant.
fn discriminants_planted<'a, W: ConstWorld>(
    world: &W,
    layout: TargetLayout,
    adt: ItemKey,
    n: u32,
    mut out: impl FnMut(i128) -> R<'a, ()>,
    reads: &mut cap::Vec<ContentId>,
    alloc: Alloc<'a>,
    plant: Plant,
) -> R<'a, ()> {
    let repr = discriminant_repr(world, layout, adt)?;
    let mut previous = None;
    let mut next: Option<i128> = Some(0);
    for v in 0..n {
        let d = match explicit_discriminant(world, layout, adt, v, repr, reads, alloc)? {
            Some(d) => d,
            None => next.ok_or(Stop::Refused(Refusal::DiscriminantOverflow { variant: v }))?,
        };
        let d = discriminant_fits(d, v, repr)?;
        let emitted = if plant == Plant::DiscriminantOffByOne {
            previous.replace(d).unwrap_or(d)
        } else {
            d
        };
        out(emitted)?;
        next = advance_discriminant(d, 1, repr);
    }
    Ok(())
}

/// The integer an enum's discriminants are in: its explicit integer, C int, or target `isize`.
fn discriminant_repr<'a, W: ConstWorld>(world: &W, layout: TargetLayout, adt: ItemKey) -> R<'a, (u32, bool)> {
    // An unmade head is the head's need, as an unanswered `adt` (consts.rs makes it, D194).
    let attrs = world.repr(adt).map_err(|m| Stop::Refused(Refusal::Missing { what: "ADT definition", item: m.item }))?;
    let ptr_bits = u8::try_from(layout.ptr_bits()).map_err(malformed_integer("an oversized integer pointer width"))?;
    let (bits, signed) = match attrs.int {
        Some(IntRepr::Signed(i)) => (i.bit_width(ptr_bits), true),
        Some(IntRepr::Unsigned(u)) => (u.bit_width(ptr_bits), false),
        None if attrs.c => (32, true),
        None => (ptr_bits, true),
    };
    if bits > 128 {
        return Err(malformed("an enum repr wider than 128 bits"));
    }
    Ok((u32::from(bits), signed))
}

/// Variant `v`'s written discriminant `= n`; `None`: none written.
///
/// ONE home (rule 30): the value the layout writes and reads the variant's tag by
/// (`LayoutFacts::discriminant_for_target`, blaze-build layout.rs `enum_`), so the machine's variant of a
/// tag and the tag of a variant agree with every other reader of the enum. The class: the
/// machine read its own answer (`ConstWorld::explicit_discriminant`'s record), front2's world
/// answers that `None` for every variant (its discriminants are the head's, front2 heads.rs
/// `discriminants`), so core's `AlignmentEnum` (`_Align1Shl0 = 1 << 0`, ..) was numbered 0, 1,
/// 2, .. here while its layout's tags are 1, 2, 4, ..: a constant `Alignment` built by variant
/// held 0, and the program's first copy of it found no variant (std hello, 2026-11-17: "the
/// read of the enum's discriminant found no variant's discriminant" in
/// `Layout::from_size_align_unchecked`). The record a world names for the discriminant, when it
/// names one, joins `reads` (the record's key covers it, rule 21).
fn explicit_discriminant<'a, W: ConstWorld>(
    world: &W,
    layout: TargetLayout,
    adt: ItemKey,
    v: u32,
    (bits, signed): (u32, bool),
    reads: &mut cap::Vec<ContentId>,
    alloc: Alloc<'a>,
) -> R<'a, Option<i128>> {
    let written = world.discriminant_for_target(adt, v, layout.ptr_bytes.bytes_u64())
        .map_err(|m| Stop::Need(Need { kind: NeedKind::Value, item: m.item, args: List::EMPTY }))?;
    let Some(d) = written else { return Ok(None) };
    if let Some(item) = world.explicit_discriminant(adt, v) {
        let instance = instance_key(world.code_id(item), List::EMPTY, PTys::EMPTY, alloc).map_err(key_failure)?;
        let key = RecordKey::for_target_layout(instance, layout);
        // A head can supply the number before its target record exists.
        let rec = world.record(key).map_err(|_| Stop::Need(Need { kind: NeedKind::Value, item, args: List::EMPTY }))?;
        if rec.key != key {
            return Err(malformed("a discriminant record for another instance"));
        }
        with alloc = alloc { reads.try_push(key.0)?; }
    }
    // LayoutFacts supplies an evaluated value. Truncating it here would
    // silently turn an out-of-range discriminant into another variant's tag.
    Ok(Some(discriminant_fits(d, v, (bits, signed))?))
}

/// `d`, the discriminant of `variant`, when it fits its enum's integer.
fn discriminant_fits<'a>(d: i128, variant: u32, (bits, signed): (u32, bool)) -> R<'a, i128> {
    let fits = if signed { smin(bits) <= d && d <= smax(bits) } else { u128::from_ne_bytes(d.to_ne_bytes()) <= umax(bits) };
    if !fits {
        return Err(Stop::Refused(Refusal::DiscriminantOverflow { variant }));
    }
    Ok(d)
}

/// The sans-IO loop a driver runs to settle one constant and everything it needs, which names
/// a cycle (consteval.md, "Records and cycles"). The driver asks [`Settle::next`], evaluates it
/// with [`value_of`], and reports [`Settle::done`] or [`Settle::need`].
pub struct Settle<'a> {
    root: ItemKey,
    current: Option<Need>,
    ancestors: cap::Vec<Need>,
    alloc: Alloc<'a>,
    depth: u32,
    parked: Option<cap::Box<Parked<'a>>>,
}

/// Only the root may stay live across a miss. All its dependencies reuse the
/// unit's other workspace, so memory cannot grow by one machine per cycle edge.
struct Parked<'a> {
    work: Work<Alloc<'a>>,
    limits: Limits,
    steps: u64,
    result_align: u8,
}

impl Drop for Settle<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.parked, None).drop_with(self.alloc);
        blaze_own::replace_linear(&mut self.ancestors, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> Settle<'a> {
    /// Settles `root`; needs nest at most `depth` deep (rule 18).
    pub fn new(root: Need, depth: u32, alloc: Alloc<'a>) -> Settle<'a> {
        Settle { root: root.item, current: Some(root), ancestors: cap::Vec::new(), alloc, depth, parked: None }
    }

    /// Evaluate the current need in one unit, retaining a table initializer's
    /// prefix across missing records. The world must grow monotonically and
    /// keep the same code, layouts and ground table throughout this settlement.
    /// Drivers recording inputs separately on every attempt use [`value_of`]
    /// so a final attempt observes all the reads.
    pub fn evaluate<W: ConstWorld, L: Layout>(
        &mut self,
        world: &W,
        layout: &mut L,
        codes: &mut Codes<Alloc<'a>>,
        ground: &mut PortableTys<'_>,
        limits: Limits,
    ) -> Result<Outcome<'a>, ConstError<'a>> {
        let Need { item, args, .. } = self.next().ok_or(ConstError {
            constant: self.root,
            at: None,
            refusal: Refusal::Malformed { what: "evaluation after settlement completed" },
        })?;
        let alloc = self.alloc;
        if !self.ancestors.is_empty() {
            return value_of(world, layout, codes, item, args, ground, limits, alloc);
        }
        let Codes { table, work } = codes;
        // Discard an incompatible prefix, and release the resumed one on
        // completion or refusal. Only another retry transfers it back.
        let mut parked = blaze_own::replace_linear(&mut self.parked, None)
            .map(|p| LinearGuard::new(p, move |p| p.drop_with(alloc)))
            .filter(|p| p.limits == limits);
        let target = evaluation_target(layout, item)?;
        let mut m = match parked.as_mut() {
            None => Machine::new(world, layout, target, ground, limits, alloc, work),
            Some(p) => {
                let Parked { work, steps, result_align, .. } = &mut ***p;
                let mut m = Machine::with_work(world, layout, target, ground, limits, alloc, work);
                m.steps = *steps;
                m.result_align = *result_align;
                m
            }
        };
        // Only settlement can park a stable prefix on a missing constant.
        m.stable_prefix = true;
        match m.evaluate(table, item, args) {
            Ok(record) => Ok(Answer::Done(record)),
            Err(Stop::Refused(refusal)) => Err(ConstError { constant: item, at: m.at, refusal }),
            Err(Stop::Need(n)) => {
                if m.retry_const {
                    // Charge the missing operation only once, when it succeeds.
                    let steps = m.steps.checked_sub(1).ok_or(ConstError {
                        constant: item,
                        at: m.at,
                        refusal: Refusal::Malformed { what: "a retry without a charged instruction" },
                    })?;
                    let result_align = m.result_align;
                    let mut p = match parked {
                        Some(p) => LinearGuard::dismiss(p),
                        None => {
                            let prefix = Parked {
                                work: core::mem::replace(work, Work::new_in(alloc)),
                                limits, steps, result_align,
                            };
                            let slot = with alloc = alloc { cap::Box::try_new(prefix) };
                            slot.map_err(|err| ConstError { constant: item, at: None, refusal: scratch_failure(err.why) })?
                        }
                    };
                    p.steps = steps;
                    p.result_align = result_align;
                    self.parked = Some(p);
                }
                Ok(Answer::Need(n))
            }
        }
    }

    /// The constant to evaluate now; `None` when the root is done.
    pub fn next(&self) -> Option<Need> {
        self.current
    }

    /// The constant `next` gave is evaluated and its record stored.
    pub fn done(&mut self) {
        self.current = self.ancestors.pop();
    }

    /// The constant `next` gave needs `need` first. A value already being settled is a cycle:
    /// refused naming every constant on it.
    pub fn need(&mut self, need: Need) -> Result<(), ConstError<'a>> {
        if need.kind == NeedKind::Value {
            let path = self.ancestors.iter().chain(self.current.iter());
            let cycle = path.clone().position(|n| n.kind == NeedKind::Value && n.item == need.item && n.args == need.args);
            if let Some(first) = cycle {
                let mut chain = Vec::try_with_capacity_in(self.ancestors.len().saturating_add(2) - first, self.alloc)
                    .map_err(|error| ConstError { constant: need.item, at: None, refusal: scratch_failure(error) })?;
                for n in path.skip(first) {
                    chain.push(n.item);
                }
                chain.push(need.item);
                return Err(ConstError { constant: need.item, at: None, refusal: Refusal::Cycle { chain } });
            }
        }
        if self.ancestors.len() + usize::from(self.current.is_some()) >= host_index(self.depth) {
            return Err(ConstError { constant: need.item, at: None, refusal: Refusal::CallDepth { limit: self.depth } });
        }
        if let Some(parent) = self.current {
            with alloc = self.alloc {
                self.ancestors.try_push(parent).map_err(|error| ConstError {
                    constant: need.item, at: None, refusal: scratch_failure(error.why),
                })?;
            }
        }
        self.current = Some(need);
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Value,
    Place,
}

/// Two target words (a wide pointer's address and metadata), held in u64 slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Pair {
    alloc0: u32,
    alloc1: u32,
    bits0: u64,
    bits1: u64,
}

fn scalar_words(value: u128) -> (u64, u64) {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = value.to_le_bytes();
    (u64::from_le_bytes([a, b, c, d, e, f, g, h]), u64::from_le_bytes([i, j, k, l, m, n, o, p]))
}

impl Pair {
    #[inline(always)]
    fn of(a: Scalar, b: Scalar) -> Pair {
        // Both words come from pointer-sized loads, addresses, or u64
        // metadata. Raw construction and unsizing reject wider integers.
        let (alloc0, bits0) = match a {
            Scalar::Int(x) => (NO_ALLOC, scalar_words(x).0),
            Scalar::Ptr(p) => (p.alloc.0, p.offset),
        };
        let (alloc1, bits1) = match b {
            Scalar::Int(x) => (NO_ALLOC, scalar_words(x).0),
            Scalar::Ptr(p) => (p.alloc.0, p.offset),
        };
        Pair { alloc0, alloc1, bits0, bits1 }
    }

    #[inline(always)]
    fn first(self) -> Scalar {
        if self.alloc0 == NO_ALLOC {
            Scalar::Int(u128::from(self.bits0))
        } else {
            Scalar::Ptr(Pointer { alloc: AllocId(self.alloc0), offset: self.bits0 })
        }
    }

    #[inline(always)]
    fn second(self) -> Scalar {
        if self.alloc1 == NO_ALLOC {
            Scalar::Int(u128::from(self.bits1))
        } else {
            Scalar::Ptr(Pointer { alloc: AllocId(self.alloc1), offset: self.bits1 })
        }
    }
}

/// A value: none (zero-sized), a scalar (fast-path <=64-bit int, 128-bit int, or pointer),
/// a pair (a slice's or `str`'s pointer and length), or an aggregate in memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Val {
    Zst,
    Int(u64),
    Int128([u64; 2]),
    Ptr(Pointer),
    Pair(Pair),
    Mem(Pointer),
}

impl Val {
    fn immediate(value: ConstValRef<'_>) -> Result<Self, Refusal<'static>> {
        match value {
            ConstValRef::Int { bits, .. } | ConstValRef::Float { bits, .. } => Ok(Self::int(bits)),
            ConstValRef::Bool { value, .. } => Ok(Self::Int(u64::from(value))),
            ConstValRef::FnItem { .. } | ConstValRef::Zst { .. } => Ok(Self::Zst),
            ConstValRef::Bytes { .. } | ConstValRef::Tuple { .. } | ConstValRef::Array { .. }
            | ConstValRef::Struct { .. } => Err(Refusal::Malformed { what: "a pooled aggregate used as an immediate" }),
        }
    }

    #[inline(always)]
    fn int(v: u128) -> Val {
        let (lo, hi) = scalar_words(v);
        if hi == 0 {
            Val::Int(lo)
        } else {
            Val::Int128([lo, hi])
        }
    }

    #[inline(always)]
    fn scalar(s: Scalar) -> Val {
        match s {
            Scalar::Int(v) => Val::int(v),
            Scalar::Ptr(p) => Val::Ptr(p),
        }
    }

    #[inline(always)]
    fn pair(a: Scalar, b: Scalar) -> Val {
        Val::Pair(Pair::of(a, b))
    }

    #[inline(always)]
    fn pointer_word<'a>(self) -> R<'a, Scalar> {
        match self {
            Val::Ptr(p) => Ok(Scalar::Ptr(p)),
            Val::Int(i) => Ok(Scalar::Int(u128::from(i))),
            Val::Int128(_) | Val::Mem(_) | Val::Pair(_) | Val::Zst => {
                Err(malformed("an unsizing coercion without a pointer-sized word"))
            }
        }
    }

    #[inline(always)]
    fn as_scalar(self) -> Option<Scalar> {
        match self {
            Val::Int(v) => Some(Scalar::Int(u128::from(v))),
            Val::Int128([lo, hi]) => Some(Scalar::Int(u128::from(lo) | (u128::from(hi) << 64))),
            Val::Ptr(p) => Some(Scalar::Ptr(p)),
            Val::Zst | Val::Pair(_) | Val::Mem(_) => None,
        }
    }

    #[inline(always)]
    fn as_int(self) -> Option<u128> {
        match self {
            Val::Int(v) => Some(u128::from(v)),
            Val::Int128([lo, hi]) => Some(u128::from(lo) | (u128::from(hi) << 64)),
            Val::Zst | Val::Ptr(_) | Val::Pair(_) | Val::Mem(_) => None,
        }
    }
}

/// A place: an address (an allocation and offset, or an integer address with `alloc == NO_ALLOC`
/// when formed by dereferencing a provenance-free raw pointer), and optional metadata: a length
/// (`meta_alloc == INT_META`) for a slice or `str`, or a vtable pointer (`meta_alloc < INT_META`)
/// for a trait object (`dyn Trait`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Place {
    alloc: u32,
    meta_alloc: u32,
    offset: u64,
    meta: u64,
}

impl Place {
    #[inline(always)]
    fn offset_align(self) -> u8 {
        if self.offset == 0 { u8::MAX } else { u8::try_from(self.offset.trailing_zeros()).unwrap_or(u8::MAX) }
    }

    #[inline(always)]
    fn of(ptr: Pointer) -> Place {
        Place { alloc: ptr.alloc.0, meta_alloc: NO_ALLOC, offset: ptr.offset, meta: 0 }
    }

    #[inline(always)]
    fn encode_meta(meta: Option<Scalar>) -> (u32, u64) {
        match meta {
            None => (NO_ALLOC, 0),
            // Metadata comes from Pair::second or a u64 subslice length.
            Some(Scalar::Int(m)) => (INT_META, scalar_words(m).0),
            Some(Scalar::Ptr(p)) => (p.alloc.0, p.offset),
        }
    }

    #[inline(always)]
    fn with_meta(ptr: Pointer, meta: Option<Scalar>) -> Place {
        let (meta_alloc, meta) = Self::encode_meta(meta);
        Place { alloc: ptr.alloc.0, meta_alloc, offset: ptr.offset, meta }
    }

    #[inline(always)]
    fn from_int(addr: u64, meta: Option<Scalar>) -> Place {
        let (meta_alloc, meta) = Self::encode_meta(meta);
        Place { alloc: NO_ALLOC, meta_alloc, offset: addr, meta }
    }

    #[inline(always)]
    fn ptr(self) -> Result<Pointer, Refusal<'static>> {
        if self.alloc == NO_ALLOC {
            Err(Refusal::IntAsPointer)
        } else {
            Ok(Pointer { alloc: AllocId(self.alloc), offset: self.offset })
        }
    }

    #[inline(always)]
    fn has_meta(self) -> bool {
        self.meta_alloc != NO_ALLOC
    }

    #[inline(always)]
    fn drop_meta(&mut self) {
        self.meta_alloc = NO_ALLOC;
        self.meta = 0;
    }

    #[inline(always)]
    fn meta(self) -> Option<Scalar> {
        match self.meta_alloc {
            NO_ALLOC => None,
            INT_META => Some(Scalar::Int(u128::from(self.meta))),
            a => Some(Scalar::Ptr(Pointer { alloc: AllocId(a), offset: self.meta })),
        }
    }

    #[inline(always)]
    fn len_meta(self) -> Option<u64> {
        (self.meta_alloc == INT_META).then_some(self.meta)
    }
}

/// How to protect a fresh temporary after borrowing its projected place.
enum SharedTemp {
    InteriorMutable(PTy),
    Freeze,
    Promote(u64),
}

/// What a register holds, flattened to 32 bytes (down from 80 bytes).
#[derive(Clone, Copy, Debug)]
enum Out {
    Zst,
    Int(u64),
    Int128([u64; 2]),
    Ptr(Pointer),
    Pair(Pair),
    Mem(Pointer),
    Place(Place),
    /// Keep the whole temporary's type across projections for promotion.
    Temporary(Place, PTy),
    /// Keep the original pointee alignment and offset alignment across field/index projections.
    /// Forming a raw address requires no load, even through an unaligned pointer.
    Indirect(Place, u8, u8),
}

const _: () = assert!(core::mem::size_of::<Val>() <= 32);
const _: () = assert!(core::mem::size_of::<Out>() <= 32);

impl Out {
    #[inline(always)]
    fn val(v: Val) -> Out {
        match v {
            Val::Zst => Out::Zst,
            Val::Int(x) => Out::Int(x),
            Val::Int128(x) => Out::Int128(x),
            Val::Ptr(p) => Out::Ptr(p),
            Val::Pair(p) => Out::Pair(p),
            Val::Mem(p) => Out::Mem(p),
        }
    }

    #[inline(always)]
    fn to_val(self) -> Option<Val> {
        Some(match self {
            Out::Zst => Val::Zst,
            Out::Int(x) => Val::Int(x),
            Out::Int128(x) => Val::Int128(x),
            Out::Ptr(p) => Val::Ptr(p),
            Out::Pair(p) => Val::Pair(p),
            Out::Mem(p) => Val::Mem(p),
            Out::Place(_) | Out::Temporary(..) | Out::Indirect(..) => return None,
        })
    }
}

/// The field shapes exposed by the type reflection intrinsics. Structural
/// records share tuple indexing, but field names are only available for ADTs.
enum ReflectedFields {
    Adt(ItemKey),
    Tuple(List),
    Record(List),
    None,
}

fn reflected_fields(node: PNode) -> ReflectedFields {
    match node {
        PNode::Adt(key, _) => ReflectedFields::Adt(key),
        PNode::Tuple(fields) => ReflectedFields::Tuple(fields),
        PNode::Record(_, fields) => ReflectedFields::Record(fields),
        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
        | PNode::Never | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..)
        | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
        | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
        | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
        | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => ReflectedFields::None,
    }
}

/// How a type's value is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Repr {
    Zst,
    Scalar(u64),
    /// The unsized tail determines how to validate the metadata word.
    Pair(PTy),
    Mem(u64),
}

/// A running call: its code, the operation next, where its registers and memory locals start,
/// and the caller's register its value goes to.
#[derive(Clone, Copy, Debug)]
struct Frame {
    code: u32,
    pc: u32,
    base: u32,
    locals: u32,
    temps: u32,
    allocs: u32,
    dst: Reg,
}

/// Where the run goes after an operation: tiny `Copy` enum returned in a single register.
/// Return value (`Done`) and error/need (`Stop`) live on `Machine`.
#[derive(Clone, Copy)]
enum Flow {
    Next,
    Goto(u32),
    /// A call or a return moved the frames; the new top's `pc` is set.
    Moved,
    /// The root returned (`Machine::result` holds the value).
    Done,
    /// Stopped early (`Machine::error` holds the `Stop`).
    Stop,
}

const _: () = assert!(core::mem::size_of::<Flow>() <= 8);

/// A relocation only names the item. A direct path also supplies its declared type.
#[derive(Clone, Copy)]
enum StaticLayout {
    Relocation,
    Declared(PTy),
    Known(PTy, u64, u8),
}

/// The machine's working storage, kept in [`Codes`] between evaluations of its unit and
/// borrowed in place (`&mut Work`): each evaluation empties them and keeps their room, so
/// after the first few nothing grows and nothing moves by value.
pub(crate) struct Work<K: Allocator + Copy> {
    mem: Memory<K>,
    frames: cap::Vec<Frame>,
    regs: cap::Vec<Out>,
    locals: cap::Vec<Option<AllocId>>,
    temps: cap::Vec<AllocId>,
    /// One immutable referent per (code, pc) for this evaluation.
    promoted_sites: HashMap<u64, AllocId, K>,
    decoded: HashMap<RecordKey, AllocId, K>,
    /// Reachability queue for escape walks and final result record indices.
    order: OrderSet<AllocId>,
    statics: HashMap<ItemKey, (AllocId, StaticLayout), K>,
    /// Self-references formed by transmute, including discarded results.
    /// Park these with the initializer across missing dependencies.
    deferred: OrderSet<(Place, PTy, bool)>,
    fns: HashMap<InstanceKey, (Instance, AllocId), K>,
    vtables: HashMap<VtableKey, (ConstVtable, AllocId), K>,
    /// Cached immutable string/byte-string literal allocations by `(code_idx << 32) | pc`.
    strs: HashMap<u64, AllocId, K>,
    /// Cached `type_name::<T>()` allocations by ground `PTy`: `(ty, alloc, len)`.
    type_names: HashMap<PTy, (AllocId, u64), K>,
    /// Map of 128-bit `TypeId` values back to their ground type or field: each made in this
    /// evaluation (`record_type_id`, `type_id_field_representing_type`) or learned from a record
    /// it decoded ([`ConstRecord::type_ids`], `decode`).
    type_ids: HashMap<u128, TypeIdTarget, K>,
    reads: HashSet<ContentId, K>,
    entered: HashSet<u32, K>,
    /// Count recursive frames by owner from the first reflection onward.
    active: HashMap<ItemKey, u32, K>,
}

impl<K: Allocator + Copy> Drop for Work<K> {
    fn drop(&mut self) {
        let alloc = self.mem.storage();
        blaze_own::replace_linear(&mut self.frames, cap::Vec::new()).drop_with(alloc);
        blaze_own::replace_linear(&mut self.regs, cap::Vec::new()).drop_with(alloc);
        blaze_own::replace_linear(&mut self.locals, cap::Vec::new()).drop_with(alloc);
        blaze_own::replace_linear(&mut self.temps, cap::Vec::new()).drop_with(alloc);
        blaze_own::replace_linear(&mut self.order, OrderSet::new()).drop_with(alloc);
        blaze_own::replace_linear(&mut self.deferred, OrderSet::new()).drop_with(alloc);
    }
}

impl<K: Allocator + Copy> Work<K> {
    pub(crate) fn new_in(alloc: K) -> Work<K> {
        Work {
            mem: Memory::new_in(0, alloc.clone()),
            frames: cap::Vec::new(),
            regs: cap::Vec::new(),
            locals: cap::Vec::new(),
            temps: cap::Vec::new(),
            promoted_sites: HashMap::new_in(alloc),
            decoded: HashMap::new_in(alloc),
            order: OrderSet::new(),
            statics: HashMap::new_in(alloc),
            deferred: OrderSet::new(),
            fns: HashMap::new_in(alloc),
            vtables: HashMap::new_in(alloc),
            strs: HashMap::new_in(alloc),
            type_names: HashMap::new_in(alloc),
            type_ids: HashMap::new_in(alloc),
            reads: HashSet::new_in(alloc),
            entered: HashSet::new_in(alloc),
            active: HashMap::new_in(alloc),
        }
    }

    fn reset(&mut self, memory_limit: u64) {
        self.mem.reset(memory_limit);
        self.frames.clear();
        self.regs.clear();
        self.locals.clear();
        self.temps.clear();
        self.promoted_sites.clear();
        self.decoded.clear();
        self.order.clear();
        self.statics.clear();
        self.deferred.clear();
        self.fns.clear();
        self.vtables.clear();
        self.strs.clear();
        self.type_names.clear();
        self.type_ids.clear();
        self.reads.clear();
        self.entered.clear();
        self.active.clear();
    }
}

impl<A: Allocator + Copy> CodeTable<A> {
    fn begin_evaluation<'a>(&mut self, target: TargetLayout) -> R<'a, ()> {
        if *self.target.get_or_insert(target) != target {
            return Err(malformed("compiled code reused across target pointer widths"));
        }
        // Reuse generation one only after retiring every old stamp. No frame is
        // active here, so call links and their code slots stay intact.
        if self.evaluation == u64::MAX {
            for code in self.list.iter_mut() {
                code.compiled_in = 0;
            }
            self.evaluation = 0;
        }
        self.evaluation += 1;
        Ok(())
    }
}

/// Bound both typed walks of a constant, including pending work.
const MOST_PARTS: usize = 1 << 20;

struct ResidualVariant<'w> {
    key: ItemKey,
    adt: blaze_typeck::Adt<'w>,
    active: &'w blaze_typeck::Variant,
    tag: u32,
    packed: bool,
}

struct Machine<'w, 'l, 'g, 't, 'wk, 'a, W: ConstWorld, L: Layout, K: Allocator + Copy> {
    world: &'w W,
    layout: &'l mut L,
    target: TargetLayout,
    ground: &'g mut PortableTys<'t>,
    limits: Limits,
    alloc: Alloc<'a>,
    work: &'wk mut Work<K>,
    held: Held,
    steps: u64,
    /// The operation that refused: what an error names.
    at: Option<At>,
    /// Parked root return value when `step` returns `Flow::Done`.
    result: Val,
    /// Minimum log2 alignment from a root place load (e.g. promoted `&ALIGNED_BYTES.bytes`
    /// inheriting the base struct's alignment at the field's offset).
    result_align: u8,
    /// Parked stop when `step` returns `Flow::Stop`.
    error: Option<Stop<'a>>,
    /// Even a returned callee can leave reads and literal pointers keyed by
    /// its code slot. Pending slots can be replaced between evaluations.
    stable_prefix: bool,
    retry_const: bool,
    plant: Plant,
}

impl<'w, 'l, 'g, 't, 'wk, 'a, W: ConstWorld, L: Layout, K: Allocator + Copy> Machine<'w, 'l, 'g, 't, 'wk, 'a, W, L, K> {
    /// A machine borrowing `work` in place, emptied (every evaluation starts from nothing).
    fn new(
        world: &'w W, layout: &'l mut L, target: TargetLayout, ground: &'g mut PortableTys<'t>,
        limits: Limits, alloc: Alloc<'a>, work: &'wk mut Work<K>,
    ) -> Self {
        work.reset(limits.memory);
        let m = Self::with_work(world, layout, target, ground, limits, alloc, work);
        m.work.mem.set_target_layout(m.target);
        m
    }

    fn with_work(
        world: &'w W, layout: &'l mut L, target: TargetLayout, ground: &'g mut PortableTys<'t>,
        limits: Limits, alloc: Alloc<'a>, work: &'wk mut Work<K>,
    ) -> Self {
        Machine {
            world,
            target,
            layout,
            ground,
            limits,
            alloc,
            work,
            held: Held::Copied,
            steps: 0,
            at: None,
            result: Val::Zst,
            result_align: 0,
            error: None,
            stable_prefix: false,
            retry_const: false,
            plant: Plant::None,
        }
    }

    #[cold]
    #[inline(never)]
    fn fail(&mut self, s: Stop<'a>) -> Flow {
        self.error = Some(s);
        Flow::Stop
    }

    /// Deduplicate on insertion, sort once when publishing the record.
    fn read_add(&mut self, id: ContentId) -> R<'a, ()> {
        self.work.reads.try_reserve(1)?;
        self.work.reads.insert(id);
        Ok(())
    }

    // ---- The evaluation ----

    fn evaluate<A: Allocator + Copy>(&mut self, codes: &mut CodeTable<A>, item: ItemKey, args: List) -> R<'a, ConstRecord<Alloc<'a>>> {
        let out = self.evaluate_root(codes, item, args);
        // Only a parked initializer can resume with the same allocations.
        self.retry_const &= matches!(&out, Err(Stop::Need(_)));
        if !self.retry_const {
            self.work.deferred.clear();
        }
        out
    }

    fn evaluate_root<A: Allocator + Copy>(&mut self, codes: &mut CodeTable<A>, item: ItemKey, args: List) -> R<'a, ConstRecord<Alloc<'a>>> {
        if self.target.ptr_bytes.bytes_u64() != self.layout.ptr_bytes() {
            return Err(malformed("an unsupported target pointer width"));
        }
        if self.work.mem.target_layout() != self.target {
            return Err(malformed("evaluation resumed across target pointer widths"));
        }
        codes.begin_evaluation(self.target)?;
        let ci = match self.work.frames.first() {
            Some(frame) => frame.code,
            None => {
                let ci = self.code(codes, item, args, &[])?;
                // A recompile's one-time fuel charge disappears on replay.
                self.stable_prefix &= self.steps == 0;
                ci
            }
        };
        let (code_id, ret) = {
            let c = codes.list.get(host_index(ci)).ok_or(malformed("a root past the code table"))?;
            (c.code_id, c.ret)
        };
        let instance = instance_key(code_id, args, self.ground.view(), self.alloc).map_err(key_failure)?;
        let key = RecordKey::for_target_layout(instance, self.target);
        if self.work.frames.is_empty() {
            self.enter(codes, ci, 0, 0)?;
        }
        self.held = match self.world.is_static(item) {
            true => Held::Static(item),
            false => Held::Copied,
        };
        let v = self.run(codes)?;
        let checked = self.validate_value(v, ret)?;
        self.intern(key, checked)
    }

    /// The `TypeId`s `data`'s bytes hold ([`ConstTypeId`]), sorted by bits, each once: every
    /// id this evaluation made or learned whose 16 little-endian bytes (`write_type_id`'s
    /// layout) appear at any offset of an allocation. A `TypeId` is plain bytes, not a
    /// relocation, so the bytes are searched: an id found by a chance match of other bytes is
    /// still the true id of its type (the bits are the type's hash), so naming it is never
    /// wrong, only one row more.
    fn type_ids_named(&self, data: &DataRecord<Alloc<'a>>) -> R<'a, Vec<ConstTypeId, Alloc<'a>>> {
        let mut named: Vec<ConstTypeId, Alloc<'a>> = Vec::new_in(self.alloc);
        if self.work.type_ids.is_empty() {
            return Ok(named);
        }
        for a in data.allocs.iter() {
            for window in a.bytes.windows(16) {
                let Ok(arr) = <[u8; 16]>::try_from(window) else { continue };
                let bits = u128::from_le_bytes(arr);
                let Some(&target) = self.work.type_ids.get(&bits) else { continue };
                if let Err(at) = named.binary_search_by_key(&bits, |t| t.bits) {
                    named.try_reserve(1)?;
                    named.insert_shift(at, ConstTypeId { bits, target });
                }
            }
        }
        Ok(named)
    }

    /// The instance of each fn word of `data` ([`ConstFn`]), sorted by key, each once: every
    /// fn allocation this evaluation made or decoded was made from one (`fn_ptr`), so a word
    /// with none is malformed, never a word the record leaves unnamed.
    fn fns_named(&self, data: &DataRecord<Alloc<'a>>) -> R<'a, Vec<ConstFn, Alloc<'a>>> {
        let mut fns: Vec<ConstFn, Alloc<'a>> = Vec::new_in(self.alloc);
        for a in data.allocs.iter() {
            for r in a.relocs.iter() {
                let DataTarget::Fn(key) = r.target else { continue };
                let Err(at) = fns.binary_search_by_key(&key, |f| f.key) else { continue };
                let &(instance, _) = self.work.fns.get(&key).ok_or(malformed("a fn word whose instance the evaluation did not make"))?;
                fns.try_reserve(1)?;
                fns.insert_shift(at, ConstFn { key, instance });
            }
        }
        Ok(fns)
    }

    /// The vtable reference of each vtable word of `data` ([`ConstVtable`]), sorted by key,
    /// each once: every vtable allocation this evaluation made or decoded was made from one
    /// (`vtable_ptr`), so a word with none is malformed.
    fn vtables_named(&self, data: &DataRecord<Alloc<'a>>) -> R<'a, Vec<ConstVtable, Alloc<'a>>> {
        let mut vtables: Vec<ConstVtable, Alloc<'a>> = Vec::new_in(self.alloc);
        for a in data.allocs.iter() {
            for r in a.relocs.iter() {
                let DataTarget::Vtable(key) = r.target else { continue };
                let Err(at) = vtables.binary_search_by_key(&key, |v| v.key) else { continue };
                let &(vtable, _) = self.work.vtables.get(&key).ok_or(malformed("a vtable word whose table the evaluation did not make"))?;
                vtables.try_reserve(1)?;
                vtables.insert_shift(at, vtable);
            }
        }
        Ok(vtables)
    }

    fn const_vtable(&mut self, concrete: PTy, object: PTy) -> R<'a, ConstVtable> {
        let (principal, args, predicates) = self.vtable_predicate(object)?;
        let mut args_buf = scratch_vec::<PTy>(self.alloc);
        with alloc = self.alloc { args_buf.try_extend_from_slice(type_list(self.ground.view(), args).ok_or(malformed("a trait object's arguments past the ground table"))?)?; }
        let shape = self.world.code_id(principal);
        let table = vtable_key(concrete, principal, &args_buf, shape, self.ground, self.alloc)
            .map_err(key_failure)?;
        // A record can name several views of the same emitted table. Keep the
        // ordinary key for a bare principal and hash extra facts as type trees.
        let key = if predicates.len == 1 {
            table
        } else {
            // ItemKey already occupies all 128 bits. Frame each predicate
            // separately, then hash its arguments and projection term in one
            // ordered forest so shared subtrees are visited only once.
            let mut shape = Hasher::new("blaze-consteval vtable predicates 1");
            shape.id(&table.0).update(&predicates.len.to_le_bytes());
            let mut types = scratch_vec(self.alloc);
            let view = self.ground.view();
            for &bound in type_list(view, predicates).ok_or(malformed("a trait object's predicates past the ground table"))? {
                let node = self.node(bound)?;
                let (args, term) = if let PNode::ExTrait(item, args) = node {
                    shape.update(b"T").update(&item.0.to_le_bytes());
                    (args, None)
                } else if let PNode::ExAuto(item) = node {
                    shape.update(b"A").update(&item.0.to_le_bytes());
                    (List::EMPTY, None)
                } else if let PNode::ExProj { trait_, name, args, term } = node {
                    shape.update(b"P").update(&trait_.0.to_le_bytes()).update(&name.0.to_le_bytes());
                    (args, Some(term))
                } else {
                    return Err(malformed("an invalid vtable predicate"));
                };
                shape.update(&args.len.to_le_bytes());
                with alloc = self.alloc { types.try_extend_from_slice(type_list(view, args).ok_or(malformed("a predicate's arguments past the ground table"))?)?; }
                if let Some(term) = term {
                    with alloc = self.alloc { types.try_push(term)?; }
                }
            }
            let types = self.ground.intern_list(&types).map_err(ground_failure)?;
            let identity = instance_key(shape.finish(), types, self.ground.view(), self.alloc)
                .map_err(key_failure)?;
            VtableKey(identity.0)
        };
        Ok(ConstVtable { key, object, vtable: VtableRef { concrete, principal, args, slot_mask: None } })
    }

    fn instance(&self, item: ItemKey, args: List) -> R<'a, InstanceKey> {
        instance_key(self.world.code_id(item), args, self.ground.view(), self.alloc).map_err(key_failure)
    }

    /// Pushes a frame running code `ci` with registers from `base`; its value goes to the
    /// caller's register `dst`.
    fn enter<A: Allocator + Copy>(&mut self, codes: &CodeTable<A>, ci: u32, dst: Reg, base: u32) -> R<'a, ()> {
        if self.work.frames.len() >= host_index(self.limits.depth) {
            return Err(Stop::Refused(Refusal::CallDepth { limit: self.limits.depth }));
        }
        let c = codes.list.get(host_index(ci)).ok_or(malformed("a callee past the code table"))?;
        // What the code read, once per evaluation: its body, and the records its compile read.
        self.work.entered.try_reserve(1)?;
        if self.work.entered.insert(ci) {
            self.stable_prefix &= c.complete;
            self.world.entered_body(c.item);
            self.read_add(c.hash)?;
            for &r in c.reads.iter() {
                self.read_add(r)?;
            }
        }
        let need = host_index(base.checked_add(c.regs).ok_or(malformed("register count overflow"))?);
        let locals = u32::from_usize(self.work.locals.len()).ok_or(malformed("local base overflow"))?;
        let temps = u32::from_usize(self.work.temps.len()).ok_or(malformed("temporary base overflow"))?;
        let allocs = u32::from_usize(self.work.mem.alloc_count()).ok_or(malformed("allocation base overflow"))?;
        let slots = locals.checked_add(c.slots).ok_or(malformed("local count overflow"))?;
        with alloc = self.work.mem.storage() {
            if self.work.regs.len() < need {
                self.work.regs.try_resize(need, Out::Zst)?;
            }
            self.work.locals.try_resize(host_index(slots), None)?;
            self.work.frames.try_push(Frame { code: ci, pc: 0, base, locals, temps, allocs, dst })?;
        }
        self.work.mem.set_frame_floor((self.work.frames.len() > 1).then_some(allocs));
        if !self.work.active.is_empty() {
            self.work.active.try_reserve(1)?;
            *self.work.active.entry(c.item).or_insert(0) += 1;
        }
        Ok(())
    }

    /// Instructions and bulk work share one evaluation-wide budget.
    #[inline]
    fn charge_steps(&mut self, n: u64) -> R<'a, ()> {
        let limit = self.limits.steps;
        if self.steps > limit || n > limit - self.steps {
            return Err(Stop::Refused(Refusal::StepLimit { limit }));
        }
        self.steps += n;
        Ok(())
    }

    /// Account for compaction even if the subsequent allocation fails.
    #[inline]
    fn grow_memory<T>(&mut self, grow: impl FnOnce(&mut Memory<K>) -> Result<T, Refusal<'static>>) -> R<'a, T> {
        let limit = self.limits.steps;
        self.work.mem.set_step_budget(limit.saturating_sub(self.steps), limit);
        let result = grow(&mut self.work.mem);
        let steps = self.work.mem.take_compact_steps();
        self.charge_steps(steps)?;
        Ok(result?)
    }

    // Not inlined: inside `value_of`'s large frame the loop's values were spilled and reloaded
    // through the stack on every step.
    #[inline(never)]
    fn run<A: Allocator + Copy>(&mut self, codes: &mut CodeTable<A>) -> R<'a, Val> {
        'frame: loop {
            let top = self.work.frames.len().checked_sub(1).ok_or(malformed("no frame"))?;
            let mut f = *self.work.frames.get(top).ok_or(malformed("missing active frame"))?;
            let code = codes.list.get(host_index(f.code)).ok_or(malformed("a frame past the code table"))?;
            let ops = code.ops.as_slice();
            loop {
                let Some(&op) = ops.get(host_index(f.pc)) else {
                    return Err(malformed("a jump past its code"));
                };
                if let Err(stop) = self.charge_steps(1) {
                    self.at = None;
                    return Err(stop);
                }
                if let Op::Call { dst, k } = op {
                    if let Err(s) = self.call(codes, f, dst, k) {
                        let c = codes.list.get(host_index(f.code)).ok_or(malformed("a caller past the code table"))?;
                        self.at = Some(At { body: c.item, range: c.at.get(host_index(f.pc)).copied().unwrap_or_default() });
                        return Err(s);
                    }
                    continue 'frame;
                }
                match self.step(code, codes, f, op) {
                    Flow::Next => f.pc = f.pc.checked_add(1).ok_or(malformed("program counter overflow"))?,
                    Flow::Goto(to) => f.pc = to,
                    Flow::Moved => continue 'frame,
                    Flow::Done => return Ok(self.result),
                    Flow::Stop => {
                        // Const checks the record before changing machine state.
                        // Never resume pending code (its ops can be replaced),
                        // suspended calls or instructions with partial effects.
                        self.retry_const &= top == 0 && self.stable_prefix && code.consts.len() > 1;
                        if self.retry_const {
                            *self.work.frames.get_mut(top).ok_or(malformed("missing retry frame"))? = f;
                        }
                        self.at = Some(At { body: code.item, range: code.at.get(host_index(f.pc)).copied().unwrap_or_default() });
                        return Err(self.error.take().unwrap_or_else(|| malformed("stopped with no error")));
                    }
                }
            }
        }
    }

    #[inline(always)]
    fn reg_out(&self, base: u32, r: Reg) -> R<'a, Out> {
        base.checked_add(r).and_then(|i| self.work.regs.get(host_index(i))).copied()
            .ok_or(malformed("a register read past the register file"))
    }

    #[inline(always)]
    fn set(&mut self, base: u32, r: Reg, o: Out) -> R<'a, ()> {
        let i = base.checked_add(r).ok_or(malformed("register index overflow"))?;
        *self.work.regs.get_mut(host_index(i)).ok_or(malformed("a register write past the register file"))? = o;
        Ok(())
    }

    #[inline(always)]
    fn val(&self, base: u32, r: Reg) -> R<'a, Val> {
        self.reg_out(base, r)?.to_val().ok_or_else(|| malformed("a place where a value was asked"))
    }

    #[inline(always)]
    fn projected_place(&self, base: u32, r: Reg) -> R<'a, Place> {
        match self.reg_out(base, r)? {
            Out::Place(p) | Out::Temporary(p, _) | Out::Indirect(p, ..) => Ok(p),
            Out::Zst | Out::Int(_) | Out::Int128(_) | Out::Ptr(_) | Out::Pair(_) | Out::Mem(_) => Err(malformed("a value where a place was asked")),
        }
    }

    fn project(&mut self, base: u32, dst: Reg, src: Reg, next: Place) -> R<'a, ()> {
        let out = if let Out::Indirect(_, required, offset_align) = self.reg_out(base, src)? {
            Out::Indirect(next, required, offset_align)
        } else if let Out::Temporary(_, ty) = self.reg_out(base, src)? {
            Out::Temporary(next, ty)
        } else {
            Out::Place(next)
        };
        self.set(base, dst, out)
    }

    /// A load/store through a pointer requires the alignment of the dereferenced
    /// type, even for a byte field. Packed fields impose no additional alignment.
    fn place(&mut self, base: u32, r: Reg) -> R<'a, Place> {
        let pl = self.projected_place(base, r)?;
        if let Out::Indirect(_, required, offset_align) = self.reg_out(base, r)? {
            if pl.alloc == NO_ALLOC {
                // The load/store separately checks the projected place's extent.
                self.typed_access(pl, 0, required)?;
            } else {
                self.allocated_access(pl.ptr()?, 0, required, offset_align)?;
            }
        }
        Ok(pl)
    }

    #[inline(always)]
    fn bool_of(&self, base: u32, r: Reg) -> R<'a, bool> {
        match self.reg_out(base, r)? {
            Out::Int(0) => Ok(false),
            Out::Int(1) => Ok(true),
            Out::Int(v) => Err(Stop::Refused(Refusal::InvalidBool { value: u128::from(v) })),
            Out::Int128([lo, hi]) => Err(Stop::Refused(Refusal::InvalidBool { value: u128::from(lo) | (u128::from(hi) << 64) })),
            Out::Zst | Out::Ptr(_) | Out::Pair(_) | Out::Mem(_) | Out::Place(_) | Out::Temporary(..) | Out::Indirect(..) => Err(malformed("a condition that is not a `bool`")),
        }
    }

    #[inline(always)]
    fn binary_u64_fast(&self, op: BinOp, num: Num, rnum: Num, a: u64, b: u64) -> Option<u64> {
        if self.plant != Plant::None {
            return None;
        }
        let (bits, signed) = match num {
            Num::U8 | Num::Bool => (8u32, false),
            Num::U16 => (16, false),
            Num::U32 => (32, false),
            Num::U64 => (64, false),
            Num::I8 => (8, true),
            Num::I16 => (16, true),
            Num::I32 => (32, true),
            Num::I64 => (64, true),
            Num::I128 | Num::U128 | Num::F16 | Num::F32 | Num::F64 | Num::F128 | Num::Other => return None,
        };
        let m = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
        match op {
            BinOp::BitAnd => Some(a & b),
            BinOp::BitOr => Some(a | b),
            BinOp::BitXor => Some(a ^ b),
            BinOp::Eq => Some(u64::from(a == b)),
            BinOp::Ne => Some(u64::from(a != b)),
            BinOp::Lt if !signed => Some(u64::from(a < b)),
            BinOp::Le if !signed => Some(u64::from(a <= b)),
            BinOp::Gt if !signed => Some(u64::from(a > b)),
            BinOp::Ge if !signed => Some(u64::from(a >= b)),
            BinOp::Add if !signed => a.checked_add(b).filter(|&r| r <= m),
            BinOp::Sub if !signed => a.checked_sub(b),
            BinOp::Mul if !signed => a.checked_mul(b).filter(|&r| r <= m),
            BinOp::Shr if !signed => {
                if !matches!(rnum, Num::F16 | Num::F32 | Num::F64 | Num::F128) && b < u64::from(bits) {
                    Some(a >> b)
                } else {
                    None
                }
            }
            BinOp::Shl => {
                if !matches!(rnum, Num::F16 | Num::F32 | Num::F64 | Num::F128) && b < u64::from(bits) {
                    Some((a << b) & m)
                } else {
                    None
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Add | BinOp::Sub
            | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shr | BinOp::And | BinOp::Or => None,
        }
    }

    /// Runs one operation of frame `f`, returning a register-sized `Flow`.
    fn step<A: Allocator + Copy>(&mut self, code: &Code<A>, codes: &CodeTable<A>, f: Frame, op: Op) -> Flow {
        match self.try_step(code, codes, f, op) {
            Ok(flow) => flow,
            Err(stop) => self.fail(stop),
        }
    }

    // Keep the large Stop inside step so its caller only receives Flow.
    #[inline(always)]
    fn try_step<A: Allocator + Copy>(&mut self, code: &Code<A>, codes: &CodeTable<A>, f: Frame, op: Op) -> R<'a, Flow> {
        let pool = &codes.pool;
        let b = f.base;
        match op {
            Op::Imm { dst, value } => {
                let v = Val::immediate(pool.const_val(value))?;
                self.set(b, dst, Out::val(v))?;
            }
            Op::Str { dst, value, kind } => {
                let ConstValRef::Bytes { bytes, .. } = pool.const_val(value) else {
                    return Err(malformed("a string without pooled bytes"));
                };
                let cache_key = (u64::from(f.code) << 32) | u64::from(f.pc);
                let id = match self.work.strs.get(&cache_key) {
                    Some(&id) => id,
                    None => {
                        self.work.strs.try_reserve(1)?;
                        let id = self.grow_memory(|mem| mem.literal(bytes))?;
                        self.work.mem.mark_escaped(id);
                        self.work.strs.insert(cache_key, id);
                        id
                    }
                };
                let p = Pointer { alloc: id, offset: 0 };
                let out = match kind {
                    StrKind::Wide => Out::Pair(Pair::of(Scalar::Ptr(p), Scalar::Int(u128::from(host_count(bytes.len()))))),
                    StrKind::Thin => Out::Ptr(p),
                    StrKind::Mem => Out::Mem(p),
                };
                self.set(b, dst, out)?;
            }
            Op::Move { dst, src } => {
                let v = self.reg_out(b, src)?;
                self.set(b, dst, v)?;
            }
            Op::Local { dst, slot, ty } => {
                let i = host_index(f.locals.checked_add(slot).ok_or(malformed("local index overflow"))?);
                let id = match *self.work.locals.get(i).ok_or(malformed("a local past its frame"))? {
                    Some(id) => id,
                    None => {
                        let t = code_row(&code.tys, ty, "invalid code row in tys")?;
                        let id = self.grow_memory(|mem| mem.allocate(t.size, t.align, true, Origin::Local))?;
                        *self.work.locals.get_mut(i).ok_or(malformed("a local past its frame"))? = Some(id);
                        id
                    }
                };
                self.set(b, dst, Out::Place(Place::of(Pointer { alloc: id, offset: 0 })))?;
            }
            Op::Const { dst, k, ty } => {
                let (item, args, key) = code_row(&code.consts, k, "invalid code row in consts")?;
                let pl = self.const_place(item, args, key)?;
                self.set(b, dst, Out::Temporary(pl, ty))?;
            }
            Op::Static { dst, k } => {
                let (item, mutable, ty) = code_row(&code.statics, k, "invalid code row in statics")?;
                let id = self.static_alloc(item, mutable, StaticLayout::Declared(ty))?;
                self.set(b, dst, Out::Place(Place::of(Pointer { alloc: id, offset: 0 })))?;
            }
            Op::Load { dst, src, ty } => {
                let out = match self.reg_out(b, src)? {
                    Out::Place(_) | Out::Temporary(..) | Out::Indirect(..) => {
                        let pl = self.place(b, src)?;
                        let info = code_row(&code.tys, ty, "invalid code row in tys")?;
                        let value = if matches!(self.reg_out(b, src)?, Out::Indirect(..)) {
                            self.checked_typed_load(pl, info)?
                        } else {
                            self.load_i(pl, info)?
                        };
                        if info.repr != Repr::Zst && self.work.frames.len() == 1
                            && matches!(f.pc.checked_add(1).and_then(|pc| code.ops.get(host_index(pc))), Some(&Op::Ret { src: r }) if r == dst)
                        {
                            let ptr = pl.ptr()?;
                            self.result_align = self.place_align_log2(ptr)?;
                        }
                        Out::val(value)
                    }
                    other @ (Out::Zst | Out::Int(_) | Out::Int128(_) | Out::Ptr(_) | Out::Pair(_) | Out::Mem(_)) => other,
                };
                self.set(b, dst, out)?;
            }
            Op::Spill { dst, src, ty } => {
                let pl = match self.reg_out(b, src)? {
                    out @ (Out::Place(_) | Out::Temporary(..) | Out::Indirect(..)) => {
                        self.set(b, dst, out)?;
                        return Ok(Flow::Next);
                    }
                    Out::Mem(p) => Place::of(p),
                    other @ (Out::Zst | Out::Int(_) | Out::Int128(_) | Out::Ptr(_) | Out::Pair(_)) => {
                        let v = other.to_val().ok_or(malformed("a place where a value was asked"))?;
                        let t = code_row(&code.tys, ty, "invalid code row in tys")?;
                        let pl = Place::of(self.temp_i(t)?);
                        self.store_i(pl, t, v)?;
                        pl
                    }
                };
                let info = code_row(&code.tys, ty, "invalid code row in tys")?;
                self.set(b, dst, Out::Temporary(pl, info.ty))?;
            }
            Op::Deref { dst, src, align } => {
                let v = self.val(b, src)?;
                let pl = self.deref(v)?;
                let (_, concrete) = self.dynamic_layout(pl)?;
                self.set(b, dst, Out::Indirect(pl, align.max(concrete), pl.offset_align()))?;
            }
            Op::Borrow { dst, src, meta, pointee, align, kind } => {
                let mut pl = self.projected_place(b, src)?;
                match meta {
                    Meta::Keep => {}
                    Meta::Drop => pl.drop_meta(),
                    Meta::Need => {
                        if !pl.has_meta() {
                            return Err(malformed("an unsized place with no metadata"));
                        }
                    }
                }
                let mut temporary = None;
                if pl.alloc != NO_ALLOC && matches!(kind, code::BorrowKind::Shared | code::BorrowKind::SharedPromoted) {
                    if let Out::Temporary(_, root) = self.reg_out(b, src)? {
                        let has_cells = self.interior_mut(root)?;
                        if !has_cells && matches!(kind, code::BorrowKind::SharedPromoted) {
                            let site = (u64::from(f.code) << 32) | u64::from(f.pc);
                            // Redirect before validating the projection and taking its
                            // address so the unused temporary can be recycled.
                            match self.work.promoted_sites.get(&site) {
                                Some(&id) if self.work.mem.get(id)?.live => pl.alloc = id.0,
                                Some(_) | None => temporary = Some(SharedTemp::Promote(site)),
                            }
                        } else if has_cells {
                            temporary = Some(SharedTemp::InteriorMutable(root));
                        } else {
                            temporary = Some(SharedTemp::Freeze);
                        }
                    }
                }
                let size = self.reference_access(pl, pointee, align)?;
                let v = self.borrow(&mut pl)?;
                if matches!(kind, code::BorrowKind::Mutable) && size != 0 {
                    self.require_writable(pl, size)?;
                }
                // A decoded constant now points at its private copy.
                if let Some(action) = temporary {
                    let id = AllocId(pl.alloc);
                    let a = self.work.mem.get_mut(id)?;
                    match action {
                        SharedTemp::InteriorMutable(root) => a.shared_root = Some(root),
                        SharedTemp::Freeze => a.mutable = false,
                        SharedTemp::Promote(site) => {
                            a.mutable = false;
                            a.promoted = true;
                            self.work.promoted_sites.try_reserve(1)?;
                            with alloc = self.work.mem.storage() { self.work.order.try_insert(id)?; }
                            self.escape_relocs(0)?;
                            self.work.promoted_sites.insert(site, id);
                        }
                    }
                }
                self.set(b, dst, Out::val(v))?;
            }
            Op::RawBorrow { dst, src } => {
                let mut pl = self.projected_place(b, src)?;
                let v = self.borrow(&mut pl)?;
                self.set(b, dst, Out::val(v))?;
            }
            Op::Unsize { dst, src, n } => {
                let p = self.val(b, src)?.pointer_word()?;
                self.set(b, dst, Out::Pair(Pair::of(p, Scalar::Int(u128::from(n)))))?;
            }
            Op::UnsizeWide { dst, src, k } => {
                let n = code_row(&code.u64s, k, "invalid code row in u64s")?;
                let p = self.val(b, src)?.pointer_word()?;
                self.set(b, dst, Out::Pair(Pair::of(p, Scalar::Int(u128::from(n)))))?;
            }
            Op::UnsizeDyn { dst, src, k } => {
                let Some(&named) = code.vtables.get(host_index(k)) else {
                    return Err(malformed("a trait-object vtable index past the code's table"));
                };
                let p = self.val(b, src)?.pointer_word()?;
                let vt = self.vtable_ptr(named)?;
                self.set(b, dst, Out::Pair(Pair::of(p, Scalar::Ptr(vt))))?;
            }
            Op::UnsizeDynUpcast { dst, src, k } => {
                let index = host_index(k);
                let Some(&(from, to)) = code.dyn_upcasts.get(index) else {
                    return Err(malformed("a trait-object upcast index past the code's table"));
                };
                let Val::Pair(pair) = self.val(b, src)? else {
                    return Err(malformed("a trait-object upcast of a value that is not a wide pointer"));
                };
                let old = self.dyn_vtable(from, pair.second())?;
                if from == to {
                    self.set(b, dst, Out::Pair(pair))?;
                } else {
                    let named = self.const_vtable(old.concrete, to)?;
                    let vt = self.vtable_ptr(named)?;
                    self.set(b, dst, Out::Pair(Pair::of(pair.first(), Scalar::Ptr(vt))))?;
                }
            }
            Op::FnPtr { dst, k } => {
                let named = code_row(&code.fns, k, "invalid code row in fns")?;
                let p = self.fn_ptr(named)?;
                self.set(b, dst, Out::Ptr(p))?;
            }
            Op::Unary { dst, src, op, num } => {
                let v = self.val(b, src)?;
                let r = self.unary(op, num, v)?;
                self.set(b, dst, Out::val(r))?;
            }
            Op::Binary { dst, l, r, op, num, rnum } => {
                if let (Out::Int(a), Out::Int(bv)) = (self.reg_out(b, l)?, self.reg_out(b, r)?) {
                    if let Some(res) = self.binary_u64_fast(op, num, rnum, a, bv) {
                        self.set(b, dst, Out::Int(res))?;
                        return Ok(Flow::Next);
                    }
                }
                let (lv, rv) = (self.val(b, l)?, self.val(b, r)?);
                let v = self.binary(op, num, rnum, lv, rv)?;
                self.set(b, dst, Out::val(v))?;
            }
            Op::Cast { dst, src, k } => {
                let (from, to) = code_row(&code.casts, k, "invalid code row in casts")?;
                let v = self.val(b, src)?;
                let r = self.cast(v, from, to)?;
                self.set(b, dst, Out::val(r))?;
            }
            Op::Discr { dst, src, k } => {
                let d = code_row(&code.discr_ops, k, "invalid code row in discr_ops")?;
                let pl = match self.reg_out(b, src)? {
                    Out::Place(_) | Out::Temporary(..) | Out::Indirect(..) => self.place(b, src)?,
                    Out::Mem(p) => Place::of(p),
                    other @ (Out::Zst | Out::Int(_) | Out::Int128(_) | Out::Ptr(_) | Out::Pair(_)) => {
                        let v = other.to_val().ok_or(malformed("a place where a value was asked"))?;
                        let t = code_row(&code.tys, d.ty, "invalid code row in tys")?;
                        let pl = Place::of(self.temp_i(t)?);
                        self.store_i(pl, t, v)?;
                        pl
                    }
                };
                let facts = code.enums.get(host_index(d.e)).ok_or(malformed("an enum past its code"))?;
                let variant = self.variant_of(pl, facts, &code.discrs)?;
                let discr = facts.discriminant(variant, &code.discrs)?;
                self.set(b, dst, Out::val(Val::int(mask(u128::from_ne_bytes(discr.to_ne_bytes()), d.bits))))?;
            }
            Op::Field { dst, src, off, tail } => {
                let pl = self.projected_place(b, src)?;
                let next = self.field_place(pl, u64::from(off), tail)?;
                self.project(b, dst, src, next)?;
            }
            Op::FieldWide { dst, src, k, tail } => {
                let pl = self.projected_place(b, src)?;
                let off = code_row(&code.u64s, k, "invalid code row in u64s")?;
                let next = self.field_place(pl, off, tail)?;
                self.project(b, dst, src, next)?;
            }
            Op::Index { dst, k } => {
                let idx = code_row(&code.indexes, k, "invalid code row in indexes")?;
                let i = self.val(b, idx.index)?;
                let pl = self.projected_place(b, idx.base)?;
                let len = match idx.len {
                    Some(n) => n,
                    None => pl.len_meta().ok_or(malformed("a slice place with no length"))?,
                };
                let Some(i) = i.as_int() else { return Err(Stop::Refused(Refusal::PointerAsInt)) };
                let i = u64::try_from(i).map_err(malformed_integer("an index wider than usize"))?;
                if i >= len {
                    return Err(Stop::Refused(Refusal::IndexOutOfBounds { index: i, len }));
                }
                let Some(off) = idx.size.checked_mul(i) else {
                    return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::MAX, size: 0, len }));
                };
                let next = self.place_offset(pl, off, None)?;
                self.project(b, dst, idx.base, next)?;
            }
            Op::FromEnd { dst, src, k } => {
                let s = code_row(&code.slice_ops, k, "invalid code row in slice_ops")?;
                let pl = self.projected_place(b, src)?;
                let len = pl.len_meta().ok_or(malformed("a slice place with no length"))?;
                let i = len.checked_sub(s.back).ok_or(malformed("a slice pattern's element past a slice its length test let through"))?;
                let off = s.size.checked_mul(i).ok_or(malformed("slice element offset overflow"))?;
                let next = self.place_offset(pl, off, None)?;
                self.project(b, dst, src, next)?;
            }
            Op::Subslice { dst, src, k } => {
                let s = code_row(&code.slice_ops, k, "invalid code row in slice_ops")?;
                let pl = self.projected_place(b, src)?;
                let len = pl.len_meta().ok_or(malformed("a slice place with no length"))?;
                let left = len.checked_sub(s.from).and_then(|n| n.checked_sub(s.back)).ok_or(malformed("a slice pattern's `..` past a slice its length test let through"))?;
                let off = s.size.checked_mul(s.from).ok_or(malformed("subslice offset overflow"))?;
                let next = self.place_offset(pl, off, Some(Scalar::Int(u128::from(left))))?;
                self.project(b, dst, src, next)?;
            }
            Op::Build { dst, k } => {
                let build = code_row(&code.builds, k, "invalid code row in builds")?;
                let info = code_row(&code.tys, build.ty, "invalid code row in tys")?;
                let p = self.temp_i(info)?;
                let fields = match build.value {
                    Some(id) => match pool.const_val(id) {
                        ConstValRef::Struct { fields, .. } | ConstValRef::Tuple { elems: fields, .. }
                        | ConstValRef::Array { elems: fields, .. } => Some(pool.const_list(fields)),
                        ConstValRef::Int { .. } | ConstValRef::Float { .. } | ConstValRef::Bool { .. }
                        | ConstValRef::Bytes { .. } | ConstValRef::FnItem { .. } | ConstValRef::Zst { .. } => {
                            return Err(malformed("a pooled build without fields"));
                        }
                    },
                    None => None,
                };
                self.charge_steps(u64::from(build.parts.1))?;
                for part in code_rows(&code.parts, build.parts)? {
                    let field = code_row(&code.tys, part.ty, "invalid code row in tys")?;
                    let v = match fields {
                        Some(ids) if !matches!(field.repr, Repr::Mem(_)) => {
                            let raw = ids.get(host_index(part.src)).ok_or(malformed("a field past its pooled value"))?;
                            Val::immediate(pool.const_val(ConstValId::from_raw(raw)))?
                        }
                        Some(_) | None => self.val(b, part.src)?,
                    };
                    self.store_i(Place::of(p.at(part.off)), field, v)?;
                }
                if let Some(w) = build.tag {
                    self.work.mem.write(p.at(w.offset), w.size, Scalar::Int(w.value))?;
                }
                self.set(b, dst, Out::Mem(p))?;
            }
            Op::Update { dst, base, k } => {
                let build = code_row(&code.builds, k, "invalid code row in builds")?;
                let pl = self.place(b, base)?;
                let info = code_row(&code.tys, build.ty, "invalid code row in tys")?;
                let v0 = self.load_i(pl, info)?;
                if let Val::Mem(p) = v0 {
                    self.charge_steps(u64::from(build.parts.1))?;
                    for part in code_rows(&code.parts, build.parts)? {
                        let field = code_row(&code.tys, part.ty, "invalid code row in tys")?;
                        let v = self.val(b, part.src)?;
                        self.store_i(Place::of(p.at(part.off)), field, v)?;
                    }
                }
                self.set(b, dst, Out::val(v0))?;
            }
            Op::Repeat { dst, src, k } => {
                let rep = code_row(&code.repeats, k, "invalid code row in repeats")?;
                let v = self.val(b, src)?;
                // The memory bound first: an array too large to hold is refused as that before
                // any of its `n` stores is counted (rule 18: each bound names its own cause).
                let info = code_row(&code.tys, rep.ty, "invalid code row in tys")?;
                let p = self.temp_i(info)?;
                self.charge_steps(rep.n)?;
                let el = code_row(&code.tys, rep.elem, "invalid code row in tys")?;
                // Prove the stride product once before any element write.
                if el.size.checked_mul(rep.n) != Some(info.size) {
                    return Err(malformed("array repeat extent disagrees with layout"));
                }
                for k in 0..rep.n {
                    self.store_i(Place::of(p.at(el.size * k)), el, v)?;
                }
                self.set(b, dst, Out::Mem(p))?;
            }
            Op::Store { place, src, ty } => {
                let pl = self.place(b, place)?;
                let v = self.val(b, src)?;
                let info = code_row(&code.tys, ty, "invalid code row in tys")?;
                self.store_i(pl, info, v)?;
            }
            Op::StoreOp { place, src, ty, op, num, rnum } => {
                let pl = self.place(b, place)?;
                let r = self.val(b, src)?;
                let t = code_row(&code.tys, ty, "invalid code row in tys")?;
                let l = self.load_i(pl, t)?;
                let v = self.binary(op, num, rnum, l, r)?;
                self.store_i(pl, t, v)?;
            }
            Op::Jump { to } => return Ok(Flow::Goto(to)),
            Op::Branch { cond, when, to } => {
                if self.bool_of(b, cond)? == when {
                    return Ok(Flow::Goto(to));
                }
            }
            Op::Call { .. } => return Err(malformed("a call run out of turn")),
            Op::Intrinsic { dst, k } => {
                let call = code.calls.get(host_index(k)).ok_or(malformed("call past its code table"))?;
                self.charge_steps(u64::from(call.regs.1))?;
                let i = call.intrinsic.ok_or(malformed("an intrinsic call with no intrinsic"))?;
                let arg_slice = code_rows(&code.regs_of, call.regs)?;
                let v = if arg_slice.len() <= 4 {
                    let mut buf = [(Val::Zst, PTy(0)); 4];
                    for (slot, &(r, t)) in buf.iter_mut().zip(arg_slice.iter()) {
                        *slot = (self.val(b, r)?, t);
                    }
                    let args = buf.get(..arg_slice.len()).ok_or(malformed("too many inline arguments"))?;
                    self.intrinsic(codes, i, call.args, call.ret, args)?
                } else {
                    let mut vals = scratch_vec::<(Val, PTy)>(self.alloc);
                    for &(r, t) in arg_slice {
                        with alloc = self.alloc { vals.try_push((self.val(b, r)?, t))?; }
                    }
                    self.intrinsic(codes, i, call.args, call.ret, &vals)?
                };
                self.set(b, dst, Out::val(v))?;
            }
            Op::ConstTryFail { place, ty, expr } => {
                let range = code_row(&code.at, f.pc, "missing const try range")?;
                let pl = self.place(b, place)?;
                let failure = self.try_failure(pl, ty, expr.0, range)?;
                let mut parts = Vec::new_in(self.alloc);
                parts.try_push(PanicPart::ConstTry(failure))?;
                return Err(Stop::Refused(Refusal::Panic { parts }));
            }
            Op::Panic { k } => {
                let call = code.calls.get(host_index(k)).ok_or(malformed("call past its code table"))?;
                self.charge_steps(u64::from(call.regs.1))?;
                let mut parts = Vec::new_in(self.alloc);
                for &(r, t) in code_rows(&code.regs_of, call.regs)? {
                    let v = self.val(b, r)?;
                    parts.try_push(self.panic_part(v, t)?)?;
                }
                return Err(Stop::Refused(Refusal::Panic { parts }));
            }
            Op::Ret { src } => {
                let v = self.reg_out(b, src)?;
                if !self.work.active.is_empty() {
                    let count = self.work.active.get_mut(&code.item).ok_or(malformed("missing active frame"))?;
                    *count = count.checked_sub(1).ok_or(malformed("empty active frame count"))?;
                    if *count == 0 {
                        self.work.active.remove(&code.item);
                    }
                }
                self.work.frames.pop();
                let caller = self.work.frames.last().copied();
                let needs_reclaim = caller.is_some() && self.work.mem.alloc_count() != host_index(f.allocs);
                if needs_reclaim {
                    self.reclaim_temps(f, v)?;
                }
                while self.work.locals.len() > host_index(f.locals) {
                    if let Some(Some(id)) = self.work.locals.pop() {
                        self.work.mem.kill_tracked(id);
                    }
                }
                return match caller {
                    None => match v.to_val() {
                        Some(val) => {
                            self.result = val;
                            Ok(Flow::Done)
                        }
                        None => Err(malformed("a body whose value is a place")),
                    },
                    Some(parent) => {
                        if needs_reclaim {
                            self.work.mem.reclaim_frame_allocs(host_index(f.allocs));
                        }
                        let parent_floor = (self.work.frames.len() > 1).then_some(parent.allocs);
                        self.work.mem.set_frame_floor(parent_floor);
                        self.set(parent.base, f.dst, v)?;
                        Ok(Flow::Moved)
                    }
                };
            }
            Op::Mark { dst } => self.set(b, dst, Out::Int(host_count(self.work.temps.len())))?,
            Op::Kill { mark } => {
                // The site cache owns promoted storage until reset.
                let Out::Int(n) = self.reg_out(b, mark)? else {
                    return Err(malformed("a statement mark that is not a count"));
                };
                let n = usize::try_from(n).map_err(malformed_integer("temporary mark past usize"))?;
                while self.work.temps.len() > n {
                    let id = self.work.temps.pop().ok_or(malformed("missing statement temporary"))?;
                    if !self.work.mem.is_promoted(id) {
                        self.work.mem.kill_tracked(id);
                    }
                }
            }
            Op::Nop => {}
            Op::IfVariant { place, k, fail } => {
                let (e, variant) = code_row(&code.if_variants, k, "invalid code row in if_variants")?;
                let pl = self.place(b, place)?;
                let facts = code.enums.get(host_index(e)).ok_or(malformed("an enum past its code"))?;
                if self.variant_of(pl, facts, &code.discrs)? != variant {
                    return Ok(Flow::Goto(fail));
                }
            }
            Op::IfSame { k, fail } => {
                let s = code_row(&code.if_sames, k, "invalid code row in if_sames")?;
                let (want, have) = (self.val(b, s.a)?, self.val(b, s.b)?);
                if s.konst && matches!(want, Val::Mem(_)) {
                    return Err(unsupported("a constant pattern of an aggregate type"));
                }
                if !self.same(want, have, s.ty)? {
                    return Ok(Flow::Goto(fail));
                }
            }
            Op::IfLen { place, k, fail } => {
                let (len, at_least) = code_row(&code.if_lens, k, "invalid code row in if_lens")?;
                let pl = self.projected_place(b, place)?;
                let have = pl.len_meta().ok_or(malformed("a slice place with no length"))?;
                if if at_least { have < len } else { have != len } {
                    return Ok(Flow::Goto(fail));
                }
            }
            Op::Copy { dst, src, ty } => {
                let info = code_row(&code.tys, ty, "invalid code row in tys")?;
                let size = info.size;
                let (d, s) = (self.place(b, dst)?, self.place(b, src)?);
                if matches!(self.reg_out(b, src)?, Out::Indirect(..)) {
                    self.validate_read(s, info)?;
                }
                if size == 0 {
                    self.typed_access(s, 0, 0)?;
                    self.typed_access(d, 0, 0)?;
                } else {
                    let sp = self.loaded_ptr(s)?;
                    let dp = self.writable_ptr(d, size)?;
                    self.work.mem.copy(sp, dp, size)?;
                }
            }
            Op::Late { k } => {
                // A pending stop made this code incomplete when it was compiled
                // (machine/late.rs): the next evaluation compiles it again before running it.
                return Err(code.lates.get(host_index(k)).ok_or(malformed("a stop past its code"))?.stop());
            }
        }
        Ok(Flow::Next)
    }

    /// A `const fn` call: the callee's code (compiled when first called), its frame, its
    /// arguments in its first registers.
    fn call<A: Allocator + Copy>(&mut self, codes: &mut CodeTable<A>, f: Frame, dst: Reg, k: u32) -> R<'a, ()> {
        let (item, args, link, regs) = {
            let c = codes.list.get(host_index(f.code)).and_then(|c| c.calls.get(host_index(k)))
                .ok_or(malformed("call past its code table"))?;
            (c.item, c.args, c.link.get(), c.regs)
        };
        self.charge_steps(u64::from(regs.1))?;
        let ci = if link != u32::MAX && codes.list.get(host_index(link)).is_some_and(|c| c.complete) {
            link
        } else {
            let caller = codes.list.get(host_index(f.code)).ok_or(malformed("caller past the code table"))?;
            let arg_regs = code_rows(&caller.regs_of, regs)?;
            let mut param_tys = scratch_vec::<PTy>(self.alloc);
            for &(_, t) in arg_regs {
                with alloc = self.alloc { param_tys.try_push(t)?; }
            }
            let before = self.steps;
            let ci = self.code(codes, item, args, &param_tys)?;
            self.stable_prefix &= self.steps == before;
            codes.list.get(host_index(f.code)).and_then(|c| c.calls.get(host_index(k)))
                .ok_or(malformed("call past its code table after compilation"))?.link.set(ci);
            ci
        };
        let caller = codes.list.get(host_index(f.code)).ok_or(malformed("caller past the code table"))?;
        let callee = codes.list.get(host_index(ci)).ok_or(malformed("callee past the code table"))?;
        if regs.1 != callee.params || callee.params > callee.regs {
            return Err(malformed("a call with another count of arguments than parameters"));
        }
        let base = f.base.checked_add(caller.regs).ok_or(malformed("register base overflow"))?;
        let frame = self.work.frames.last_mut().ok_or(malformed("call without a caller"))?;
        frame.pc = f.pc.checked_add(1).ok_or(malformed("return address overflow"))?;
        self.enter(codes, ci, dst, base)?;
        for (i, &(r, _)) in (0..regs.1).zip(code_rows(&caller.regs_of, regs)?.iter()) {
            // The argument count is a u32 and enter checked base + callee.regs.
            let arg = self.reg_out(f.base, r)?;
            self.set(base, i, arg)?;
        }
        Ok(())
    }

    // ---- Types ----

    fn node(&self, t: PTy) -> R<'a, PNode> {
        Ok(portable::node(self.ground.view(), t)?)
    }

    /// The value of ground array length `n` (a `ConstValue` once grounded).
    fn len(&self, n: PTy) -> R<'a, u64> {
        let len = self.ground.view().value_u64(n).ok_or(malformed("an array length that is not a value"))?;
        // Unsizing a raw array pointer does not request its pointee layout.
        // Reject oversized metadata before a target-width store can truncate it.
        if self.target.ptr_bytes == PtrBytes::B4 && len > u64::from(u32::MAX) {
            return Err(malformed("an array length larger than target `usize::MAX`"));
        }
        Ok(len)
    }

    fn cx(&mut self) -> (LayoutCx<'_, 't>, &mut L) {
        (LayoutCx { ground: self.ground, facts: self.world, scratch: self.alloc }, self.layout)
    }

    /// Layout providers and persisted records must obey the target's signed offset bound.
    fn check_extent(&self, size: u64, align: u8) -> R<'a, ()> {
        crate::mem::check_extent(self.target, size, align)?;
        Ok(())
    }

    fn size_align(&mut self, t: PTy) -> R<'a, (u64, u8)> {
        let (mut cx, l) = self.cx();
        let (size, align) = l.size_align(t, &mut cx)?;
        self.check_extent(size, align)?;
        Ok((size, align))
    }

    fn field_offset(&mut self, t: PTy, variant: u32, field: u32) -> R<'a, u64> {
        let (mut cx, l) = self.cx();
        Ok(l.field_offset(t, variant, field, &mut cx)?)
    }

    fn repr(&mut self, t: PTy) -> R<'a, Repr> {
        Ok(match self.node(t)? {
            n @ (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_)) => Repr::Scalar(layout::int_size_for_layout(n, self.target).ok_or(malformed("an int size"))?),
            PNode::Float(FloatTy::F32) => Repr::Scalar(4),
            PNode::Float(FloatTy::F64) => Repr::Scalar(8),
            // binary16 and binary128: size and alignment their width (the targets' ABIs).
            PNode::Float(FloatTy::F16) => Repr::Scalar(2),
            PNode::Float(FloatTy::F128) => Repr::Scalar(16),
            PNode::Ref(_, p) | PNode::Ptr(_, p) => {
                if let Some(tail) = layout::wide_tail(self.world, self.ground, p, self.alloc)? {
                    Repr::Pair(tail)
                } else {
                    Repr::Scalar(self.target.ptr_bytes.bytes_u64())
                }
            }
            PNode::FnPtr(..) => Repr::Scalar(self.target.ptr_bytes.bytes_u64()),
            PNode::FnDef(..) | PNode::Never => Repr::Zst,
            PNode::Str | PNode::Slice(_) | PNode::Dynamic(_) => return Err(unsupported("a value of an unsized type")),
            PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..) | PNode::Array(..)
            | PNode::Pat(..) | PNode::Adt(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => match self.size_align(t)?.0 {
                0 => Repr::Zst,
                n => Repr::Mem(n),
            },
        })
    }

    /// What reading, writing and making a value of `t` needs.
    fn tyinfo(&mut self, t: PTy) -> R<'a, TyInfo> {
        let repr = self.repr(t)?;
        let (size, align) = self.size_align(t)?;
        let expected = match repr {
            Repr::Zst => 0,
            Repr::Mem(n) | Repr::Scalar(n) => n,
            Repr::Pair(_) => 2 * self.target.ptr_bytes.bytes_u64(),
        };
        if expected != size {
            return Err(unsupported("a layout whose size differs from the evaluator's representation"));
        }
        let valid = match self.node(t)? {
            PNode::Bool => Valid::Bool,
            PNode::Char => Valid::Char,
            PNode::Ref(..) => Valid::Ref,
            PNode::FnPtr(..) => Valid::FnPtr,
            PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) => Valid::Num,
            PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
            | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
            | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
            | PNode::Foreign(..) => Valid::Any,
        };
        Ok(TyInfo { ty: t, repr, size, align, valid })
    }

    /// The ground type of field `field` (of the variant's own numbering) of ADT, tuple, record or
    /// structural union `t`.
    fn field_ty(&mut self, t: PTy, variant: u32, field: u32) -> R<'a, PTy> {
        match self.node(t)? {
            PNode::Tuple(l) | PNode::Record(_, l) => type_list(self.ground.view(), l)
                .and_then(|l| l.get(host_index(field)).copied())
                .ok_or(malformed("a tuple field past its tuple")),
            PNode::Union(l) => {
                if field != 0 {
                    return Err(malformed("a union variant field other than 0"));
                }
                type_list(self.ground.view(), l)
                    .and_then(|l| l.get(host_index(variant)).copied())
                    .ok_or(malformed("a union variant past its union"))
            }
            PNode::Adt(key, args) => {
                let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                let index = host_index(variant);
                let v = adt.variants.get(index).ok_or(malformed("a variant past its ADT"))?;
                if field >= v.fields.len {
                    return Err(malformed("a field past its variant"));
                }
                let row = v.fields.start.checked_add(field).ok_or(malformed("an overflowing ADT field row"))?;
                Ok(layout::field_ty(key, &adt, row, args, self.ground, self.alloc, self.world)?)
            }
            PNode::Array(e, _) | PNode::Slice(e) => Ok(e),
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Pat(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
            | PNode::Foreign(..) => Err(malformed("a field of a type with none")),
        }
    }

    fn variant_fields(&self, t: PTy, variant: u32) -> R<'a, u32> {
        match reflected_fields(self.node(t)?) {
            ReflectedFields::Adt(key) => {
                let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                let index = host_index(variant);
                Ok(adt.variants.get(index).ok_or(malformed("a variant past its ADT"))?.fields.len)
            }
            ReflectedFields::Tuple(_) | ReflectedFields::Record(_) | ReflectedFields::None => Err(malformed("a tuple-struct pattern of a type that is not an ADT")),
        }
    }

    fn resolve(&mut self, item: ItemKey, args: List) -> R<'a, (ItemKey, List)> {
        let world = self.world;
        world.resolve(item, args, self.ground, self.alloc).ok_or(Stop::Refused(Refusal::Missing { what: "impl for an associated item", item }))
    }

    // ---- Memory ----

    fn queue_relocs(&mut self, id: AllocId, floor: u32) -> R<'a, ()> {
        let visits = self.work.mem.relocs(id)?.len();
        self.charge_steps(host_count(visits))?;
        let work = &mut *self.work;
        with alloc = work.mem.storage() {
            for &(_, target) in work.mem.relocs(id)? {
                if target.0 >= floor {
                    work.order.try_insert(target)?;
                }
            }
        }
        Ok(())
    }

    /// Escaping pointers reserve their identities even when their storage dies.
    /// Walk each allocation once, including cycles and already escaped targets.
    fn escape_relocs(&mut self, floor: u32) -> R<'a, ()> {
        let mut next = 0;
        while let Some(&id) = self.work.order.get_index(next) {
            next += 1;
            self.work.mem.mark_escaped(id);
            self.queue_relocs(id, floor)?;
        }
        self.work.order.clear();
        Ok(())
    }

    /// Only the by-value aggregate transfers temporary storage to the caller.
    /// Its relocations expose pointers, but the backing id itself need not escape.
    fn reclaim_temps(&mut self, f: Frame, value: Out) -> R<'a, ()> {
        let end = u32::from_usize(self.work.mem.alloc_count()).ok_or(malformed("allocation count overflow"))?;
        let count = end.checked_sub(f.allocs).ok_or(malformed("frame allocation base past memory"))?;
        self.charge_steps(u64::from(count))?;
        let mem = &mut self.work.mem;
        let mut seed = |id: AllocId| -> R<'a, ()> {
            if id.0 >= f.allocs {
                if id.0 >= end {
                    return Err(malformed("return pointer past memory"));
                }
                mem.mark_escaped(id);
            }
            Ok(())
        };
        let mut keep_mem = None;
        match value {
            Out::Ptr(p) => seed(p.alloc)?,
            Out::Pair(pair) => {
                for word in [pair.first(), pair.second()] {
                    if let Scalar::Ptr(p) = word {
                        seed(p.alloc)?;
                    }
                }
            }
            Out::Place(pl) | Out::Temporary(pl, _) | Out::Indirect(pl, ..) => {
                if pl.alloc != NO_ALLOC {
                    seed(AllocId(pl.alloc))?;
                }
                if let Some(Scalar::Ptr(p)) = pl.meta() {
                    seed(p.alloc)?;
                }
            }
            Out::Mem(p) => keep_mem = (p.alloc.0 >= f.allocs).then_some(p.alloc),
            Out::Zst | Out::Int(_) | Out::Int128(_) => {}
        }

        with alloc = mem.storage() {
            for i in f.allocs..end {
                let id = AllocId(i);
                if mem.is_escaped(id) {
                    self.work.order.try_insert(id)?;
                }
            }
        }
        if let Some(id) = keep_mem {
            self.queue_relocs(id, f.allocs)?;
        }
        self.escape_relocs(f.allocs)?;

        let work = &mut *self.work;
        let mut aggregate = None;
        while work.temps.len() > host_index(f.temps) {
            let id = work.temps.pop().ok_or(malformed("missing frame temporary"))?;
            if Some(id) == keep_mem {
                aggregate = Some(id);
            } else if !work.mem.is_promoted(id) {
                work.mem.kill_tracked(id);
            }
        }
        if let Some(id) = aggregate {
            with alloc = work.mem.storage() { work.temps.try_push(id)?; }
        }
        Ok(())
    }

    fn temp_i(&mut self, t: TyInfo) -> R<'a, Pointer> {
        self.temp_region(t.size, t.align)
    }

    fn temp_region(&mut self, size: u64, align: u8) -> R<'a, Pointer> {
        with alloc = self.work.mem.storage() { self.work.temps.try_reserve(1)?; }
        let id = self.grow_memory(|mem| mem.allocate(size, align, true, Origin::Data))?;
        with alloc = self.work.mem.storage() { self.work.temps.try_push(id)?; }
        Ok(Pointer { alloc: id, offset: 0 })
    }

    /// Relocations can be loaded before their declared type is needed.
    /// Recover that type independently of the allocation's current bytes.
    fn static_type(&mut self, item: ItemKey) -> R<'a, Option<PTy>> {
        let &(id, state) = self.work.statics.get(&item).ok_or(malformed("an unregistered static"))?;
        match state {
            StaticLayout::Declared(ty) | StaticLayout::Known(ty, ..) => return Ok(Some(ty)),
            StaticLayout::Relocation => {}
        }
        let world = self.world;
        let body = match world.body(item) {
            Err(blaze_typeck::Missing) => return Err(Stop::Need(Need { kind: NeedKind::Body, item, args: List::EMPTY })),
            Ok(None) => return Ok(None),
            Ok(Some(body)) => body,
        };
        if !body.columns_valid() {
            return Err(malformed("static initializer columns have different lengths"));
        }
        let root = body.body.root;
        let ty = match body.adjust_rows(root).next_back() {
            Some(row) => body.adjusts.2.get(row),
            None => body.expr_ty.get(root.ix()),
        }.ok_or(malformed("a static initializer without a root type"))?;
        self.read_add(body.hash)?;
        let ty = blaze_build::ground(body.types, *ty, &[], self.ground, self.alloc, world)
            .map_err(|error| {
                if let blaze_build::BuildError::Erasure(cause) = error {
                    Stop::Refused(ground_failure(cause))
                } else {
                    Stop::Refused(layout::ground_refusal(&error, None, Refusal::Unsupported {
                        what: "a static's declared type has no ground form",
                    }))
                }
            })?;
        self.work.statics.try_reserve(1)?;
        self.work.mem.mark_escaped(id);
        self.work.statics.insert(item, (id, StaticLayout::Declared(ty)));
        Ok(Some(ty))
    }

    /// Layout-only operations need no storage for a static's bytes. Keep the
    /// declaration separate from the heap region installed later by decode.
    fn ensure_static_layout(&mut self, id: AllocId) -> R<'a, (u64, u8)> {
        let a = self.work.mem.get(id)?;
        if !a.live {
            return Err(Stop::Refused(Refusal::Dangling));
        }
        if a.loaded {
            return Ok((a.len(), a.align_log2));
        }
        let Origin::Static(item) = a.origin else { return Err(malformed("an unloaded non-static allocation")) };
        let world = self.world;
        let &(_, state) = self.work.statics.get(&item).ok_or(malformed("an unregistered static"))?;
        let declared = match state {
            StaticLayout::Known(_, size, align) => return Ok((size, align)),
            StaticLayout::Declared(ty) => Some(ty),
            StaticLayout::Relocation => self.static_type(item)?,
        };
        if let Some(ty) = declared {
            if !matches!(self.node(ty)?, PNode::Foreign(..)) && !layout::is_unsized(world, self.ground, ty, self.alloc)? {
                let (size, align) = self.size_align(ty)?;
                self.work.statics.try_reserve(1)?;
                self.work.mem.mark_escaped(id);
                self.work.statics.insert(item, (id, StaticLayout::Known(ty, size, align)));
                return Ok((size, align));
            }
        }
        // Without a declared layout, only an immutable record may supply it.
        self.ensure_loaded(id)?;
        let a = self.work.mem.get(id)?;
        Ok((a.len(), a.align_log2))
    }

    /// A static's or decoded record's allocation, its bytes loaded.
    fn ensure_loaded(&mut self, id: AllocId) -> R<'a, ()> {
        let a = self.work.mem.get(id)?;
        if a.mut_static {
            let Origin::Static(item) = a.origin else { return Err(malformed("a mutable static with no item")) };
            return Err(Stop::Refused(Refusal::MutableStatic { item }));
        }
        if a.loaded {
            return Ok(());
        }
        let Origin::Static(item) = a.origin else { return Ok(()) };
        let key = RecordKey::for_target_layout(self.instance(item, List::EMPTY)?, self.target);
        let world = self.world;
        let rec = world.record(key).map_err(|_| Stop::Need(Need { kind: NeedKind::Value, item, args: List::EMPTY }))?;
        self.read_add(key.0)?;
        if rec.key != key {
            return Err(malformed("a static record for another instance"));
        }
        self.decode(rec, Some(id))?;
        let root = rec.data.allocs.first().ok_or(malformed("a static record without a root"))?;
        self.work.mem.get_mut(id)?.record_mutable = root.mutable;
        Ok(())
    }

    fn read(&mut self, p: Pointer, n: u64) -> R<'a, Scalar> {
        self.ensure_loaded(p.alloc)?;
        Ok(self.work.mem.read(p, n)?)
    }

    /// Guaranteed log2 byte alignment of `ptr` within its allocation: the allocation's own
    /// alignment when `ptr.offset == 0`, otherwise capped by the lowest set bit of `ptr.offset`.
    fn place_align_log2(&self, ptr: Pointer) -> R<'a, u8> {
        let src = self.work.mem.get(ptr.alloc)?.align_log2;
        Ok(src.min(Place::of(ptr).offset_align()))
    }

    /// Only a trait object adds a concrete layout to the static prefix.
    fn dynamic_layout(&mut self, pl: Place) -> R<'a, (u64, u8)> {
        let Some(Scalar::Ptr(meta)) = pl.meta() else { return Ok((0, 0)) };
        let vt = self.vtable_at(meta)?;
        self.size_align(vt.vtable.concrete)
    }

    fn vtable_at(&self, meta: Pointer) -> R<'a, ConstVtable> {
        let Origin::Vtable(key) = self.work.mem.get(meta.alloc)?.origin else {
            return Err(malformed("non-vtable pointer metadata"));
        };
        let &(vt, id) = self.work.vtables.get(&key).ok_or(malformed("an unregistered vtable"))?;
        if meta.offset != 0 || id != meta.alloc {
            return Err(malformed("a pointer outside its vtable"));
        }
        self.work.mem.check_access(meta, 0)?;
        Ok(vt)
    }

    /// Forming a reference checks the address without reading the referent.
    /// Integer addresses additionally require proof of a zero-sized referent.
    fn reference_access(&mut self, pl: Place, ty: PTy, align: u8) -> R<'a, u64> {
        let (size, required) = match pl.meta() {
            None => (Some(self.size_align(ty)?.0), align),
            Some(Scalar::Int(_)) => {
                let (mut cx, layout) = self.cx();
                (layout.slice_size(ty, pl.meta, &mut cx)?, align)
            }
            Some(Scalar::Ptr(_)) => {
                let concrete = self.dynamic_layout(pl)?;
                let (mut cx, layout) = self.cx();
                (layout.dyn_size(ty, concrete, &mut cx)?, align.max(concrete.1))
            }
        };
        let Some(size) = size else {
            let len = if pl.alloc == NO_ALLOC { 0 } else { self.ensure_static_layout(pl.ptr()?.alloc)?.0 };
            return Err(Stop::Refused(Refusal::OutOfBounds { offset: pl.offset, size: u64::MAX, len }));
        };
        self.layout_access(pl, size, required)?;
        Ok(size)
    }

    /// Only byte operations need the contents of an unloaded static.
    fn typed_access(&mut self, pl: Place, size: u64, align: u8) -> R<'a, ()> {
        if size != 0 {
            self.ensure_loaded(pl.ptr()?.alloc)?;
        }
        self.layout_access(pl, size, align)
    }

    /// Counting trailing zeros avoids shifting by an untrusted alignment exponent.
    fn layout_access(&mut self, pl: Place, size: u64, align: u8) -> R<'a, ()> {
        self.check_extent(size, align)?;
        if pl.alloc == NO_ALLOC {
            if size == 0 && pl.offset != 0 && pl.offset.trailing_zeros() >= u32::from(align) {
                return Ok(());
            }
            return Err(Stop::Refused(Refusal::IntAsPointer));
        }
        self.allocated_access(pl.ptr()?, size, align, pl.offset_align())
    }

    fn allocated_access(&mut self, ptr: Pointer, size: u64, align: u8, offset_align: u8) -> R<'a, ()> {
        let (len, base_align) = self.ensure_static_layout(ptr.alloc)?;
        if ptr.offset.checked_add(size).map_or(true, |end| end > len) {
            return Err(Stop::Refused(Refusal::OutOfBounds { offset: ptr.offset, size, len }));
        }
        let actual = base_align.min(offset_align);
        if actual < align {
            return Err(Stop::Refused(Refusal::Misaligned { required_log2: align, actual_log2: actual }));
        }
        Ok(())
    }

    fn loaded_ptr(&mut self, pl: Place) -> R<'a, Pointer> {
        let ptr = pl.ptr()?;
        self.ensure_loaded(ptr.alloc)?;
        Ok(ptr)
    }

    fn writable_ptr(&mut self, pl: Place, size: u64) -> R<'a, Pointer> {
        let ptr = self.loaded_ptr(pl)?;
        if size != 0 && self.work.mem.get(ptr.alloc)?.shared_root.is_some() {
            self.require_writable(pl, size)?;
        }
        Ok(ptr)
    }

    // load_i checks scalar bytes and metadata. Indirect reads must also
    // validate active fields, referents and nonstandard integer widths.
    fn checked_typed_load(&mut self, pl: Place, info: TyInfo) -> R<'a, Val> {
        if matches!(info.repr, Repr::Mem(_) | Repr::Zst) || info.valid == Valid::Ref
            || (info.valid == Valid::Num && matches!(self.node(info.ty)?, PNode::Int(IntTy::Bits(_)) | PNode::Uint(UintTy::Bits(_))))
        {
            self.validate_read(pl, info)?;
        }
        self.load_i(pl, info)
    }

    fn load_i(&mut self, pl: Place, t: TyInfo) -> R<'a, Val> {
        let value = match t.repr {
            Repr::Zst => {
                self.typed_access(pl, 0, 0)?;
                Val::Zst
            }
            Repr::Scalar(n) => {
                let ptr = self.loaded_ptr(pl)?;
                let s = self.work.mem.read(ptr, n)?;
                self.validate_scalar(s, t.valid)?;
                Val::scalar(s)
            }
            Repr::Pair(tail) => {
                let ptr = self.loaded_ptr(pl)?;
                let width = self.target.ptr_bytes.bytes_u64();
                let data = self.work.mem.read(ptr, width)?;
                self.validate_scalar(data, t.valid)?;
                let meta = self.work.mem.read(ptr.at(width), width)?;
                self.validate_metadata(tail, meta)?;
                Val::pair(data, meta)
            }
            Repr::Mem(n) => {
                let ptr = self.loaded_ptr(pl)?;
                let align = t.align.max(self.place_align_log2(ptr)?);
                let to = self.temp_region(t.size, align)?;
                self.work.mem.copy(ptr, to, n)?;
                Val::Mem(to)
            }
        };
        // Even a discarded reference must have valid backing. Check the
        // address after both words are validated, without reading its target.
        if t.valid == Valid::Ref {
            let PNode::Ref(mutbl, target) = self.node(t.ty)? else {
                return Err(malformed("a reference load without a reference type"));
            };
            let referent = self.deref(value)?;
            let align = self.pointee_align(target)?;
            let size = self.reference_access(referent, target, align)?;
            if mutbl == Mutbl::Mut && size != 0 {
                self.require_writable(referent, size)?;
            }
        }
        Ok(value)
    }

    fn load(&mut self, pl: Place, t: PTy) -> R<'a, Val> {
        let t = self.tyinfo(t)?;
        self.load_i(pl, t)
    }

    fn store_i(&mut self, pl: Place, t: TyInfo, v: Val) -> R<'a, ()> {
        match (t.repr, v) {
            (Repr::Zst, Val::Zst | Val::Int(_) | Val::Int128(_) | Val::Ptr(_) | Val::Pair(_) | Val::Mem(_)) => self.typed_access(pl, 0, 0),
            (Repr::Scalar(n), v) => {
                let ptr = self.writable_ptr(pl, n)?;
                let Some(s) = v.as_scalar() else { return Err(malformed("a value of another shape than its type")) };
                Ok(self.work.mem.write(ptr, n, s)?)
            }
            (Repr::Pair(_), Val::Pair(pair)) => {
                let width = self.target.ptr_bytes.bytes_u64();
                let ptr = self.writable_ptr(pl, 2 * width)?;
                self.work.mem.write(ptr, width, pair.first())?;
                Ok(self.work.mem.write(ptr.at(width), width, pair.second())?)
            }
            (Repr::Mem(n), Val::Mem(src)) => {
                let ptr = self.writable_ptr(pl, n)?;
                self.ensure_loaded(src.alloc)?;
                Ok(self.work.mem.copy(src, ptr, n)?)
            }
            (Repr::Pair(_), Val::Zst | Val::Int(_) | Val::Int128(_) | Val::Ptr(_) | Val::Mem(_))
            | (Repr::Mem(_), Val::Zst | Val::Int(_) | Val::Int128(_) | Val::Ptr(_) | Val::Pair(_)) => Err(malformed("a value of another shape than its type")),
        }
    }

    fn store(&mut self, pl: Place, t: PTy, v: Val) -> R<'a, ()> {
        let t = self.tyinfo(t)?;
        self.store_i(pl, t, v)
    }

    fn spill(&mut self, v: Val, t: PTy) -> R<'a, Place> {
        if let Val::Mem(p) = v {
            return Ok(Place::of(p));
        }
        let t = self.tyinfo(t)?;
        let pl = Place::of(self.temp_i(t)?);
        self.store_i(pl, t, v)?;
        Ok(pl)
    }

    /// The place a pointer value points to. Does not load or read the pointee: `&raw const *p`
    /// may form a place from a null, integer, uninitialized, or dangling pointer without
    /// dereferencing it; reads, writes, non-zero projections, and safe references check
    /// provenance, liveness, and bounds.
    fn deref(&self, v: Val) -> R<'a, Place> {
        Ok(match v {
            Val::Ptr(p) => Place::of(p),
            Val::Int(addr) => Place::from_int(addr, None),
            Val::Pair(pair) => {
                let meta = Some(pair.second());
                match pair.first() {
                    Scalar::Ptr(p) => Place::with_meta(p, meta),
                    Scalar::Int(addr) => {
                        let addr = u64::try_from(addr).map_err(|_| Stop::Refused(Refusal::IntAsPointer))?;
                        Place::from_int(addr, meta)
                    }
                }
            }
            Val::Int128(_) => return Err(Stop::Refused(Refusal::IntAsPointer)),
            Val::Zst | Val::Mem(_) => return Err(malformed("a dereference of a value that is not a pointer")),
        })
    }

    /// At each level of a nested DST, layout has already rounded the field offset
    /// to its static alignment. Rounding again to the concrete alignment gives
    /// the maximum of the two power-of-two alignments, as in `dyn_size`.
    fn field_place(&mut self, pl: Place, mut off: u64, tail: bool) -> R<'a, Place> {
        let meta = if tail { pl.meta() } else { None };
        if let Some(Scalar::Ptr(_)) = meta {
            let align = self.dynamic_layout(pl)?.1;
            let mask = 1u64.checked_shl(u32::from(align)).ok_or(malformed("a dyn tail alignment"))? - 1;
            off = off.checked_add(mask).ok_or(malformed("a dyn tail offset"))? & !mask;
        }
        self.place_offset(pl, off, meta)
    }

    /// Offsets a place by `off` bytes (field or index projection), replacing its metadata with
    /// `meta`. A zero-byte projection preserves provenance-free and dangling places as Rust's
    /// `&raw const (*p).first_field` allows; a non-zero projection requires a live allocation
    /// and stays within `0..=len`, even before a static's bytes are loaded.
    fn place_offset(&mut self, pl: Place, off: u64, meta: Option<Scalar>) -> R<'a, Place> {
        if let Some(Scalar::Int(len)) = meta {
            u64::try_from(len).map_err(malformed_integer("slice metadata wider than a word"))?;
        }
        if off == 0 {
            let (meta_alloc, meta) = Place::encode_meta(meta);
            return Ok(Place { alloc: pl.alloc, meta_alloc, offset: pl.offset, meta });
        }
        let ptr = pl.ptr()?;
        let (len, _) = self.ensure_static_layout(ptr.alloc)?;
        let new_off = ptr.offset.checked_add(off).ok_or(Stop::Refused(Refusal::OutOfBounds {
            offset: u64::MAX,
            size: 0,
            len,
        }))?;
        if new_off > len {
            return Err(Stop::Refused(Refusal::OutOfBounds { offset: new_off, size: 0, len }));
        }
        self.check_extent(new_off, 0)?;
        Ok(Place::with_meta(Pointer { alloc: ptr.alloc, offset: new_off }, meta))
    }

    /// Encode a checked reference or a raw pointer to `pl`. A constant's value used as a place
    /// is a fresh temporary at each use (the Reference, "Constant items": "constants are
    /// essentially inlined wherever they are used"; "Temporaries"): borrowing it copies its
    /// decoded record into a temporary of its own, so two borrows of one constant are two
    /// allocations, as two uses may be in the program, and a write through `&mut` or `*mut`
    /// reaches only its own copy. Reads take the record in place.
    fn borrow(&mut self, pl: &mut Place) -> R<'a, Val> {
        if pl.alloc == NO_ALLOC {
            return Ok(match pl.meta() {
                Some(m) => Val::pair(Scalar::Int(u128::from(pl.offset)), m),
                None => Val::Int(pl.offset),
            });
        }
        let id = AllocId(pl.alloc);
        let allocation = self.work.mem.get(id)?;
        if allocation.decoded_root {
            let (size, align) = (allocation.len(), allocation.align_log2);
            let copy = self.temp_region(size, align)?;
            self.work.mem.copy(Pointer { alloc: id, offset: 0 }, copy, size)?;
            pl.alloc = copy.alloc.0;
        }
        self.work.mem.mark_addr_taken(AllocId(pl.alloc));
        let ptr = Pointer { alloc: AllocId(pl.alloc), offset: pl.offset };
        Ok(match pl.meta() {
            Some(m) => Val::pair(Scalar::Ptr(ptr), m),
            None => Val::Ptr(ptr),
        })
    }

    /// The pointer to fn instance `named`: one zero-sized allocation per instance key an
    /// evaluation, which remembers the instance so the record can name it ([`ConstFn`]).
    fn fn_ptr(&mut self, named: ConstFn) -> R<'a, Pointer> {
        let id = match self.work.fns.get(&named.key) {
            Some(&(_, id)) => id,
            None => {
                self.work.fns.try_reserve(1)?;
                let id = self.grow_memory(|mem| mem.allocate(0, 0, false, Origin::Fn(named.key)))?;
                self.work.mem.mark_escaped(id);
                self.work.fns.insert(named.key, (named.instance, id));
                id
            }
        };
        Ok(Pointer { alloc: id, offset: 0 })
    }

    /// The pointer to vtable `named`: one zero-sized allocation per vtable key an evaluation,
    /// which remembers the table reference so the record can name it ([`ConstVtable`]).
    fn vtable_ptr(&mut self, named: ConstVtable) -> R<'a, Pointer> {
        let id = match self.work.vtables.get(&named.key) {
            Some(&(known, id)) => {
                if known != named {
                    return Err(malformed("different trait objects named by one vtable key"));
                }
                id
            }
            None => {
                self.work.vtables.try_reserve(1)?;
                let id = self.grow_memory(|mem| mem.allocate(0, 0, false, Origin::Vtable(named.key)))?;
                self.work.mem.mark_escaped(id);
                self.work.vtables.insert(named.key, (named, id));
                id
            }
        };
        Ok(Pointer { alloc: id, offset: 0 })
    }

    fn static_alloc(&mut self, item: ItemKey, mutable: bool, layout: StaticLayout) -> R<'a, AllocId> {
        if let Some(&(id, known)) = self.work.statics.get(&item) {
            if matches!(known, StaticLayout::Relocation) && matches!(layout, StaticLayout::Declared(_)) {
                self.work.statics.try_reserve(1)?;
                self.work.mem.mark_escaped(id);
                self.work.statics.insert(item, (id, layout));
            }
            if mutable {
                self.work.mem.get_mut(id)?.mut_static = true;
            }
            return Ok(id);
        }
        self.work.statics.try_reserve(1)?;
        let id = self.grow_memory(|mem| mem.allocate(0, 0, false, Origin::Static(item)))?;
        let a = self.work.mem.get_mut(id)?;
        a.loaded = false;
        a.mut_static = mutable;
        self.work.mem.mark_escaped(id);
        self.work.statics.insert(item, (id, layout));
        Ok(id)
    }

    /// A record's allocations in memory: the root at `root` (a static's own) or a new one. A
    /// fn word's instance is the one the record names ([`ConstRecord::fns`]): its arguments are
    /// of this evaluation's ground table, as every record of one evaluator's world is (the
    /// records are made over the one table the evaluator keeps: blaze-ladder front2/consts.rs
    /// `Consts::unit`, run.rs `eval_consts`).
    fn decode<A: core::alloc::Allocator>(&mut self, record: &ConstRecord<A>, root: Option<AllocId>) -> R<'a, AllocId> {
        let rec = &record.data;
        if rec.allocs.is_empty() || record.init_masks.len() != rec.allocs.len() {
            return Err(malformed("a record missing its root or initialization masks"));
        }
        // Each column fits a host slice (32- or 64-bit). Charge even empty
        // allocations, which would otherwise bypass the byte limit.
        self.charge_steps(host_count(rec.allocs.len()))?;
        self.charge_steps(host_count(record.type_ids.len()))?;
        self.charge_steps(host_count(record.mut_statics.len()))?;
        self.charge_steps(host_count(record.fns.len()))?;
        self.charge_steps(host_count(record.vtables.len()))?;
        // Validate the builder's allocation form before resolving any target.
        // In particular, a bad relocation must not register a static or fn.
        for a in rec.allocs.iter() {
            self.charge_steps(host_count(a.relocs.len()))?;
        }
        rec.check_for_ptr_size(self.target.ptr_bytes.bytes_u64()).map_err(data_failure)?;
        // The record's binary searches need a unique row for each key.
        if !record.mut_statics.windows(2).all(|w| matches!(w, [a, b] if a < b)) {
            return Err(malformed("a record with unsorted or duplicate mutable static targets"));
        }
        if !record.fns.windows(2).all(|w| matches!(w, [a, b] if a.key < b.key)) {
            return Err(malformed("a record with unsorted or duplicate function keys"));
        }
        if !record.vtables.windows(2).all(|w| matches!(w, [a, b] if a.key < b.key)) {
            return Err(malformed("a record with unsorted or duplicate vtable keys"));
        }
        if !record.type_ids.windows(2).all(|w| matches!(w, [a, b] if a.bits < b.bits)) {
            return Err(malformed("a record with unsorted or duplicate type ids"));
        }
        // The `TypeId`s its bytes hold, learned: a reflection intrinsic asked of one resolves it
        // here as if this evaluation had made it (the bits are the type's, in every evaluation).
        for t in record.type_ids.iter() {
            self.work.type_ids.try_reserve(1)?;
            if *self.work.type_ids.entry(t.bits).or_insert(t.target) != t.target {
                return Err(malformed("different types named by one type id"));
            }
        }
        let mut ids = scratch_vec::<AllocId>(self.alloc);
        for (i, a) in rec.allocs.iter().enumerate() {
            let size = host_count(a.bytes.len());
            self.check_extent(size, a.align)?;
            let id = match (i == 0, root) {
                (true, Some(r)) => {
                    self.grow_memory(|mem| mem.resize_unloaded(r, size))?;
                    self.work.mem.get_mut(r)?.align_log2 = a.align;
                    r
                }
                (true, None) | (false, None | Some(_)) => self.grow_memory(|mem| mem.allocate(size, a.align, false, Origin::Data))?,
            };
            with alloc = self.alloc { ids.try_push(id)?; }
        }
        let mut relocs = scratch_vec::<(u64, AllocId)>(self.alloc);
        for ((a, &id), mask) in rec.allocs.iter().zip(ids.iter()).zip(record.init_masks.iter()) {
            relocs.clear();
            for r in a.relocs.iter() {
                let target = match r.target {
                    DataTarget::Local(j) => {
                        let index = host_index(j);
                        *ids.get(index).ok_or(malformed("a relocation past its record"))?
                    }
                    DataTarget::Static(k) => self.static_alloc(k, record.is_mut_static(k), StaticLayout::Relocation)?,
                    DataTarget::Fn(key) => {
                        let named = record.fn_named(key).ok_or(malformed("a record's fn word whose instance the record does not name"))?;
                        self.fn_ptr(named)?.alloc
                    }
                    DataTarget::Vtable(key) => {
                        let named = record.vtable_named(key).ok_or(malformed("a record's vtable word whose table the record does not name"))?;
                        if !self.work.vtables.contains_key(&key) && self.const_vtable(named.vtable.concrete, named.object)? != named {
                            return Err(malformed("a record's vtable key disagrees with its object"));
                        }
                        self.vtable_ptr(named)?.alloc
                    }
                };
                with alloc = self.alloc { relocs.try_push((u64::from(r.offset), target))?; }
            }
            self.work.mem.fill_masked(id, &a.bytes, &relocs, mask)?;
        }
        ids.first().copied().ok_or(malformed("a record without a root allocation"))
    }

    /// The place of constant `item`'s value (record `key`), its record decoded once per
    /// evaluation.
    fn const_place(&mut self, item: ItemKey, args: List, key: RecordKey) -> R<'a, Place> {
        if let Some(&id) = self.work.decoded.get(&key) {
            return Ok(Place::of(Pointer { alloc: id, offset: 0 }));
        }
        let world = self.world;
        let Ok(rec) = world.record(key) else {
            self.retry_const = true;
            return Err(Stop::Need(Need { kind: NeedKind::Value, item, args }));
        };
        self.read_add(key.0)?;
        if rec.key != key {
            return Err(malformed("a constant record for another instance"));
        }
        self.work.decoded.try_reserve(1)?;
        let id = self.decode(rec, None)?;
        self.work.mem.mark_escaped(id);
        self.work.decoded.insert(key, id);
        self.work.mem.get_mut(id)?.decoded_root = true;
        Ok(Place::of(Pointer { alloc: id, offset: 0 }))
    }

    /// `ptr_guaranteed_cmp` (`<*const T>::guaranteed_eq`/`_ne`, `is_null`): 1 when the two
    /// addresses are equal in every run, 0 when they differ in every run, 2 when this
    /// evaluation cannot know (the intrinsic's documented contract: never wrong, unknown when
    /// not certain). `==` and `<` on pointers stay refused (`PointerCompare`): the Reference
    /// allows comparison operators in constants only on integers, floats, `bool` and `char`.
    fn guaranteed_cmp(&mut self, x: Scalar, y: Scalar) -> R<'a, u128> {
        Ok(match (x, y) {
            (Scalar::Int(i), Scalar::Int(j)) => u128::from(i == j),
            // No allocation is at address 0, so a pointer into one or one past its end is not
            // null; past that, its address is not known.
            (Scalar::Ptr(p), Scalar::Int(i)) | (Scalar::Int(i), Scalar::Ptr(p)) => {
                if self.work.mem.get(p.alloc)?.mut_static {
                    if i == 0 && p.offset == 0 { 0 } else { 2 }
                } else {
                    let (len, _) = self.ensure_static_layout(p.alloc)?;
                    if i == 0 && p.offset <= len { 0 } else { 2 }
                }
            }
            // One allocation: one base, so the addresses differ exactly when the offsets do.
            (Scalar::Ptr(p), Scalar::Ptr(q)) if p.alloc == q.alloc => u128::from(p.offset == q.offset),
            // Two allocations: distinct objects alive together do not overlap, so two pointers
            // strictly inside them differ, when at least one has an address of its own (a live
            // local of this evaluation, a static). A temporary or another constant's data may
            // become data merged with an equal value in the program, a fn target may be merged
            // with an equal fn, and one past the end of one may be the start of another: not
            // known.
            (Scalar::Ptr(p), Scalar::Ptr(q)) => {
                if self.work.mem.get(p.alloc)?.mut_static || self.work.mem.get(q.alloc)?.mut_static {
                    return Ok(2);
                }
                let (plen, _) = self.ensure_static_layout(p.alloc)?;
                let (qlen, _) = self.ensure_static_layout(q.alloc)?;
                let (pa, qa) = (self.work.mem.get(p.alloc)?, self.work.mem.get(q.alloc)?);
                let own = |a: &crate::mem::Allocation| match a.origin {
                    Origin::Local => a.live,
                    Origin::Static(_) => true,
                    Origin::Data | Origin::Fn(_) | Origin::Vtable(_) => false,
                };
                let inside = p.offset < plen && q.offset < qlen;
                if inside && (own(pa) || own(qa)) { 0 } else { 2 }
            }
        })
    }

    /// The variant of the enum value at `pl`, its tag read and decoded by `facts`: no layout
    /// lookup.
    fn variant_of(&mut self, pl: Place, facts: &EnumFacts, discrs: &[i128]) -> R<'a, u32> {
        self.decode_tag(pl, facts.tag_at(), facts.ptr_variant(), |bits| facts.variant(bits, discrs))
    }

    /// Execution and validity must agree on when provenance proves a niche tag.
    fn decode_tag(
        &mut self,
        pl: Place,
        at: Option<(u64, u64)>,
        ptr_variant: Option<u32>,
        variant: impl FnOnce(u128) -> Result<u32, Refusal<'static>>,
    ) -> R<'a, u32> {
        let bits = match at {
            Some((off, size)) => match self.read(pl.ptr()?.at(off), size)? {
                Scalar::Int(bits) => bits,
                Scalar::Ptr(p) => {
                    if p.offset <= self.ensure_static_layout(p.alloc)?.0 {
                        if let Some(v) = ptr_variant {
                            return Ok(v);
                        }
                    }
                    return Err(Stop::Refused(Refusal::PointerAsInt));
                }
            },
            None => {
                self.typed_access(pl, 0, 0)?;
                0
            }
        };
        Ok(variant(bits)?)
    }

    // ---- Operators ----

    fn unary(&mut self, op: UnOp, num: Num, v: Val) -> R<'a, Val> {
        let Some(a) = v.as_int() else { return Err(Stop::Refused(Refusal::PointerAsInt)) };
        let res = match op {
            UnOp::Not if num == Num::Bool => a ^ 1,
            UnOp::Not => {
                let (bits, _) = num.int().ok_or(malformed("`!` of a type that is not an integer"))?;
                mask(!a, bits)
            }
            UnOp::Neg => {
                if let Some(float) = num.float() {
                    return Ok(Val::int(a ^ Format::of(float).sign()));
                }
                let (bits, signed) = num.int().ok_or(malformed("`-` of a type that is not a number"))?;
                if !signed {
                    return Err(malformed("`-` of an unsigned integer"));
                }
                if sext(a, bits) == smin(bits) && self.plant != Plant::WrapOnOverflow {
                    return Err(Stop::Refused(Refusal::Overflow { op: Arith::Neg }));
                }
                mask(a.wrapping_neg(), bits)
            }
            UnOp::Deref => return Err(malformed("a deref as arithmetic")),
        };
        Ok(Val::int(res))
    }

    fn binary(&mut self, op: BinOp, num: Num, rnum: Num, l: Val, r: Val) -> R<'a, Val> {
        let (a, b) = match (l.as_int(), r.as_int()) {
            (Some(a), Some(b)) => (a, b),
            (None, None | Some(_)) | (Some(_), None) => match (l, r) {
                (Val::Ptr(p), Val::Ptr(q)) if self.plant == Plant::ComparePointers => {
                    let eq = p == q;
                    return Ok(Val::Int(u64::from(match op {
                        BinOp::Eq => eq,
                        BinOp::Ne => !eq,
                        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Add | BinOp::Sub
                        | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr
                        | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::And | BinOp::Or => p.offset < q.offset,
                    })));
                }
                (Val::Int(_) | Val::Int128(_) | Val::Ptr(_) | Val::Pair(_), Val::Int(_) | Val::Int128(_) | Val::Ptr(_) | Val::Pair(_))
                    if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
                {
                    return Err(Stop::Refused(Refusal::PointerCompare));
                }
                (Val::Ptr(_), Val::Zst | Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Mem(_) | Val::Ptr(_))
                | (Val::Zst | Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Mem(_), Val::Ptr(_)) => {
                    return Err(Stop::Refused(Refusal::PointerAsInt));
                }
                (Val::Zst | Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Mem(_),
                 Val::Zst | Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Mem(_)) => return Err(unsupported("an operator on a type that is not a scalar (a const trait)")),
            },
        };
        if let Some(f) = num.float() {
            return Ok(Val::int(crate::arith::float_binop(op, f, a, b)?));
        }
        let (bits, signed) = match num.int() {
            Some(info) => info,
            None if num == Num::Bool => (8, false),
            None => return Err(unsupported("an operator on this type")),
        };
        let rhs = match rnum.int() {
            Some(info) => info,
            None if rnum == Num::Bool => (8, false),
            None => (bits, signed),
        };
        Ok(Val::int(int_binop(op, a, b, bits, signed, rhs, self.plant)?))
    }

    /// `as` (the Reference, "Type cast expressions"): pointers here, every number in
    /// [`crate::arith::num_cast_for_layout`].
    fn cast(&mut self, v: Val, from: PTy, to: PTy) -> R<'a, Val> {
        let fnode = self.node(from)?;
        let tnode = self.node(to)?;
        if matches!(fnode, PNode::Ref(..) | PNode::Ptr(..) | PNode::FnPtr(..)) {
            if let PNode::Ptr(_, p) = tnode {
                if !layout::is_unsized(self.world, self.ground, p, self.alloc)? {
                    if let Val::Pair(pair) = v {
                        return Ok(Val::scalar(pair.first()));
                    }
                }
                return Ok(v);
            }
            if matches!(tnode, PNode::Int(_) | PNode::Uint(_)) {
                let a = v.as_int().ok_or(Stop::Refused(Refusal::PointerAsInt))?;
                return Ok(Val::int(num_cast_for_layout(PNode::Uint(UintTy::Usize), tnode, a, self.target)?));
            }
        }
        // A fieldless enum to its discriminant is `Op::Discr`.
        if matches!(fnode, PNode::Adt(..)) {
            return Err(malformed("an enum cast compiled as a scalar cast"));
        }
        let Some(a) = v.as_int() else { return Err(Stop::Refused(Refusal::PointerAsInt)) };
        Ok(Val::int(num_cast_for_layout(fnode, tnode, a, self.target)?))
    }

    // ---- Calls ----

    /// Use the validity walk's tag decoder, including niches and single-variant layouts.
    fn try_variant(&mut self, pl: Place, ty: PTy, key: ItemKey) -> R<'a, Option<ResidualVariant<'w>>> {
        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
        let (tag, packed) = match adt.kind {
            AdtKind::Struct => (0, false),
            AdtKind::Union => return Ok(None),
            AdtKind::Enum => {
                let count = u32::from_usize(adt.variants.len()).ok_or(malformed("too many enum variants"))?;
                Self::variant_reader(self.alloc)(self, pl, ty, Some(key), count)?
            }
        };
        let active = adt.variants.get(host_index(tag)).ok_or(malformed("missing residual variant"))?;
        Ok(Some(ResidualVariant { key, adt, active, tag, packed }))
    }

    fn try_field(&mut self, pl: Place, ty: PTy, tag: u32) -> R<'a, (Place, PTy)> {
        let field = self.field_ty(ty, tag, 0)?;
        let offset = self.field_offset(ty, tag, 0)?;
        Ok((self.field_place(pl, offset, false)?, field))
    }

    fn try_failure(&mut self, pl: Place, ty: PTy, expr: u32, range: blaze_typeck::Range) -> R<'a, ConstTryFailure> {
        let failure = |payload| ConstTryFailure::result_err(expr, range.start, range.end, payload);
        let PNode::Adt(key, _) = self.node(ty)? else { return Ok(failure(self.try_scalar(pl, ty)?)) };
        let Some(v) = self.try_variant(pl, ty, key)? else { return Ok(failure(ConstTryPayload::Opaque)) };
        let paired_with = |other: &str| {
            v.adt.variants.len() == 2
                && v.adt.variants.iter().any(|s| s.name == Name::of(other) && s.fields.len == 1)
        };
        if v.adt.kind == AdtKind::Enum {
            if v.active.name == Name::of("None") && v.active.fields.len == 0 {
                let option = if let Some(option) = self.world.option_adt() {
                    key == option
                } else if let (1, Some(names)) = (v.adt.variants.len(), self.world.type_names()) {
                    let mut path = scratch_vec(self.alloc);
                    collect_name(&mut path, self.alloc, |out| names.item_path(key, out))?
                        && (path.as_slice() == b"Option" || path.ends_with(b"::Option"))
                } else {
                    paired_with("Some")
                };
                if option {
                    return Ok(ConstTryFailure::option_none(expr, range.start, range.end));
                }
            }
            if v.active.name == Name::of("Err") && v.active.fields.len == 1
                && self.world.result_adt().map_or_else(|| paired_with("Ok"), |result| key == result)
            {
                if v.packed {
                    return Ok(failure(ConstTryPayload::Opaque));
                }
                let (error, error_ty) = self.try_field(pl, ty, v.tag)?;
                return Ok(failure(self.try_payload(error, error_ty)?));
            }
        }
        // The seam has only two kinds. Preserve the entire custom residual as
        // the failure payload instead of stripping a field as for Err.
        Ok(failure(self.try_variant_payload(pl, ty, v)?))
    }

    fn try_payload(&mut self, pl: Place, ty: PTy) -> R<'a, ConstTryPayload> {
        let PNode::Adt(key, _) = self.node(ty)? else { return self.try_scalar(pl, ty) };
        let Some(v) = self.try_variant(pl, ty, key)? else { return Ok(ConstTryPayload::Opaque) };
        self.try_variant_payload(pl, ty, v)
    }

    fn try_variant_payload(&mut self, pl: Place, ty: PTy, v: ResidualVariant<'_>) -> R<'a, ConstTryPayload> {
        let ResidualVariant { key, tag, active, packed, .. } = v;
        let mut number = None;
        // A packed pointer still has a tag, but no independently addressable field.
        if active.fields.len == 1 && !packed {
            let (field, ft) = self.try_field(pl, ty, tag)?;
            number = match self.try_scalar(field, ft)? {
                ConstTryPayload::Int(n) => Some(n),
                ConstTryPayload::Uint(n) => match i128::try_from(n) {
                    Ok(value) => Some(value),
                    Err(_) => None,
                },
                ConstTryPayload::Char(c) => Some(i128::from(u32::from(c))),
                ConstTryPayload::Bool(b) => Some(i128::from(b)),
                ConstTryPayload::Unit | ConstTryPayload::Str { .. } | ConstTryPayload::Variant { .. }
                | ConstTryPayload::None | ConstTryPayload::Opaque => None,
            };
        }
        let mut text = scratch_vec(self.alloc);
        if let Some(names) = self.world.type_names() {
            collect_name(&mut text, self.alloc, |out| {
                names.variant_name(key, tag, out) || names.item_path(key, out)
            })?;
        }
        let name = core::str::from_utf8(&text).map_err(|_| malformed("invalid variant name"))?;
        Ok(ConstTryPayload::from_variant(name, tag, number))
    }

    fn try_scalar(&mut self, pl: Place, ty: PTy) -> R<'a, ConstTryPayload> {
        let node = self.node(ty)?;
        if matches!(node, PNode::Tuple(l) if l.len == 0) {
            return Ok(ConstTryPayload::Unit);
        }
        if let PNode::Ref(_, inner) = node {
            if self.node(inner)? == PNode::Str {
                let v = self.load(pl, ty)?;
                let Some(bytes) = self.message_bytes(v)? else { return Ok(ConstTryPayload::Opaque) };
                let Ok(text) = core::str::from_utf8(bytes) else { return Ok(ConstTryPayload::Opaque) };
                return Ok(ConstTryPayload::from_str_trunc(text));
            }
        }
        if !matches!(node, PNode::Int(_) | PNode::Uint(_) | PNode::Bool | PNode::Char) {
            return Ok(ConstTryPayload::Opaque);
        }
        let Some(bits) = self.load(pl, ty)?.as_int() else { return Ok(ConstTryPayload::Opaque) };
        if let PNode::Int(_) = node {
            let (width, _) = int_info_for_layout(node, self.target).ok_or(malformed("invalid signed residual width"))?;
            return Ok(ConstTryPayload::Int(sext(bits, width)));
        }
        if node == PNode::Bool {
            return Ok(ConstTryPayload::Bool(bits != 0));
        }
        if node == PNode::Char {
            let c = u32::try_from(bits).map_err(malformed_integer("oversized char in residual"))?;
            return Ok(char::from_u32(c).map_or(ConstTryPayload::Opaque, ConstTryPayload::Char));
        }
        Ok(ConstTryPayload::Uint(bits))
    }

    fn message_bytes(&mut self, v: Val) -> R<'a, Option<&[u8]>> {
        let Val::Pair(pair) = v else { return Ok(None) };
        let Scalar::Int(n) = pair.second() else { return Ok(None) };
        let ptr = self.deref(v)?.ptr()?;
        self.ensure_loaded(ptr.alloc)?;
        let n = u64::try_from(n).map_err(malformed_integer("a message length wider than a word"))?;
        Ok(Some(self.work.mem.read_bytes(ptr, n)?))
    }

    fn panic_part(&mut self, v: Val, t: PTy) -> R<'a, PanicPart<'a>> {
        let node = self.node(t)?;
        Ok(match node {
            PNode::Ref(_, s) if self.node(s)? == PNode::Str => {
                let mut bytes = Vec::new_in(self.alloc);
                let Some(slice) = self.message_bytes(v)? else { return Ok(PanicPart::Other) };
                bytes.try_extend_from_slice(slice)?;
                PanicPart::Str(bytes)
            }
            PNode::Int(_) => match v.as_int() {
                Some(bits) => {
                    let (width, _) = int_info_for_layout(node, self.target).ok_or(malformed("invalid signed panic payload width"))?;
                    PanicPart::Int(sext(bits, width))
                }
                None => PanicPart::Other,
            },
            PNode::Uint(_) => match v.as_int() {
                Some(bits) => PanicPart::Uint(bits),
                None => PanicPart::Other,
            },
            PNode::Bool | PNode::Char | PNode::Float(..) | PNode::Str
             | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
             | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
             | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
             | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
             | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
             | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
             | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
             | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => PanicPart::Other,
        })
    }

    /// An intrinsic's result: `rt` the call's type, `args` its generic arguments.
    fn intrinsic<A: Allocator + Copy>(&mut self, codes: &CodeTable<A>, i: Intrinsic, args: List, rt: PTy, vals: &[(Val, PTy)]) -> R<'a, Val> {
        use blaze_build::intrinsics::simd::SimdOp;
        let (t0, t1) = {
            let list = type_list(self.ground.view(), args).ok_or(malformed("arguments past the ground table"))?;
            (list.first().copied(), list.get(1).copied())
        };
        let int = |k: usize| -> R<'a, u128> {
            match vals.get(k) {
                Some((v, _)) => match v.as_int() {
                    Some(a) => Ok(a),
                    None if matches!(v, Val::Ptr(_)) => Err(Stop::Refused(Refusal::PointerAsInt)),
                    None => Err(malformed("an intrinsic's argument that is not an integer")),
                },
                None => Err(malformed("an intrinsic's argument that is not an integer")),
            }
        };
        let info = |m: &Self, t: PTy| -> R<'a, (u32, bool)> {
            int_info_for_layout(m.node(t)?, m.target).filter(|(bits, _)| (1..=128).contains(bits))
                .ok_or(malformed("an intrinsic needs a 1..=128 bit integer"))
        };
        let s = |v: u128| Ok(Val::int(v));
        let wrapped = |a: u128, b: u128, bits: u32| {
            let (op, result) = if matches!(i, Intrinsic::WrappingAdd | Intrinsic::AddWithOverflow) {
                (BinOp::Add, a.wrapping_add(b))
            } else if matches!(i, Intrinsic::WrappingSub | Intrinsic::SubWithOverflow) {
                (BinOp::Sub, a.wrapping_sub(b))
            } else {
                (BinOp::Mul, a.wrapping_mul(b))
            };
            (op, mask(result, bits))
        };
        match i {
            Intrinsic::SizeOf | Intrinsic::AlignOf => {
                let t = t0.ok_or(malformed("`size_of` with no type"))?;
                let (size, align) = self.size_align(t)?;
                if i == Intrinsic::SizeOf {
                    s(u128::from(size))
                } else {
                    let bytes = 1u64.checked_shl(u32::from(align)).ok_or(malformed("alignment exceeds target usize"))?;
                    s(u128::from(bytes))
                }
            }
            Intrinsic::SizeOfVal | Intrinsic::AlignOfVal => {
                let t = t0.ok_or(malformed("value layout query with no type"))?;
                let &(ptr, _) = vals.first().ok_or(malformed("value layout query with no pointer"))?;
                // Slice metadata counts elements, including for zero-sized elements.
                // Neither query reads the memory behind the pointer.
                let (stride, align) = match self.node(t)? {
                    PNode::Str => (1, 0),
                    PNode::Slice(elem) => self.size_align(elem)?,
                    _ => {
                        if layout::is_unsized(self.world, self.ground, t, self.alloc)? {
                            return Err(unsupported("value layout of a trait object or unsized struct"));
                        }
                        let (size, align) = self.size_align(t)?;
                        return s(if i == Intrinsic::SizeOfVal { u128::from(size) } else { 1u128 << align });
                    }
                };
                let Val::Pair(pair) = ptr else { return Err(malformed("slice pointer without metadata")) };
                let Scalar::Int(len) = pair.second() else { return Err(malformed("non-integer slice length")) };
                if i == Intrinsic::AlignOfVal {
                    return s(1u128 << align);
                }
                let max = (1u128 << (self.layout.ptr_bytes() * 8 - 1)) - 1;
                let size = len.checked_mul(u128::from(stride)).filter(|&n| n <= max)
                    .ok_or(Stop::Refused(Refusal::Overflow { op: Arith::Mul }))?;
                s(size)
            }
            Intrinsic::VariantCount => {
                let t = t0.ok_or(malformed("`variant_count` with no type"))?;
                let n = match reflected_fields(self.ground.view().get(t).copied().ok_or(malformed("`variant_count` type"))?) {
                    ReflectedFields::Adt(key) => {
                        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                        match adt.kind {
                            blaze_typeck::AdtKind::Enum => u128::from(host_count(adt.variants.len())),
                            blaze_typeck::AdtKind::Struct | blaze_typeck::AdtKind::Union => 0,
                        }
                    }
                    ReflectedFields::Tuple(_) | ReflectedFields::Record(_) | ReflectedFields::None => 0,
                };
                s(n)
            }
            // `transmute_unchecked` is `transmute` without the compile-time size check (the
            // pinned core, library/core/src/intrinsics/mod.rs: different sizes are "Undefined
            // Behavior at runtime"): in a constant that is refused, so both take one arm.
            Intrinsic::Transmute | Intrinsic::TransmuteUnchecked => {
                let (from, to) = (t0.ok_or(malformed("`transmute` types"))?, t1.ok_or(malformed("`transmute` types"))?);
                let (fs, ts) = (self.size_align(from)?.0, self.size_align(to)?.0);
                if fs != ts {
                    return Err(Stop::Refused(Refusal::TransmuteSize { from: fs, to: ts }));
                }
                let (v, _) = *vals.first().ok_or(malformed("`transmute` with no value"))?;
                let pl = self.spill(v, from)?;
                self.validate_place(pl, to)
            }
            Intrinsic::WrappingAdd | Intrinsic::WrappingSub | Intrinsic::WrappingMul => {
                let (bits, _) = info(self, rt)?;
                s(wrapped(int(0)?, int(1)?, bits).1)
            }
            Intrinsic::AddWithOverflow | Intrinsic::SubWithOverflow | Intrinsic::MulWithOverflow => {
                let t = vals.first().ok_or(malformed("an overflow intrinsic's arguments"))?.1;
                let (bits, signed) = info(self, t)?;
                let (a, b) = (int(0)?, int(1)?);
                let (op, r) = wrapped(a, b, bits);
                let over = int_binop(op, a, b, bits, signed, (bits, signed), Plant::None).is_err();
                let bool_t = self.field_ty(rt, 0, 1)?;
                self.build_tuple(rt, &[(Val::int(r), t), (Val::Int(u64::from(over)), bool_t)])
            }
            Intrinsic::UncheckedAdd | Intrinsic::UncheckedSub | Intrinsic::UncheckedMul | Intrinsic::UncheckedShl | Intrinsic::UncheckedShr | Intrinsic::ExactDiv => {
                let t = vals.first().ok_or(malformed("an unchecked intrinsic's arguments"))?.1;
                let (bits, signed) = info(self, t)?;
                let rhs = info(self, vals.get(1).ok_or(malformed("an unchecked intrinsic's arguments"))?.1)?;
                let op = if i == Intrinsic::UncheckedAdd {
                    BinOp::Add
                } else if i == Intrinsic::UncheckedSub {
                    BinOp::Sub
                } else if i == Intrinsic::UncheckedMul {
                    BinOp::Mul
                } else if i == Intrinsic::UncheckedShl {
                    BinOp::Shl
                } else if i == Intrinsic::UncheckedShr {
                    BinOp::Shr
                } else {
                    BinOp::Div
                };
                let (a, b) = (int(0)?, int(1)?);
                if i == Intrinsic::ExactDiv && b != 0 && int_binop(BinOp::Rem, a, b, bits, signed, rhs, Plant::None).is_ok_and(|r| r != 0) {
                    return Err(Stop::Refused(Refusal::Overflow { op: Arith::Div }));
                }
                s(int_binop(op, a, b, bits, signed, rhs, Plant::None)?)
            }
            Intrinsic::SaturatingAdd | Intrinsic::SaturatingSub => {
                let (bits, signed) = info(self, rt)?;
                let (a, b) = (int(0)?, int(1)?);
                let op = if i == Intrinsic::SaturatingAdd { BinOp::Add } else { BinOp::Sub };
                s(match int_binop(op, a, b, bits, signed, (bits, signed), Plant::None) {
                    Ok(r) => r,
                    Err(_) if signed => {
                        let up = if op == BinOp::Add { sext(b, bits) > 0 } else { sext(b, bits) < 0 };
                        mask(u128::from_ne_bytes((if up { smax(bits) } else { smin(bits) }).to_ne_bytes()), bits)
                    }
                    Err(_) => {
                        if op == BinOp::Add {
                            umax(bits)
                        } else {
                            0
                        }
                    }
                })
            }
            Intrinsic::RotateLeft | Intrinsic::RotateRight => {
                let (bits, _) = info(self, rt)?;
                let (a, n) = (mask(int(0)?, bits), int(1)? % u128::from(bits));
                let n = u32::try_from(n).map_err(malformed_integer("rotation count exceeds u32"))?;
                let n = if i == Intrinsic::RotateLeft { n } else { (bits - n) % bits };
                s(if n == 0 { a } else { mask((a << n) | (a >> (bits - n)), bits) })
            }
            Intrinsic::Ctpop | Intrinsic::Ctlz | Intrinsic::CtlzNonzero | Intrinsic::Cttz | Intrinsic::CttzNonzero | Intrinsic::Bswap | Intrinsic::Bitreverse => {
                let t = vals.first().ok_or(malformed("a bit intrinsic's argument"))?.1;
                let (bits, _) = info(self, t)?;
                // Padding above the declared width must not contribute to the count.
                let a = mask(int(0)?, bits);
                // The pinned core (intrinsics/mod.rs): `ctlz_nonzero` and `cttz_nonzero` are
                // `ctlz` and `cttz` except "returns `undef` when given an `x` with value `0`":
                // undefined behaviour, which a constant refuses (rustc's const evaluator,
                // interpret/intrinsics.rs: "`{name}` called on 0"). Before (tempo t1935d, 7
                // lines): ruint's `LowerHex` constant refused "ctlz_nonzero is not evaluated yet".
                if a == 0 && matches!(i, Intrinsic::CtlzNonzero | Intrinsic::CttzNonzero) {
                    let name = if i == Intrinsic::CtlzNonzero { "ctlz_nonzero" } else { "cttz_nonzero" };
                    return Err(Stop::Refused(Refusal::NonzeroOnZero { name }));
                }
                s(if i == Intrinsic::Ctpop {
                    u128::from(a.count_ones())
                } else if matches!(i, Intrinsic::Ctlz | Intrinsic::CtlzNonzero) {
                    u128::from(a.leading_zeros() - (128 - bits))
                } else if matches!(i, Intrinsic::Cttz | Intrinsic::CttzNonzero) {
                    u128::from(a.trailing_zeros().min(bits))
                } else if i == Intrinsic::Bswap {
                    a.swap_bytes() >> (128 - bits)
                } else {
                    a.reverse_bits() >> (128 - bits)
                })
            }
            Intrinsic::Offset | Intrinsic::ArithOffset => {
                let &(pv, pt) = vals.first().ok_or(malformed("`offset` arguments"))?;
                let count = int(1)?;
                let (ctbits, csigned) = info(self, vals.get(1).ok_or(malformed("`offset` arguments"))?.1)?;
                let (PNode::Ptr(_, pointee) | PNode::Ref(_, pointee)) = self.node(pt)? else { return Err(malformed("`offset` of a value that is not a pointer")) };
                let (size, _) = self.size_align(pointee)?;
                if i == Intrinsic::ArithOffset {
                    // wrapping_offset scales an isize modulo the address space. Preserve
                    // provenance even outside the allocation so a later offset can return.
                    if !csigned || ctbits != self.target.ptr_bits() {
                        return Err(malformed("`arith_offset` needs an isize count"));
                    }
                    let delta = count.wrapping_mul(u128::from(size));
                    let advance = |base: u64| {
                        u64::try_from(mask(u128::from(base).wrapping_add(delta), ctbits))
                            .map_err(malformed_integer("a wrapping pointer offset wider than a word"))
                    };
                    return match pv {
                        Val::Ptr(p) => Ok(Val::Ptr(Pointer { offset: advance(p.offset)?, ..p })),
                        Val::Int(addr) => Ok(Val::Int(advance(addr)?)),
                        Val::Int128(_) | Val::Zst | Val::Pair(_) | Val::Mem(_) => Err(malformed("invalid thin pointer")),
                    };
                }
                // No bytes crossed, even for a dangling address or a huge ZST count.
                if size == 0 || count == 0 {
                    return match pv {
                        Val::Ptr(_) | Val::Int(_) => Ok(pv),
                        Val::Int128(_) | Val::Zst | Val::Pair(_) | Val::Mem(_) => Err(malformed("invalid thin pointer")),
                    };
                }
                let Val::Ptr(p) = pv else { return Err(Stop::Refused(Refusal::IntAsPointer)) };
                let count_signed = if csigned {
                    sext(count, ctbits)
                } else {
                    i128::try_from(count).map_err(|_| Stop::Refused(Refusal::OutOfBounds { offset: u64::MAX, size: 0, len: 0 }))?
                };
                let (len, _) = self.ensure_static_layout(p.alloc)?;
                if p.offset > len {
                    return Err(Stop::Refused(Refusal::OutOfBounds { offset: p.offset, size: 0, len }));
                }
                let Some(delta) = count_signed.checked_mul(i128::from(size)) else {
                    return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::MAX, size: 0, len }));
                };
                let max = umax(self.target.ptr_bits() - 1);
                if delta.unsigned_abs() > max {
                    return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::MAX, size: 0, len }));
                }
                let Some(off) = i128::from(p.offset).checked_add(delta) else {
                    return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::MAX, size: 0, len }));
                };
                let offset = u64::try_from(off).map_err(|_| Stop::Refused(Refusal::OutOfBounds {
                    offset: if off < 0 { 0 } else { u64::MAX }, size: 0, len,
                }))?;
                if offset > len {
                    return Err(Stop::Refused(Refusal::OutOfBounds { offset, size: 0, len }));
                }
                Ok(Val::Ptr(Pointer { alloc: p.alloc, offset }))
            }
            Intrinsic::PtrOffsetFrom | Intrinsic::PtrOffsetFromUnsigned => {
                let &(av, at) = vals.first().ok_or(malformed("`ptr_offset_from` arguments"))?;
                let &(bv, _) = vals.get(1).ok_or(malformed("`ptr_offset_from` arguments"))?;
                let (PNode::Ptr(_, pointee) | PNode::Ref(_, pointee)) = self.node(at)? else {
                    return Err(malformed("`ptr_offset_from` of a value that is not a pointer"));
                };
                let (size, _) = self.size_align(pointee)?;
                if size == 0 {
                    return Err(Stop::Refused(Refusal::DivByZero));
                }
                let (a_off, b_off) = match (av, bv) {
                    (Val::Ptr(p), Val::Ptr(q)) => {
                        if p.alloc != q.alloc {
                            return Err(Stop::Refused(Refusal::PointerCompare));
                        }
                        if p.offset != q.offset {
                            let (len, _) = self.ensure_static_layout(p.alloc)?;
                            let end = p.offset.max(q.offset);
                            if end > len {
                                return Err(Stop::Refused(Refusal::OutOfBounds { offset: end, size: 0, len }));
                            }
                        }
                        (p.offset, q.offset)
                    }
                    (Val::Int(a), Val::Int(b)) if a == b => (a, b),
                    (Val::Int(_), Val::Int(_)) => return Err(Stop::Refused(Refusal::PointerCompare)),
                    (Val::Int(_), Val::Ptr(_)) | (Val::Ptr(_), Val::Int(_))
                    | (Val::Int128(_) | Val::Zst | Val::Pair(_) | Val::Mem(_),
                       Val::Int(_) | Val::Ptr(_) | Val::Int128(_) | Val::Zst | Val::Pair(_) | Val::Mem(_))
                    | (Val::Int(_) | Val::Ptr(_), Val::Int128(_) | Val::Zst | Val::Pair(_) | Val::Mem(_)) => return Err(Stop::Refused(Refusal::PointerCompare)),
                };
                let (bits, signed) = info(self, rt)?;
                if bits != self.target.ptr_bits() || signed != (i == Intrinsic::PtrOffsetFrom) {
                    return Err(malformed("invalid pointer difference result type"));
                }
                if i128::from(a_off.abs_diff(b_off)) > smax(bits) {
                    return Err(Stop::Refused(Refusal::Overflow { op: Arith::Sub }));
                }
                if i == Intrinsic::PtrOffsetFromUnsigned {
                    let Some(diff) = a_off.checked_sub(b_off) else {
                        return Err(Stop::Refused(Refusal::Overflow { op: Arith::Sub }));
                    };
                    if diff % size != 0 {
                        return Err(Stop::Refused(Refusal::Overflow { op: Arith::Div }));
                    }
                    s(mask(u128::from(diff / size), bits))
                } else {
                    let diff = i128::from(a_off) - i128::from(b_off);
                    let sz = i128::from(size);
                    if diff % sz != 0 {
                        return Err(Stop::Refused(Refusal::Overflow { op: Arith::Div }));
                    }
                    let q = diff / sz;
                    s(mask(u128::from_ne_bytes(q.to_ne_bytes()), bits))
                }
            }
            Intrinsic::DiscriminantValue => {
                Err(malformed("`discriminant_value` not compiled to its enum's facts"))
            }
            Intrinsic::Unreachable => Err(Stop::Refused(Refusal::Unreachable)),
            Intrinsic::Assume => {
                if int(0)? == 0 {
                    return Err(Stop::Refused(Refusal::Unreachable));
                }
                Ok(Val::Zst)
            }
            Intrinsic::BlackBox | Intrinsic::Likely | Intrinsic::Unlikely => Ok(vals.first().ok_or(malformed("`black_box` or `likely` argument"))?.0),
            Intrinsic::ColdPath => Ok(Val::Zst),
            // The pinned core (intrinsics/mod.rs, `ub_checks`): "In consteval, this function
            // currently returns `true`."
            Intrinsic::UbChecks => s(1),
            // The pinned core (intrinsics/mod.rs, `overflow_checks`): "In consteval, this
            // function currently returns `true`. This is because the value of the
            // `overflow_checks` configuration can differ across crates", so a constant never
            // reads the build's setting.
            Intrinsic::OverflowChecks => s(1),
            Intrinsic::PtrMetadata => {
                let &(v, t) = vals.first().ok_or(malformed("`ptr_metadata` argument"))?;
                let v = match v {
                    Val::Mem(p) => self.load(Place::of(p), t)?,
                    Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Ptr(_) | Val::Zst => v,
                };
                match v {
                    Val::Pair(pair) => Ok(Val::scalar(pair.second())),
                    Val::Int(_) | Val::Ptr(_) => Ok(Val::Zst),
                    Val::Zst | Val::Int128(_) | Val::Mem(_) => Err(malformed("`ptr_metadata` of a value that is not a pointer")),
                }
            }
            Intrinsic::AggregateRawPtr => {
                let data = vals.first().ok_or(malformed("`aggregate_raw_ptr` arguments"))?.0;
                let meta = vals.get(1).ok_or(malformed("`aggregate_raw_ptr` arguments"))?.0;
                let d = match data {
                    Val::Int(n) => Scalar::Int(u128::from(n)),
                    Val::Ptr(p) => Scalar::Ptr(p),
                    Val::Int128(_) | Val::Pair(_) | Val::Zst | Val::Mem(_) => return Err(malformed("invalid raw pointer data word")),
                };
                match meta {
                    Val::Zst => Ok(Val::scalar(d)),
                    Val::Int(n) => Ok(Val::pair(d, Scalar::Int(u128::from(n)))),
                    Val::Ptr(p) => Ok(Val::pair(d, Scalar::Ptr(p))),
                    Val::Int128(_) | Val::Pair(_) | Val::Mem(_) => Err(malformed("invalid raw pointer metadata word")),
                }
            }
            Intrinsic::PtrGuaranteedCmp => {
                let a = vals.first().ok_or(malformed("`ptr_guaranteed_cmp` arguments"))?.0;
                let b = vals.get(1).ok_or(malformed("`ptr_guaranteed_cmp` arguments"))?.0;
                let (Some(x), Some(y)) = (a.as_scalar(), b.as_scalar()) else { return s(2) };
                s(self.guaranteed_cmp(x, y)?)
            }
            // The pinned core, library/core/src/intrinsics/mod.rs: "Returns `true` if the actual
            // type given as `T` requires drop glue": the one rule (blaze-build drop_facts.rs).
            Intrinsic::NeedsDrop => {
                let t = t0.ok_or(malformed("`needs_drop` with no type"))?;
                s(u128::from(crate::drop_ask::needs_drop(self.world, t, self.ground, self.alloc)?))
            }
            // Compiled as a call of its const fn.
            Intrinsic::ConstEvalSelect => Err(malformed("`const_eval_select` run as an intrinsic")),
            // The pinned core, library/core/src/intrinsics/mod.rs: "Gets a static string slice
            // containing the name of a type": the ground type printed by the one printer
            // (blaze-build type_name.rs), its bytes cached once per ground type per evaluation.
            Intrinsic::TypeName => {
                let t = t0.ok_or(malformed("`type_name` with no type"))?;
                self.type_name_str(t)
            }
            // blaze's `blaze_type_name_of(id)` (library/core/src/reflect.rs): "The type `id` is
            // of, as a diagnostic names it": `type_name` of the type the id stands for.
            Intrinsic::BlazeTypeNameOf => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`blaze_type_name_of` argument"))?.0)?;
                let t = self.lookup_type_id_ty(tid)?;
                self.type_name_str(t)
            }
            // The pinned core (library/core/src/intrinsics/mod.rs): `offset_of::<T>(variant,
            // field)`, "The offset of a field inside a type": the one layout's field offset.
            Intrinsic::OffsetOf => {
                let t = t0.ok_or(malformed("`offset_of` with no type"))?;
                let variant = u32::try_from(int(0)?).map_err(malformed_integer("`offset_of` variant past `u32`"))?;
                let field = u32::try_from(int(1)?).map_err(malformed_integer("`offset_of` field past `u32`"))?;
                // The field's type first: a variant or field past `T`'s is refused by name.
                self.field_ty(t, variant, field)?;
                s(u128::from(self.field_offset(t, variant, field)?))
            }
            // The pinned core, library/core/src/intrinsics/reflection.rs: "Gets the name of the
            // field represented by the `FieldRepresentingType`'s `TypeId`".
            Intrinsic::FieldRepresentingTypeName => {
                let frt = self.read_type_id(vals.first().ok_or(malformed("`field_representing_type_name` argument"))?.0)?;
                let (base, variant, field) = self.lookup_type_id_field(frt)?;
                self.field_name_str(base, variant, field)
            }
            // "Gets the name of the variant represented by the base `TypeId` and variant_idx".
            Intrinsic::TypeIdVariantName => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_variant_name` arguments"))?.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                let variant = u32::try_from(int(1)?).map_err(malformed_integer("`type_id_variant_name` variant past `u32`"))?;
                self.variant_name_str(ty, variant)
            }
            // "Given a `TypeId` that represents a function pointer returns an
            // [`core::mem::type_info::FnPtr`]. When called on something else this returns `None`."
            Intrinsic::TypeIdFunctionPtr => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_function_ptr` argument"))?.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                let PNode::FnPtr(sig, header) = self.node(ty)? else {
                    return self.build_option_val(rt, None);
                };
                let (_, some_v) = self.option_variants(rt)?;
                let fn_ptr_ty = self.field_ty(rt, some_v, 0)?;
                let fn_ptr = self.build_fn_ptr(fn_ptr_ty, sig, header)?;
                self.build_option_val(rt, Some(fn_ptr))
            }
            // The pinned core, library/core/src/intrinsics/reflection.rs: "Gets an identifier which
            // is globally unique to the specified type". The one function the builder calls too
            // (blaze-build instance.rs `type_id_hash`), its 128 bits laid out as `TypeId`'s two
            // `data` words, little-endian, so `TypeId::as_u128` reads them back whole.
            Intrinsic::TypeId => {
                let t = t0.ok_or(malformed("`type_id` with no type"))?;
                let bits = self.record_type_id(t)?;
                self.write_type_id(bits, rt)
            }
            Intrinsic::TypeIdTypeOf => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_type_of` argument"))?.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                self.build_type_info(ty, rt)
            }
            Intrinsic::TypeIdVariants => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_variants` argument"))?.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                let n: usize = match reflected_fields(self.node(ty)?) {
                    ReflectedFields::Adt(k) => {
                        let adt = self
                            .world
                            .adt(k)
                            .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: k }))?;
                        match adt.kind {
                            AdtKind::Enum => adt.variants.len(),
                            AdtKind::Struct | AdtKind::Union => 1,
                        }
                    }
                    ReflectedFields::Tuple(_) | ReflectedFields::Record(_) => 1,
                    ReflectedFields::None => 0,
                };
                s(u128::from(host_count(n)))
            }
            Intrinsic::TypeIdFields => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_fields` arguments"))?.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                let v_ix = usize::try_from(int(1)?).map_err(malformed_integer("`type_id_fields` variant index overflow"))?;
                let n: u32 = match reflected_fields(self.node(ty)?) {
                    ReflectedFields::Adt(k) => {
                        let adt = self
                            .world
                            .adt(k)
                            .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: k }))?;
                        let v = adt.variants.get(v_ix).ok_or(Stop::Refused(Refusal::OutOfBounds {
                            offset: u64::try_from(v_ix).unwrap_or(u64::MAX),
                            size: 1,
                            len: u64::try_from(adt.variants.len()).unwrap_or(u64::MAX),
                        }))?;
                        v.fields.len
                    }
                    ReflectedFields::Tuple(l) | ReflectedFields::Record(l) => {
                        if v_ix != 0 {
                            return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::try_from(v_ix).unwrap_or(u64::MAX), size: 1, len: 1 }));
                        }
                        l.len
                    }
                    ReflectedFields::None => {
                        if v_ix != 0 {
                            return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::try_from(v_ix).unwrap_or(u64::MAX), size: 1, len: 1 }));
                        }
                        0
                    }
                };
                s(u128::from(n))
            }
            Intrinsic::TypeIdFieldRepresentingType => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_field_representing_type` arguments"))?.0)?;
                let base = self.lookup_type_id_ty(tid)?;
                let variant = u32::try_from(int(1)?).map_err(malformed_integer("`type_id_field_representing_type` variant overflow"))?;
                let field = u32::try_from(int(2)?).map_err(malformed_integer("`type_id_field_representing_type` field overflow"))?;
                let field_count = match reflected_fields(self.node(base)?) {
                    ReflectedFields::Adt(k) => {
                        let adt = self
                            .world
                            .adt(k)
                            .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: k }))?;
                        let v_ix = host_index(variant);
                        let v = adt.variants.get(v_ix).ok_or(Stop::Refused(Refusal::OutOfBounds {
                            offset: u64::from(variant),
                            size: 1,
                            len: u64::try_from(adt.variants.len()).unwrap_or(u64::MAX),
                        }))?;
                        v.fields.len
                    }
                    ReflectedFields::Tuple(l) | ReflectedFields::Record(l) => {
                        if variant != 0 {
                            return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::from(variant), size: 1, len: 1 }));
                        }
                        l.len
                    }
                    ReflectedFields::None => return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::from(field), size: 1, len: 0 })),
                };
                if field >= field_count {
                    return Err(Stop::Refused(Refusal::OutOfBounds {
                        offset: u64::from(field),
                        size: 1,
                        len: u64::from(field_count),
                    }));
                }
                let frt_bits = frt_hash(tid, variant, field);
                self.work.type_ids.try_reserve(1)?;
                self.work.type_ids.entry(frt_bits).or_insert(TypeIdTarget::Field { base, variant, field });
                self.write_type_id(frt_bits, rt)
            }
            Intrinsic::FieldRepresentingTypeActualTypeId => {
                let frt = self.read_type_id(vals.first().ok_or(malformed("`field_representing_type_actual_type_id` argument"))?.0)?;
                let (base, variant, field) = self.lookup_type_id_field(frt)?;
                let ft = self.field_ty(base, variant, field)?;
                let bits = self.record_type_id(ft)?;
                self.write_type_id(bits, rt)
            }
            Intrinsic::FieldRepresentingTypeOffset => {
                let frt = self.read_type_id(vals.first().ok_or(malformed("`field_representing_type_offset` argument"))?.0)?;
                let (base, variant, field) = self.lookup_type_id_field(frt)?;
                let off = self.field_offset(base, variant, field)?;
                s(u128::from(off))
            }
            Intrinsic::TypeIdIsSigned => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_is_signed` argument"))?.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                s(u128::from(matches!(self.node(ty)?, PNode::Int(_))))
            }
            Intrinsic::TypeIdArrayLen | Intrinsic::TypeIdElementTy | Intrinsic::TypeIdPointsTo => {
                let arg = vals.first().ok_or(malformed("missing type ID for an element, length or pointee query"))?;
                let tid = self.read_type_id(arg.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                let (len, elem, pointee) = match self.node(ty)? {
                    PNode::Array(e, n) => (Some(n), Some(e), None),
                    PNode::Slice(e) => (None, Some(e), None),
                    PNode::Ref(_, p) | PNode::Ptr(_, p) => (None, None, Some(p)),
                    PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                    | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..)
                    | PNode::Union(..) | PNode::OutRef(..) | PNode::Pat(..) | PNode::Adt(..)
                    | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                    | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                    | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                    | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                    | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                    | PNode::ExAuto(..) | PNode::Foreign(..) => (None, None, None),
                };
                if i == Intrinsic::TypeIdArrayLen {
                    s(match len {
                        Some(n) => u128::from(self.len(n)?),
                        None => 0,
                    })
                } else {
                    self.build_option_type_id(rt, if i == Intrinsic::TypeIdElementTy { elem } else { pointee })
                }
            }
            Intrinsic::TypeIdSizeOf => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_size_of` argument"))?.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                if layout::is_unsized(self.world, self.ground, ty, self.alloc)? {
                    self.build_option_val(rt, None)
                } else {
                    let (sz, _) = self.size_align(ty)?;
                    self.build_option_val(rt, Some(Val::Int(sz)))
                }
            }
            Intrinsic::TypeIdPointsMutably => {
                let tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_points_mutably` argument"))?.0)?;
                let ty = self.lookup_type_id_ty(tid)?;
                s(u128::from(matches!(self.node(ty)?, PNode::Ref(Mutbl::Mut, _) | PNode::Ptr(Mutbl::Mut, _))))
            }
            Intrinsic::TypeIdVtable => {
                let concrete_tid = self.read_type_id(vals.first().ok_or(malformed("`type_id_vtable` concrete argument"))?.0)?;
                let trait_tid = self.read_type_id(vals.get(1).ok_or(malformed("`type_id_vtable` trait argument"))?.0)?;
                let concrete = self.lookup_type_id_ty(concrete_tid)?;
                let trait_ty = self.lookup_type_id_ty(trait_tid)?;
                if !matches!(self.node(trait_ty)?, PNode::Dynamic(_)) {
                    return self.build_option_val(rt, None);
                }
                // Reflection lacks a checked coercion. Ask the world for every
                // bound before registering the target object's metadata.
                let Some((_, _, predicates)) = self.object_principal(trait_ty)? else {
                    return self.build_option_val(rt, None);
                };
                let failed = |e| {
                    if let blaze_build::BuildError::MissingRecord { item } = e {
                        Stop::Refused(Refusal::Missing { what: "trait impls", item })
                    } else if let blaze_build::BuildError::Projection { trait_, name } = e {
                        Stop::Refused(Refusal::Projection { trait_, name })
                    } else if let blaze_build::BuildError::OpaqueOwnerUnchecked { owner, .. } = e {
                        Stop::Refused(Refusal::Missing { what: "opaque defining body", item: owner })
                    } else if let blaze_build::BuildError::ClosureOwnerUnchecked { owner, .. } = e {
                        Stop::Refused(Refusal::Missing { what: "closure facts", item: owner })
                    } else if let blaze_build::BuildError::CoroutineOwnerUnchecked { owner, .. } = e {
                        Stop::Refused(Refusal::Missing { what: "coroutine facts", item: owner })
                    } else if let blaze_build::BuildError::Malformed { what } = e {
                        malformed(what)
                    } else {
                        unsupported("selecting a trait impl in `type_id_vtable`")
                    }
                };
                self.charge_steps(u64::from(predicates.len))?;
                let mut bounds = scratch_vec(self.alloc);
                with alloc = self.alloc { bounds.try_extend_from_slice(type_list(self.ground.view(), predicates).ok_or(malformed("a trait object's predicates past the ground table"))?)?; }
                for &bound in bounds.iter() {
                    let node = self.node(bound)?;
                    if let PNode::ExProj { trait_, name, args, term } = node {
                        self.charge_steps(u64::from(args.len) + 1)?;
                        let mut full = scratch_vec(self.alloc);
                        with alloc = self.alloc { full.try_push(concrete)?; }
                        with alloc = self.alloc { full.try_extend_from_slice(type_list(self.ground.view(), args).ok_or(malformed("a projection's arguments past the ground table"))?)?; }
                        // Ground the alias through the same fixed-point normalizer
                        // as a field type. One solver step may leave nested aliases.
                        let len = u32::from_usize(full.len()).ok_or(malformed("too many projection arguments"))?;
                        let mut nodes = scratch_vec(self.alloc);
                        let mut params = scratch_vec(self.alloc);
                        for i in 0..len {
                            with alloc = self.alloc { nodes.try_push(PNode::Param(i))?; }
                            with alloc = self.alloc { params.try_push(PTy(i))?; }
                        }
                        with alloc = self.alloc { nodes.try_push(PNode::Alias { trait_, name, args: List { start: 0, len } })?; }
                        let alias = PTys::flat(&nodes, &params);
                        let ty = blaze_build::ground(alias, PTy(len), &full, self.ground, self.alloc, self.world).map_err(failed)?;
                        if ty != term {
                            // An irreducible alias anywhere in the answer makes
                            // inequality unknown. Only ground trees have type IDs.
                            blaze_build::instance::type_id_hash(ty, self.ground.view(), self.alloc)
                                .map_err(|error| {
                                    if let blaze_build::BuildError::Malformed { .. } = error {
                                        Stop::Refused(Refusal::Projection { trait_, name })
                                    } else {
                                        key_failure(error)
                                    }
                                })?;
                            return self.build_option_val(rt, None);
                        }
                    } else {
                        let (item, args) = if let PNode::ExTrait(item, args) = node {
                            (item, args)
                        } else if let PNode::ExAuto(item) = node {
                            (item, List::EMPTY)
                        } else {
                            return Err(malformed("an invalid predicate in `type_id_vtable`"));
                        };
                        let Some(res) = self.world.implements_trait(concrete, item, args, self.ground) else {
                            return Err(Stop::Refused(Refusal::Missing { what: "`type_id_vtable` trait check", item }));
                        };
                        if !res.map_err(failed)? {
                            // Written impl selection cannot disprove structural auto traits.
                            if matches!(node, PNode::ExAuto(_)) {
                                return Err(unsupported("auto-trait bounds in `type_id_vtable`"));
                            }
                            return self.build_option_val(rt, None);
                        }
                    }
                }
                let named = self.const_vtable(concrete, trait_ty)?;
                let vt = self.vtable_ptr(named)?;
                let (_, some_v) = self.option_variants(rt)?;
                let ft = self.field_ty(rt, some_v, 0)?;
                let ft_info = self.tyinfo(ft)?;
                let inner = self.temp_i(ft_info)?;
                self.work.mem.write(inner.at(0), self.target.ptr_bytes.bytes_u64(), Scalar::Ptr(vt))?;
                let meta = self.load_i(Place::of(inner), ft_info)?;
                self.build_option_val(rt, Some(meta))
            }
            Intrinsic::AssertInhabited | Intrinsic::AssertZeroValid | Intrinsic::AssertMemUninitializedValid => {
                let t = t0.ok_or(malformed("validity assertion type argument"))?;
                let check = blaze_build::intrinsics::validity::Check::of(i).ok_or(malformed("validity assertion"))?;
                let ok = self.permits(check, t)?;
                if !ok {
                    let (pre, post) = check.message();
                    let mut text = Vec::new_in(self.alloc);
                    text.try_extend_from_slice(pre.as_bytes())?;
                    text.try_extend_from_slice(post.as_bytes())?;
                    let mut parts = Vec::new_in(self.alloc);
                    parts.try_push(PanicPart::Str(text))?;
                    return Err(Stop::Refused(Refusal::Panic { parts }));
                }
                Ok(Val::Zst)
            }
            // blaze's `blaze_int_cast::<S, D>(x)` (library/core/src/intrinsics/mod.rs): "`x as D`
            // between two integer types of any width ... it truncates to `D`'s width, or extends
            // by `S`'s sign": the one rule (blaze-build intrinsics.rs `int_cast_bits`).
            Intrinsic::BlazeIntCast => {
                let (from, to) = (t0.ok_or(malformed("`blaze_int_cast` types"))?, t1.ok_or(malformed("`blaze_int_cast` types"))?);
                let ((fb, fs), (tb, _)) = (info(self, from)?, info(self, to)?);
                s(blaze_build::intrinsics::int_cast_bits(int(0)?, fb, fs, tb))
            }
            // blaze's structural reflection intrinsics: the one rule in blaze-build intrinsics.rs
            // (`field_count`, `records_disjoint`, `record_schema_id`).
            Intrinsic::BlazeFieldCount => {
                let t = t0.ok_or(malformed("`blaze_field_count` with no type"))?;
                let count = blaze_build::intrinsics::field_count(t, self.ground.view(), self.world).map_err(|e| match e {
                    blaze_build::intrinsics::FieldCountError::MissingType => malformed("`blaze_field_count` of a type not in the ground table"),
                    blaze_build::intrinsics::FieldCountError::NoAdt(item) => Stop::Refused(Refusal::Missing { what: "ADT definition", item }),
                })?;
                s(u128::from(count))
            }
            Intrinsic::BlazeRecordsDisjoint => {
                let (a, b) = (t0.ok_or(malformed("`blaze_records_disjoint` types"))?, t1.ok_or(malformed("`blaze_records_disjoint` types"))?);
                let disjoint = blaze_build::intrinsics::records_disjoint(a, b, self.ground.view()).map_err(|e| match e {
                    blaze_build::intrinsics::DisjointError::MissingType => malformed("`blaze_records_disjoint` of a type not in the ground table"),
                    blaze_build::intrinsics::DisjointError::MissingRecordNames => malformed("`blaze_records_disjoint` of a record without registered schema field names"),
                })?;
                s(u128::from(disjoint))
            }
            Intrinsic::BlazeRecordSchemaId => {
                let t = t0.ok_or(malformed("`blaze_record_schema_id` with no type"))?;
                let id = blaze_build::intrinsics::record_schema_id(t, self.ground.view())
                    .ok_or(malformed("`blaze_record_schema_id` of a type not in the ground table"))?;
                s(u128::from(id))
            }
            Intrinsic::BlazeIsEnum => {
                let t = t0.ok_or(malformed("`blaze_is_enum` with no type"))?;
                let yes = blaze_build::intrinsics::is_enum(t, self.ground.view(), self.world).map_err(|e| match e {
                    blaze_build::intrinsics::FieldCountError::MissingType => malformed("`blaze_is_enum` of a type not in the ground table"),
                    blaze_build::intrinsics::FieldCountError::NoAdt(item) => Stop::Refused(Refusal::Missing { what: "ADT definition", item }),
                })?;
                s(u128::from(yes))
            }
            Intrinsic::BlazeIsUnitEnum => {
                let t = t0.ok_or(malformed("`blaze_is_unit_enum` with no type"))?;
                let yes = blaze_build::intrinsics::is_unit_enum(t, self.ground.view(), self.world).map_err(|e| match e {
                    blaze_build::intrinsics::FieldCountError::MissingType => malformed("`blaze_is_unit_enum` of a type not in the ground table"),
                    blaze_build::intrinsics::FieldCountError::NoAdt(item) => Stop::Refused(Refusal::Missing { what: "ADT definition", item }),
                })?;
                s(u128::from(yes))
            }
            Intrinsic::BlazeVariantCount => {
                let t = t0.ok_or(malformed("`blaze_variant_count` with no type"))?;
                let count = blaze_build::intrinsics::variant_count(t, self.ground.view(), self.world).map_err(|e| match e {
                    blaze_build::intrinsics::FieldCountError::MissingType => malformed("`blaze_variant_count` of a type not in the ground table"),
                    blaze_build::intrinsics::FieldCountError::NoAdt(item) => Stop::Refused(Refusal::Missing { what: "ADT definition", item }),
                })?;
                s(u128::from(count))
            }
            Intrinsic::BlazeVariantName => {
                let t = t0.ok_or(malformed("`blaze_variant_name` with no type"))?;
                let raw_idx = int(0)?;
                let mut text = scratch_vec(self.alloc);
                if let Some(PNode::Adt(adt_key, _)) = self.ground.view().get(t).copied() {
                    if let Ok(v_idx) = u32::try_from(raw_idx) {
                        let adt = self
                            .world
                            .adt(adt_key)
                            .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: adt_key }))?;
                        if adt.kind == blaze_typeck::AdtKind::Enum && host_index(v_idx) < adt.variants.len() {
                            let names = self
                                .world
                                .type_names()
                                .ok_or(unsupported("`blaze_variant_name` in a world that names no items (`ConstWorld::type_names`)"))?;
                            if !collect_name(&mut text, self.alloc, |out| names.variant_name(adt_key, v_idx, out))? {
                                return Err(Stop::Refused(Refusal::Missing { what: "variant name", item: adt_key }));
                            }
                        }
                    }
                }
                self.static_str(&text)
            }
            Intrinsic::BlazeFieldName => {
                let t = t0.ok_or(malformed("`blaze_field_name` with no type"))?;
                let raw_variant = int(0)?;
                let raw_field = int(1)?;
                self.intrinsic_blaze_field_name(t, raw_variant, raw_field)
            }
            Intrinsic::BlazeTypeSchemaHash => {
                let t = t0.ok_or(malformed("`blaze_type_schema_hash` with no type"))?;
                let digest = self.type_schema_hash(t)?;
                self.write_bytes32(digest, rt)
            }
            Intrinsic::BlazeCodeId | Intrinsic::BlazeFnCodeHash => {
                let f = t0.ok_or(malformed("code reflection with no type"))?;
                let (mut owner, ordinal, mut args) = code_hash::callable(self.ground.view(), f)
                    .map_err(|error| unsupported(error.what()))?;
                if ordinal.is_none() {
                    (owner, args) = self.resolve(owner, args)?;
                }
                if self.work.active.is_empty() {
                    self.charge_steps(host_count(self.work.frames.len()))?;
                    for frame in self.work.frames.iter() {
                        let index = host_index(frame.code);
                        let item = codes.list.get(index).ok_or(malformed("missing active code"))?.item;
                        self.work.active.try_reserve(1)?;
                        let count = self.work.active.entry(item).or_insert(0);
                        *count = count.checked_add(1).ok_or(malformed("active frame count overflow"))?;
                    }
                }
                if self.work.active.contains_key(&owner) {
                    return Err(unsupported("code reflection requested the identity of an active constant"));
                }
                let dependencies = reflected_arguments(args, self.ground.view(), self.alloc)?;
                let code = self.world.transitive_code_id(owner, &dependencies)
                    .map_err(|error| unsupported(error.what()))?;
                let digest = reflected_instance(code, ordinal, args, self.ground.view(), self.alloc)?;
                self.read_add(code)?;
                let hash = if i == Intrinsic::BlazeFnCodeHash {
                    self.fn_code_hash(f, owner, ordinal, args, digest)?
                } else {
                    digest
                };
                self.write_bytes32(hash, rt)
            }
            // `raw_eq::<T>(a, b)` ("Determines whether the raw bytes of the two values are
            // equal") and `compare_bytes(left, right, bytes)` ("Lexicographically compare ... as
            // unsigned bytes"): one bounds, init and provenance check per slice, then direct
            // slice comparison with zero heap allocations.
            Intrinsic::RawEq | Intrinsic::CompareBytes => {
                let (a, b) = (vals.first().ok_or(malformed("a byte comparison's arguments"))?.0, vals.get(1).ok_or(malformed("a byte comparison's arguments"))?.0);
                let (n, align) = if i == Intrinsic::RawEq {
                    self.size_align(t0.ok_or(malformed("`raw_eq` with no type"))?)?
                } else {
                    (u64::try_from(int(2)?).map_err(malformed_integer("a `usize` past 64 bits"))?, 0)
                };
                let (left, right) = (self.deref(a)?, self.deref(b)?);
                self.typed_access(left, n, align)?;
                self.typed_access(right, n, align)?;
                if n == 0 {
                    return s(u128::from(i == Intrinsic::RawEq));
                }
                let (pa, pb) = (left.ptr()?, right.ptr()?);
                let left = self.work.mem.read_bytes(pa, n)?;
                let right = self.work.mem.read_bytes(pb, n)?;
                let order = blaze_build::intrinsics::byte_order(left, right);
                if i == Intrinsic::RawEq { s(u128::from(order == 0)) } else { s(u128::from(u32::from_le_bytes(order.to_le_bytes()))) }
            }
            // The pinned core (library/core/src/intrinsics/mod.rs): `read_via_copy::<T>(ptr)` is
            // the implementation detail of `core::ptr::read`, a bitwise copy of `*ptr` of type
            // `T`. A zero-sized read through a non-null, aligned integer pointer (e.g.
            // `NonNull::dangling()`) succeeds without touching memory; null or unaligned integer
            // pointers, dangling allocations, out-of-bounds, uninit scalars, and invalid scalar
            // values are refused.
            Intrinsic::ReadViaCopy => {
                let t = t0.ok_or(malformed("`read_via_copy` with no type"))?;
                let (v, _) = *vals.first().ok_or(malformed("`read_via_copy` with no pointer"))?;
                let pl = self.deref(v)?;
                let info = self.tyinfo(t)?;
                self.typed_access(pl, info.size, info.align)?;
                self.checked_typed_load(pl, info)
            }
            // The pinned core (library/core/src/intrinsics/mod.rs): `write_via_move::<T>(ptr, val)`
            // is the implementation detail of `core::ptr::write` (and `core::mem::replace`).
            Intrinsic::WriteViaMove => {
                let t = t0.ok_or(malformed("`write_via_move` with no type"))?;
                let (dst, _) = *vals.first().ok_or(malformed("`write_via_move` with no pointer"))?;
                let (val, _) = *vals.get(1).ok_or(malformed("`write_via_move` with no value"))?;
                let pl = self.deref(dst)?;
                let info = self.tyinfo(t)?;
                self.typed_access(pl, info.size, info.align)?;
                self.store_i(pl, info, val)?;
                Ok(Val::Zst)
            }
            Intrinsic::WriteBytes => {
                let t = t0.ok_or(malformed("`write_bytes` with no type"))?;
                let (dst, _) = *vals.first().ok_or(malformed("`write_bytes` arguments"))?;
                let byte = u8::try_from(int(1)?).map_err(malformed_integer("write_bytes fill value exceeds u8"))?;
                let count = u64::try_from(int(2)?).map_err(malformed_integer("`write_bytes` count past 64 bits"))?;
                let (size, align_log2) = self.size_align(t)?;
                let total = size.checked_mul(count).ok_or(Stop::Refused(Refusal::OutOfBounds {
                    offset: u64::MAX,
                    size,
                    len: 0,
                }))?;
                let pl = self.deref(dst)?;
                self.typed_access(pl, total, align_log2)?;
                if total == 0 {
                    return Ok(Val::Zst);
                }
                let p = self.writable_ptr(pl, total)?;
                self.work.mem.memset(p, total, byte)?;
                Ok(Val::Zst)
            }
            Intrinsic::CopyNonoverlapping | Intrinsic::Copy => {
                let t = t0.ok_or(malformed("`copy` / `copy_nonoverlapping` with no type"))?;
                let (src, _) = *vals.first().ok_or(malformed("`copy` arguments"))?;
                let (dst, _) = *vals.get(1).ok_or(malformed("`copy` arguments"))?;
                let count = u64::try_from(int(2)?).map_err(malformed_integer("`copy` count past 64 bits"))?;
                let (size, align_log2) = self.size_align(t)?;
                let total = size.checked_mul(count).ok_or(Stop::Refused(Refusal::OutOfBounds {
                    offset: u64::MAX,
                    size,
                    len: 0,
                }))?;
                let ps_pl = self.deref(src)?;
                let pd_pl = self.deref(dst)?;
                self.typed_access(ps_pl, total, align_log2)?;
                self.typed_access(pd_pl, total, align_log2)?;
                if total == 0 {
                    return Ok(Val::Zst);
                }
                let ps = ps_pl.ptr()?;
                let pd = self.writable_ptr(pd_pl, total)?;
                if i == Intrinsic::CopyNonoverlapping
                    && ps.alloc == pd.alloc
                    && ps.offset.abs_diff(pd.offset) < total
                {
                    return Err(Stop::Refused(Refusal::Unreachable));
                }
                self.work.mem.copy(ps, pd, total)?;
                Ok(Val::Zst)
            }
            // `simd_splat::<T, U>(value: U) -> T` (the pinned core, intrinsics/simd.rs): every
            // lane of the vector `T` is `value` (`Simd::splat`, `Simd::ZERO`).
            Intrinsic::Simd(SimdOp::Splat) => {
                let &(v, et) = vals.first().ok_or(malformed("`simd_splat` with no value"))?;
                let lane = self.tyinfo(et)?;
                let info = self.tyinfo(rt)?;
                if lane.size == 0 || info.size % lane.size != 0 {
                    return Err(malformed("a `simd_splat` vector that is not a whole number of lanes"));
                }
                let lanes = info.size / lane.size;
                self.charge_steps(lanes)?;
                let p = self.temp_i(info)?;
                for k in 0..lanes {
                    // k * lane.size < info.size, and the fresh allocation starts at zero.
                    self.store_i(Place::of(p.at(k * lane.size)), lane, v)?;
                }
                self.load_i(Place::of(p), info)
            }
            // A row of the table the evaluator does not compute: refused by its name.
            Intrinsic::SizeOfVal | Intrinsic::AlignOfVal | Intrinsic::Forget
            | Intrinsic::VolatileCopyMemory | Intrinsic::VolatileCopyNonoverlappingMemory
            | Intrinsic::VolatileSetMemory | Intrinsic::WriteBoxViaMove
            | Intrinsic::VolatileLoad | Intrinsic::VolatileStore
            | Intrinsic::UnalignedVolatileLoad | Intrinsic::UnalignedVolatileStore
            | Intrinsic::UncheckedDiv | Intrinsic::UncheckedRem
            | Intrinsic::AllocShimMarker | Intrinsic::AbortImmediate
            | Intrinsic::AtomicLoad | Intrinsic::AtomicStore | Intrinsic::AtomicXchg
            | Intrinsic::AtomicXadd | Intrinsic::AtomicXsub | Intrinsic::AtomicAnd
            | Intrinsic::AtomicNand | Intrinsic::AtomicOr | Intrinsic::AtomicXor
            | Intrinsic::AtomicMax | Intrinsic::AtomicMin | Intrinsic::AtomicUmax
            | Intrinsic::AtomicUmin | Intrinsic::AtomicCxchg | Intrinsic::AtomicCxchgWeak
            | Intrinsic::AtomicFence | Intrinsic::AtomicSingleThreadFence
            | Intrinsic::CallerLocation | Intrinsic::CatchUnwind | Intrinsic::ThreeWayCompare
            | Intrinsic::SliceGetUnchecked | Intrinsic::FloatToIntUnchecked
            | Intrinsic::PtrMask | Intrinsic::VaArg
            | Intrinsic::Simd(
                SimdOp::Add | SimdOp::Sub | SimdOp::Mul | SimdOp::Neg | SimdOp::And
                | SimdOp::Or | SimdOp::Xor | SimdOp::Eq | SimdOp::Ne | SimdOp::Lt
                | SimdOp::Le | SimdOp::Gt | SimdOp::Ge | SimdOp::Extract | SimdOp::Insert
                | SimdOp::Select | SimdOp::SelectBitmask | SimdOp::Div | SimdOp::Rem
                | SimdOp::Shl | SimdOp::Shr | SimdOp::Cast | SimdOp::As | SimdOp::Fabs
                | SimdOp::Fsqrt | SimdOp::Floor | SimdOp::Ceil | SimdOp::Round
                | SimdOp::RoundTiesEven | SimdOp::Trunc | SimdOp::Fma | SimdOp::RelaxedFma
                | SimdOp::MinimumNumberNsz | SimdOp::MaximumNumberNsz | SimdOp::Bswap
                | SimdOp::Bitreverse | SimdOp::Ctlz | SimdOp::Ctpop | SimdOp::Cttz
                | SimdOp::SaturatingAdd | SimdOp::SaturatingSub | SimdOp::Shuffle
                | SimdOp::ReduceAddOrdered | SimdOp::ReduceAddUnordered
                | SimdOp::ReduceMulOrdered | SimdOp::ReduceMulUnordered
                | SimdOp::ReduceAll | SimdOp::ReduceAny | SimdOp::ReduceMax
                | SimdOp::ReduceMin | SimdOp::ReduceAnd | SimdOp::ReduceOr
                | SimdOp::ReduceXor | SimdOp::Bitmask | SimdOp::MaskedLoad
                | SimdOp::MaskedStore | SimdOp::Gather | SimdOp::Scatter
            ) => Err(unsupported(i.entry().name)),
        }
    }

    fn record_type_id(&mut self, t: PTy) -> R<'a, u128> {
        use blaze_build::BuildError;
        let bits = blaze_build::instance::type_id_hash(t, self.ground.view(), self.alloc)
            .map_err(|error| {
                // The instance hasher identifies non-ground nodes only by this diagnostic.
                if let BuildError::Malformed { what: "a type with no ground form in an instance's arguments" } = error {
                    unsupported("`type_id` of a type that is not ground (an alias, parameter or inference variable left)")
                } else {
                    key_failure(error)
                }
            })?;
        self.work.type_ids.try_reserve(1)?;
        self.work.type_ids.entry(bits).or_insert(TypeIdTarget::Ty(t));
        Ok(bits)
    }

    fn write_type_id(&mut self, bits: u128, rt: PTy) -> R<'a, Val> {
        let info = self.tyinfo(rt)?;
        if info.repr != Repr::Mem(16) {
            return Err(malformed("a `type_id` result that is not `TypeId`'s 16 bytes"));
        }
        let p = self.temp_i(info)?;
        self.work.mem.write(p, 8, Scalar::Int(bits & u128::from(u64::MAX)))?;
        self.work.mem.write(p.at(8), 8, Scalar::Int(bits >> 64))?;
        Ok(Val::Mem(p))
    }

    fn write_bytes32(&mut self, bytes: [u8; 32], rt: PTy) -> R<'a, Val> {
        let info = self.tyinfo(rt)?;
        if info.repr != Repr::Mem(32) {
            return Err(malformed("a 32-byte digest intrinsic result that is not `[u8; 32]`"));
        }
        let p = self.temp_i(info)?;
        self.work.mem.fill(p.alloc, &bytes, &[])?;
        Ok(Val::Mem(p))
    }

    fn intrinsic_blaze_field_name(&mut self, t: PTy, raw_variant: u128, raw_field: u128) -> R<'a, Val> {
        let mut text = scratch_vec(self.alloc);
        if let (Ok(v_idx), Ok(f_idx)) = (u32::try_from(raw_variant), u32::try_from(raw_field)) {
            match self.ground.view().get(t).copied().map(reflected_fields) {
                Some(ReflectedFields::Adt(adt_key)) => {
                    self.read_add(self.world.code_id(adt_key))?;
                    let adt = self
                        .world
                        .adt(adt_key)
                        .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: adt_key }))?;
                    if let Some(v) = adt.variants.get(host_index(v_idx)).filter(|v| f_idx < v.fields.len) {
                        if v.ctor == blaze_typeck::CtorKind::Tuple {
                            push_decimal_u32(&mut text, self.alloc, f_idx)?;
                        } else {
                            let names = self
                                .world
                                .type_names()
                                .ok_or(unsupported("`blaze_field_name` in a world that names no items (`ConstWorld::type_names`)"))?;
                            if !collect_name(&mut text, self.alloc, |out| names.field_name(adt_key, v_idx, f_idx, out))? {
                                return Err(Stop::Refused(Refusal::Missing { what: "field name", item: adt_key }));
                            }
                        }
                    }
                }
                Some(ReflectedFields::Tuple(l)) => {
                    if v_idx == 0 && f_idx < l.len {
                        push_decimal_u32(&mut text, self.alloc, f_idx)?;
                    }
                }
                None | Some(ReflectedFields::Record(_) | ReflectedFields::None) => {}
            }
        }
        self.static_str(&text)
    }

    /// Ground the resolved declaration in the evaluator's table before asking for layouts.
    /// A closure's type describes its captures, but cannot identify their runtime values.
    fn fn_code_hash(
        &mut self,
        root: PTy,
        owner: ItemKey,
        ordinal: Option<u32>,
        args: List,
        body_hash: [u8; 32],
    ) -> R<'a, [u8; 32]> {
        let world = self.world;
        let (types, params, output, captures) = match ordinal {
            None => {
                let sig = world.code_signature(owner).ok_or(Stop::Refused(Refusal::Missing {
                    what: "function signature with a body for blaze_fn_code_hash", item: owner,
                }))?;
                if sig.parent_count.checked_add(sig.own_count) != Some(args.len) {
                    return Err(malformed("function code hash argument count differs from signature"));
                }
                let captures: &[PTy] = &[];
                (sig.types, sig.inputs, sig.output, captures)
            }
            Some(index) => {
                let closure = world.closure(owner, index).ok_or(Stop::Refused(Refusal::Missing {
                    what: "closure facts", item: owner,
                }))?;
                let Some(PNode::FnPtr(sig, _)) = closure.types.get(closure.sig).copied() else {
                    return Err(malformed("closure signature is not a function pointer"));
                };
                let Some(PNode::Tuple(env)) = closure.types.get(closure.env).copied() else {
                    return Err(malformed("closure environment is not a tuple"));
                };
                let (&output, params) = type_list(closure.types, sig).and_then(|s| s.split_last())
                    .ok_or(malformed("closure signature missing its output"))?;
                let captures = type_list(closure.types, env).ok_or(malformed("invalid closure environment"))?;
                (closure.types, params, output, captures)
            }
        };
        let limit = blaze_build::schema_hash::MAX_TY_WALK;
        if params.len().saturating_add(captures.len()) >= limit {
            return Err(unsupported("function schema exceeds MAX_TY_WALK"));
        }
        let size_bytes = self.size_align(root)?.0;
        let alloc = self.alloc;
        with alloc = alloc {
            // Interning a grounded type can move the list storage.
            let substitutions = cap::Vec::try_from_slice(type_list(self.ground.view(), args)
                .ok_or(malformed("invalid function code hash substitutions"))?)?;
            let substitutions = LinearGuard::new(substitutions, move |v| v.drop_with(alloc));
            let mut signature = scratch_vec(alloc);
            for &ty in params.iter().chain(captures).chain(core::iter::once(&output)) {
                let ground = blaze_build::ground(types, ty, substitutions.as_slice(), self.ground, self.alloc, world)
                    .map_err(|error| {
                        if let blaze_build::BuildError::Projection { trait_, name } = error {
                            return Stop::Refused(Refusal::Projection { trait_, name });
                        }
                        unsupported("blaze_fn_code_hash could not ground a parameter, capture or result")
                    })?;
                signature.try_push(ground)?;
            }
            let Some((&output, inputs)) = signature.as_slice().split_last() else {
                return Err(malformed("function code hash missing output"));
            };
            if params.len() > inputs.len() {
                return Err(malformed("function code hash missing parameters"));
            }
            let (params, captures) = inputs.split_at(params.len());
            self.schema_digest(root, Some(FnCode { body_hash, size_bytes, params, output, captures }))
        }
    }

    fn type_schema_hash(&mut self, root: PTy) -> R<'a, [u8; 32]> {
        self.schema_digest(root, None)
    }

    fn schema_digest(&mut self, root: PTy, code: Option<FnCode<'_>>) -> R<'a, [u8; 32]> {
        use blaze_build::schema_hash::{
            AdtSchemaInfo, FieldSchemaInfo, MAX_TY_WALK, VariantSchemaInfo, hash_type_schema,
        };

        let mut work = scratch_vec::<PTy>(self.alloc);
        let mut seen = HashSet::new_in(self.alloc);
        let mut adts = scratch_vec::<ResolvedSchemaAdt>(self.alloc);
        let mut variants = scratch_vec::<ResolvedSchemaVariant>(self.alloc);
        let mut fields = scratch_vec::<FieldSchemaInfo>(self.alloc);
        // Count queued edges too: repeated fields of the same type still cost work.
        let mut remaining = MAX_TY_WALK;
        let mut reserve = |n: usize| {
            remaining = remaining.checked_sub(n)
                .ok_or(unsupported("type schema walk exceeded MAX_TY_WALK"))?;
            Ok::<(), Stop<'a>>(())
        };

        if let Some(signature) = code {
            reserve(signature.params.len())?;
            reserve(signature.captures.len())?;
            with alloc = self.alloc { work.try_extend_from_slice(signature.params)?; }
            with alloc = self.alloc { work.try_extend_from_slice(signature.captures)?; }
            with alloc = self.alloc { work.try_push(signature.output)?; }
        } else {
            with alloc = self.alloc { work.try_push(root)?; }
        }
        reserve(1)?;
        while let Some(ty) = work.pop() {
            seen.try_reserve(1)?;
            if !seen.insert(ty) {
                continue;
            }
            let Some(node) = self.ground.view().get(ty).copied() else {
                return Err(malformed("schema type past the ground table"));
            };
            match node {
                PNode::Ref(_, elem) if code.is_some() => {
                    reserve(1)?;
                    with alloc = self.alloc { work.try_push(elem)?; }
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                    reserve(host_index(l.len))?;
                    with alloc = self.alloc { work.try_extend_from_slice(type_list(self.ground.view(), l).ok_or(malformed("schema fields past the ground table"))?)?; }
                }
                PNode::Array(elem, _) | PNode::Slice(elem) | PNode::Pat(elem, _) | PNode::ConstValue { ty: elem, .. } => {
                    reserve(1)?;
                    with alloc = self.alloc { work.try_push(elem)?; }
                }
                PNode::Adt(adt_key, args_list) => {
                    self.read_add(self.world.code_id(adt_key))?;
                    reserve(host_index(args_list.len))?;
                    with alloc = self.alloc { work.try_extend_from_slice(type_list(self.ground.view(), args_list).ok_or(malformed("schema arguments past the ground table"))?)?; }
                    let world = self.world;
                    let adt = world.adt(adt_key)
                        .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: adt_key }))?;
                    reserve(adt.variants.len())?;
                    let kind = adt.kind;
                    let variant_count = u32::from_usize(adt.variants.len())
                        .ok_or(malformed("ADT variant count past u32"))?;
                    let repr = self
                        .world
                        .repr(adt_key)
                        .map_err(|m| Stop::Refused(Refusal::Missing { what: "ADT definition", item: m.item }))?;
                    let mut discrs = scratch_vec(self.alloc);
                    if kind == AdtKind::Enum && variant_count > 0 {
                        let mut discr_reads = scratch_vec(self.alloc);
                        discriminants_planted(self.world, self.target, adt_key, variant_count, |d| {
                            with alloc = self.alloc { discrs.try_push(d)?; }
                            Ok(())
                        }, &mut discr_reads, self.alloc, self.plant)?;
                        for id in discr_reads.iter().copied() {
                            self.read_add(id)?;
                        }
                    }
                    let variants_start = variants.len();
                    for (v, header) in (0..variant_count).zip(adt.variants) {
                        let f_len = header.fields.len;
                        reserve(host_index(f_len))?;
                        let fields_start = fields.len();
                        for f in 0..f_len {
                            let idx = header.fields.start.checked_add(f)
                                .ok_or(malformed("ADT field index overflow"))?;
                            let f_name = adt.fields.get(host_index(idx))
                                .ok_or(malformed("ADT field past its fields table"))?.name;
                            let f_ty = self.field_ty(ty, v, f)?;
                            let location = self.field_offset(ty, v, f);
                            let offset = if let Err(Stop::Refused(Refusal::NoSize { .. } | Refusal::Unsupported { .. })) = &location {
                                None
                            } else {
                                Some(location?)
                            };
                            with alloc = self.alloc { fields.try_push(FieldSchemaInfo { name: f_name, offset, ty: f_ty })?; }
                            with alloc = self.alloc { work.try_push(f_ty)?; }
                        }
                        let discriminant = if kind == AdtKind::Enum { discrs.get(host_index(v)).copied() } else { None };
                        with alloc = self.alloc { variants.try_push(ResolvedSchemaVariant {
                            info: VariantSchemaInfo { name: header.name, ctor: header.ctor, discriminant, field_count: f_len },
                            fields_start,
                            fields_len: fields.len() - fields_start,
                        })?; }
                    }
                    with alloc = self.alloc { adts.try_push(ResolvedSchemaAdt {
                        adt: adt_key,
                        args: args_list,
                        info: AdtSchemaInfo { kind, repr, variant_count },
                        variants_start,
                        variants_len: variants.len() - variants_start,
                    })?; }
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..)
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {}
            }
        }

        let tys = self.ground.view();
        // Every field and variant queries this table. Only move the headers,
        // keeping their offsets into the two payload columns intact.
        adts.sort_unstable_by_key(|entry| (entry.adt, type_list(tys, entry.args)));
        let facts = ConstevalSchemaFacts {
            world: self.world,
            tys,
            adts: &adts,
            variants: &variants,
            fields: &fields,
            code,
        };
        if facts.code.is_some() {
            return code_hash::hash_fn_code(&facts, tys, root, self.alloc)
                .map_err(|error| unsupported(error.what()));
        }
        hash_type_schema(&facts, tys, root, self.alloc)
            .map_err(|err| Stop::Refused(Refusal::Unsupported { what: err.what() }))
    }

    fn read_type_id(&mut self, v: Val) -> R<'a, u128> {
        let Val::Mem(p) = v else {
            return Err(malformed("a `TypeId` argument that is not 16 bytes in memory"));
        };
        self.ensure_loaded(p.alloc)?;
        let bytes = self.work.mem.read_bytes(p, 16)?;
        let arr: [u8; 16] = bytes.try_into().map_err(|_| malformed("a `TypeId` not 16 bytes"))?;
        Ok(u128::from_le_bytes(arr))
    }

    fn lookup_type_id_ty(&self, bits: u128) -> R<'a, PTy> {
        match self.work.type_ids.get(&bits).copied() {
            Some(TypeIdTarget::Ty(ty)) => Ok(ty),
            Some(TypeIdTarget::Field { .. }) => Err(malformed("expected a type's `TypeId`, found a `FieldRepresentingType`")),
            None => Err(unsupported("a `TypeId` neither made in this constant evaluation nor named by a record it read (bits made from no type: a transmuted integer)")),
        }
    }

    fn lookup_type_id_field(&self, bits: u128) -> R<'a, (PTy, u32, u32)> {
        match self.work.type_ids.get(&bits).copied() {
            Some(TypeIdTarget::Field { base, variant, field }) => Ok((base, variant, field)),
            Some(TypeIdTarget::Ty(_)) => Err(malformed("expected a `FieldRepresentingType` `TypeId`, found a type")),
            None => Err(unsupported("a `FieldRepresentingType` `TypeId` neither made in this constant evaluation nor named by a record it read")),
        }
    }

    fn option_variants(&self, rt: PTy) -> R<'a, (u32, u32)> {
        let PNode::Adt(opt_key, _) = self.node(rt)? else {
            return Err(malformed("an `Option` reflection result that is not an ADT"));
        };
        let adt = self
            .world
            .adt(opt_key)
            .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: opt_key }))?;
        let none_v = adt
            .variants
            .iter()
            .position(|v| v.name == Name::of("None"))
            .or_else(|| adt.variants.iter().position(|v| v.fields.len == 0))
            .ok_or(malformed("`Option` without a `None` variant"))?;
        let some_v = adt
            .variants
            .iter()
            .position(|v| v.name == Name::of("Some"))
            .or_else(|| adt.variants.iter().position(|v| v.fields.len == 1))
            .ok_or(malformed("`Option` without a `Some` variant"))?;
        let none_v = u32::from_usize(none_v).ok_or(malformed("variant index overflow"))?;
        let some_v = u32::from_usize(some_v).ok_or(malformed("variant index overflow"))?;
        Ok((none_v, some_v))
    }

    fn build_option_val(&mut self, rt: PTy, payload: Option<Val>) -> R<'a, Val> {
        let (none_v, some_v) = self.option_variants(rt)?;
        let v_idx = if payload.is_some() { some_v } else { none_v };
        let info = self.tyinfo(rt)?;
        let p = self.temp_i(info)?;
        if let Some(val) = payload {
            let ft = self.field_ty(rt, some_v, 0)?;
            let off = self.field_offset(rt, some_v, 0)?;
            self.store(Place::of(p.at(off)), ft, val)?;
        }
        let tag = {
            let (mut cx, l) = self.cx();
            l.tag_write(rt, v_idx, &mut cx)?
        };
        if let Some(w) = tag {
            self.work.mem.write(p.at(w.offset), w.size, Scalar::Int(w.value))?;
        }
        self.load_i(Place::of(p), info)
    }

    fn build_option_type_id(&mut self, rt: PTy, inner: Option<PTy>) -> R<'a, Val> {
        let payload = match inner {
            Some(t) => {
                let (_, some_v) = self.option_variants(rt)?;
                let ft = self.field_ty(rt, some_v, 0)?;
                let bits = self.record_type_id(t)?;
                Some(self.write_type_id(bits, ft)?)
            }
            None => None,
        };
        self.build_option_val(rt, payload)
    }

    /// `text` as a `&'static str`: one immutable allocation of its bytes.
    fn static_str(&mut self, text: &[u8]) -> R<'a, Val> {
        let (id, len) = self.static_bytes(text)?;
        self.work.mem.mark_escaped(id);
        Ok(Val::pair(Scalar::Ptr(Pointer { alloc: id, offset: 0 }), Scalar::Int(u128::from(len))))
    }

    /// One immutable allocation holding `text`, and its length.
    fn static_bytes(&mut self, text: &[u8]) -> R<'a, (AllocId, u64)> {
        let len = host_count(text.len());
        let id = self.grow_memory(|mem| mem.allocate(len, 0, true, Origin::Data))?;
        if len > 0 {
            self.work.mem.fill(id, text, &[])?;
        }
        self.work.mem.get_mut(id)?.mutable = false;
        Ok((id, len))
    }

    /// `type_name::<t>()`: the ground type printed by the one printer (blaze-build
    /// type_name.rs), its bytes made once per ground type per evaluation.
    fn type_name_str(&mut self, t: PTy) -> R<'a, Val> {
        use blaze_build::type_name::TypeNameError;
        let (id, len) = match self.work.type_names.get(&t) {
            Some(&cached) => cached,
            None => {
                let world = self.world;
                let names = world.type_names().ok_or(unsupported("`type_name` in a world that names no items (`ConstWorld::type_names`)"))?;
                let text = blaze_build::type_name::type_name_text(self.ground.view(), t, names, self.alloc).map_err(|error| match error {
                    TypeNameError::NoPath { item } => Stop::Refused(Refusal::Missing { what: "the path of an item `type_name` prints", item }),
                    TypeNameError::NoName { .. } | TypeNameError::NotGround { .. }
                    | TypeNameError::PastTable { .. } | TypeNameError::TooLong => unsupported(error.what()),
                })?;
                self.work.type_names.try_reserve(1)?;
                let (id, len) = self.static_bytes(text.as_bytes())?;
                self.work.mem.mark_escaped(id);
                self.work.type_names.insert(t, (id, len));
                (id, len)
            }
        };
        Ok(Val::pair(Scalar::Ptr(Pointer { alloc: id, offset: 0 }), Scalar::Int(u128::from(len))))
    }

    /// The identifier of field `field` of variant `variant` of `base`, as a `&'static str`
    /// (`field_representing_type_name`). An unnamed field's (a tuple's, a tuple struct's, a
    /// tuple variant's) is its index in decimal, as the Reference names it (`x.0`); a named
    /// field's is the text the world gives (`TypeNames::field_name`), and a world that gives
    /// none is refused naming the ADT: typeck's `Field::name` is a hash, never printed.
    fn field_name_str(&mut self, base: PTy, variant: u32, field: u32) -> R<'a, Val> {
        // The field's type first: a variant or field past `base`'s is refused by name.
        self.field_ty(base, variant, field)?;
        let named = match reflected_fields(self.node(base)?) {
            ReflectedFields::Tuple(_) => None,
            ReflectedFields::Adt(key) => {
                let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                let v = adt.variants.get(host_index(variant)).ok_or(malformed("a variant past its ADT"))?;
                match v.ctor {
                    blaze_typeck::CtorKind::Tuple => None,
                    blaze_typeck::CtorKind::Braces | blaze_typeck::CtorKind::Unit => Some(key),
                }
            }
            ReflectedFields::Record(_) => return Err(unsupported("`field_representing_type_name` of a structural record's field")),
            ReflectedFields::None => return Err(malformed("a field name of a type with no fields")),
        };
        let Some(key) = named else {
            let mut text = scratch_vec(self.alloc);
            push_decimal_u32(&mut text, self.alloc, field)?;
            return self.static_str(&text);
        };
        let world = self.world;
        let names = world
            .type_names()
            .ok_or(unsupported("`field_representing_type_name` in a world that names no items (`ConstWorld::type_names`)"))?;
        let mut text = scratch_vec(self.alloc);
        if !collect_name(&mut text, self.alloc, |out| names.field_name(key, variant, field, out))? {
            return Err(Stop::Refused(Refusal::Missing { what: "the name of a field `field_representing_type_name` gives", item: key }));
        }
        self.static_str(&text)
    }

    /// The identifier of variant `variant` of the enum `ty`, as a `&'static str`
    /// (`type_id_variant_name`), the text the world gives (`TypeNames::variant_name`).
    fn variant_name_str(&mut self, ty: PTy, variant: u32) -> R<'a, Val> {
        let PNode::Adt(key, _) = self.node(ty)? else {
            return Err(unsupported("`type_id_variant_name` of a type that is not an enum"));
        };
        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
        if adt.kind != AdtKind::Enum {
            return Err(unsupported("`type_id_variant_name` of a type that is not an enum"));
        }
        let count = adt.variants.len();
        if host_index(variant) >= count {
            return Err(Stop::Refused(Refusal::OutOfBounds { offset: u64::from(variant), size: 1, len: host_count(count) }));
        }
        let world = self.world;
        let names = world
            .type_names()
            .ok_or(unsupported("`type_id_variant_name` in a world that names no items (`ConstWorld::type_names`)"))?;
        let mut text = scratch_vec(self.alloc);
        if !collect_name(&mut text, self.alloc, |out| names.variant_name(key, variant, out))? {
            return Err(Stop::Refused(Refusal::Missing { what: "the name of a variant `type_id_variant_name` gives", item: key }));
        }
        self.static_str(&text)
    }

    /// The index of the field written `name` of the struct `t` (a core reflection struct whose
    /// fields the evaluator fills by name, never by an assumed order).
    fn field_named(&self, t: PTy, name: &str) -> R<'a, u32> {
        let PNode::Adt(key, _) = self.node(t)? else {
            return Err(malformed("a reflection struct that is not an ADT"));
        };
        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
        let v = adt.variants.first().ok_or(malformed("a reflection struct with no variant"))?;
        let want = Name::of(name);
        let end = v.fields.start.checked_add(v.fields.len).ok_or(malformed("reflection field range overflow"))?;
        let fields = adt.fields.get(host_index(v.fields.start)..host_index(end))
            .ok_or(malformed("reflection fields past the ADT"))?;
        let index = fields.iter().position(|f| f.name == want)
            .ok_or(malformed("a core reflection struct without a field the evaluator fills"))?;
        u32::from_usize(index).ok_or(malformed("reflection field index overflow"))
    }

    /// The variant of the enum `t` written `name`, built with `payload` as its fields in order.
    fn build_variant(&mut self, t: PTy, name: &str, payload: &[Val]) -> R<'a, Val> {
        let PNode::Adt(key, _) = self.node(t)? else {
            return Err(malformed("a reflection enum that is not an ADT"));
        };
        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
        let want = Name::of(name);
        let v_idx = adt.variants.iter().position(|v| v.name == want).ok_or(malformed("a core reflection enum without a variant the evaluator builds"))?;
        let v_idx = u32::from_usize(v_idx).ok_or(malformed("variant index overflow"))?;
        let info = self.tyinfo(t)?;
        let p = self.temp_i(info)?;
        for (k, &val) in payload.iter().enumerate() {
            let k = u32::from_usize(k).ok_or(malformed("field index overflow"))?;
            let ft = self.field_ty(t, v_idx, k)?;
            let off = self.field_offset(t, v_idx, k)?;
            self.store(Place::of(p.at(off)), ft, val)?;
        }
        let tag = {
            let (mut cx, l) = self.cx();
            l.tag_write(t, v_idx, &mut cx)?
        };
        if let Some(w) = tag {
            self.work.mem.write(p.at(w.offset), w.size, Scalar::Int(w.value))?;
        }
        self.load_i(Place::of(p), info)
    }

    /// `core::mem::type_info::FnPtr` (its type `t`) of the fn pointer type whose inputs and
    /// output are `sig` (the output last) and whose header is `header`. Its `abi`:
    /// `ExternRust` for `"Rust"`, `ExternC` for `"C"`, `Named` with the written string for any
    /// other. A ground fn pointer type splats nothing: `is_splatted` is `false`.
    fn build_fn_ptr(&mut self, t: PTy, sig: List, header: blaze_typeck::FnPtrHeader) -> R<'a, Val> {
        use blaze_typeck::Abi;
        self.charge_steps(u64::from(sig.len))?;
        let mut tys = scratch_vec::<PTy>(self.alloc);
        let list = type_list(self.ground.view(), sig).ok_or(malformed("a fn pointer's types past the ground table"))?;
        with alloc = self.alloc { tys.try_extend_from_slice(list)?; }
        let (&output, inputs) = tys.split_last().ok_or(malformed("a fn pointer with no output type"))?;
        // `inputs: &'static [TypeId]`: one immutable allocation of the ids, each two
        // little-endian words as `write_type_id` lays them.
        let count = host_count(inputs.len());
        let bytes = count.checked_mul(16).ok_or(malformed("function pointer inputs size overflow"))?;
        let ids = self.grow_memory(|mem| mem.allocate(bytes, 3, true, Origin::Data))?;
        for (k, &input) in (0..count).zip(inputs) {
            let bits = self.record_type_id(input)?;
            let at = Pointer { alloc: ids, offset: 16 * k };
            self.work.mem.write(at, 8, Scalar::Int(bits & u128::from(u64::MAX)))?;
            self.work.mem.write(at.at(8), 8, Scalar::Int(bits >> 64))?;
        }
        self.work.mem.get_mut(ids)?.mutable = false;
        let inputs_val = Val::pair(Scalar::Ptr(Pointer { alloc: ids, offset: 0 }), Scalar::Int(u128::from(count)));
        let abi_ty = {
            let j = self.field_named(t, "abi")?;
            self.field_ty(t, 0, j)?
        };
        let abi = match header.abi {
            Abi::Rust => self.build_variant(abi_ty, "ExternRust", &[])?,
            Abi::C => self.build_variant(abi_ty, "ExternC", &[])?,
            Abi::CUnwind | Abi::System | Abi::SystemUnwind | Abi::RustCall | Abi::LlvmIntrinsic
            | Abi::Swift | Abi::Aapcs | Abi::AapcsUnwind | Abi::AvrInterrupt | Abi::AvrNonBlockingInterrupt
            | Abi::Cdecl | Abi::CdeclUnwind | Abi::CmseNonsecureCall | Abi::CmseNonsecureEntry
            | Abi::Custom | Abi::EfiApi | Abi::Fastcall | Abi::FastcallUnwind | Abi::GpuKernel
            | Abi::Msp430Interrupt | Abi::PtxKernel | Abi::RiscvInterruptM | Abi::RiscvInterruptS
            | Abi::RustCold | Abi::RustInvalid | Abi::RustPreserveNone | Abi::Stdcall | Abi::StdcallUnwind
            | Abi::SysV64 | Abi::SysV64Unwind | Abi::RustTail | Abi::Thiscall | Abi::ThiscallUnwind
            | Abi::Vectorcall | Abi::VectorcallUnwind | Abi::Win64 | Abi::Win64Unwind | Abi::X86Interrupt => {
                let named = self.static_str(header.abi.name().as_bytes())?;
                self.build_variant(abi_ty, "Named", &[named])?
            }
        };
        let output_ty = {
            let j = self.field_named(t, "output")?;
            self.field_ty(t, 0, j)?
        };
        let output_bits = self.record_type_id(output)?;
        let output_val = self.write_type_id(output_bits, output_ty)?;
        let fields: [(&str, Val); 7] = [
            ("is_unsafe", Val::int(u128::from(header.safety == blaze_typeck::Safety::Unsafe))),
            ("abi", abi),
            ("inputs", inputs_val),
            ("output", output_val),
            ("variadic", Val::int(u128::from(header.c_variadic))),
            ("is_splatted", Val::int(0)),
            ("splatted_index", Val::int(0)),
        ];
        let info = self.tyinfo(t)?;
        let p = self.temp_i(info)?;
        for (name, val) in fields {
            let j = self.field_named(t, name)?;
            let ft = self.field_ty(t, 0, j)?;
            let off = self.field_offset(t, 0, j)?;
            self.store(Place::of(p.at(off)), ft, val)?;
        }
        self.load_i(Place::of(p), info)
    }

    fn build_type_info(&mut self, ty: PTy, rt: PTy) -> R<'a, Val> {
        let want = match self.node(ty)? {
            PNode::Tuple(_) => Name::of("Tuple"),
            PNode::Array(..) => Name::of("Array"),
            PNode::Slice(_) => Name::of("Slice"),
            PNode::Dynamic(_) => Name::of("DynTrait"),
            PNode::Adt(k, _) => {
                let adt = self
                    .world
                    .adt(k)
                    .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: k }))?;
                match adt.kind {
                    AdtKind::Struct => Name::of("Struct"),
                    AdtKind::Enum => Name::of("Enum"),
                    AdtKind::Union => Name::of("Union"),
                }
            }
            PNode::Bool => Name::of("Bool"),
            PNode::Char => Name::of("Char"),
            PNode::Int(_) | PNode::Uint(_) => Name::of("Int"),
            PNode::Float(_) => Name::of("Float"),
            PNode::Str => Name::of("Str"),
            PNode::Ref(..) => Name::of("Reference"),
            PNode::Ptr(..) => Name::of("Pointer"),
            PNode::FnPtr(..) => Name::of("FnPtr"),
            PNode::Never | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..) | PNode::Pat(..)
            | PNode::FnDef(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => Name::of("Other"),
        };
        let kind_ty = self.field_ty(rt, 0, 0)?;
        let kind_off = self.field_offset(rt, 0, 0)?;
        let PNode::Adt(kind_key, _) = self.node(kind_ty)? else {
            return Err(malformed("`Type::kind` is not an ADT"));
        };
        let kind_adt = self
            .world
            .adt(kind_key)
            .ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: kind_key }))?;
        let v_idx = kind_adt
            .variants
            .iter()
            .position(|v| v.name == want)
            .ok_or(malformed("`TypeKind` lacks the expected variant"))?;
        let v_idx = u32::from_usize(v_idx).ok_or(malformed("`TypeKind` variant overflow"))?;
        let rt_info = self.tyinfo(rt)?;
        let p = self.temp_i(rt_info)?;
        let kp = p.at(kind_off);
        if want == Name::of("DynTrait") {
            let dyn_ty = self.field_ty(kind_ty, v_idx, 0)?;
            let dyn_off = self.field_offset(kind_ty, v_idx, 0)?;
            let slice_ty = self.field_ty(dyn_ty, 0, 0)?;
            let slice_off = self.field_offset(dyn_ty, 0, 0)?;
            let empty_id = self.grow_memory(|mem| mem.allocate(0, 3, false, Origin::Data))?;
            let empty = Val::pair(Scalar::Ptr(Pointer { alloc: empty_id, offset: 0 }), Scalar::Int(0));
            self.store(Place::of(kp.at(dyn_off).at(slice_off)), slice_ty, empty)?;
        }
        let tag = {
            let (mut cx, l) = self.cx();
            l.tag_write(kind_ty, v_idx, &mut cx)?
        };
        if let Some(w) = tag {
            self.work.mem.write(kp.at(w.offset), w.size, Scalar::Int(w.value))?;
        }
        self.load_i(Place::of(p), rt_info)
    }

    fn build_tuple(&mut self, t: PTy, parts: &[(Val, PTy)]) -> R<'a, Val> {
        let info = self.tyinfo(t)?;
        let p = self.temp_i(info)?;
        for (k, &(v, ft)) in parts.iter().enumerate() {
            let field = u32::from_usize(k).ok_or(malformed("tuple field index overflow"))?;
            let off = self.field_offset(t, 0, field)?;
            self.store(Place::of(p.at(off)), ft, v)?;
        }
        Ok(Val::Mem(p))
    }

    /// Two values of type `t` compare equal (a literal or constant pattern).
    fn same(&mut self, a: Val, b: Val, t: PTy) -> R<'a, bool> {
        if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
            return Ok(match self.node(t)? {
                PNode::Float(FloatTy::F64) => {
                    let x = u64::try_from(x).map_err(malformed_integer("f64 pattern operand wider than 64 bits"))?;
                    let y = u64::try_from(y).map_err(malformed_integer("f64 pattern operand wider than 64 bits"))?;
                    f64::from_bits(x) == f64::from_bits(y)
                }
                PNode::Float(FloatTy::F32) => {
                    let x = u32::try_from(x).map_err(malformed_integer("f32 pattern operand wider than 32 bits"))?;
                    let y = u32::try_from(y).map_err(malformed_integer("f32 pattern operand wider than 32 bits"))?;
                    f32::from_bits(x) == f32::from_bits(y)
                }
                PNode::Float(f @ (FloatTy::F16 | FloatTy::F128)) => Format::of(f).compare(x, y) == Some(core::cmp::Ordering::Equal),
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Str | PNode::Never
                | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..)
                | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(..) | PNode::Foreign(..) => x == y,
            });
        }
        Ok(match (a, b) {
            (Val::Pair(p), Val::Pair(q)) => {
                let (Scalar::Int(n), Scalar::Int(m)) = (p.second(), q.second()) else {
                    return Err(unsupported("a pattern compared with a value of this shape"));
                };
                if n != m {
                    return Ok(false);
                }
                if n == 0 {
                    return Ok(true);
                }
                let (pa, pb) = (self.deref(Val::Pair(p))?.ptr()?, self.deref(Val::Pair(q))?.ptr()?);
                self.ensure_loaded(pa.alloc)?;
                self.ensure_loaded(pb.alloc)?;
                let len = u64::try_from(n).map_err(malformed_integer("pattern length past u64"))?;
                let left = self.work.mem.read_bytes(pa, len)?;
                let right = self.work.mem.read_bytes(pb, len)?;
                left == right
            }
            (Val::Ptr(pa), Val::Ptr(pb)) => {
                let PNode::Ref(_, inner) = self.node(t)? else {
                    return Err(unsupported("a pattern compared with a value of this shape"));
                };
                self.same_byte_array(pa, pb, inner)?
            }
            (Val::Mem(pa), Val::Mem(pb)) => self.same_byte_array(pa, pb, t)?,
            (Val::Zst, Val::Zst) => true,
            (Val::Int(_) | Val::Int128(_), Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Ptr(_) | Val::Mem(_) | Val::Zst)
            | (Val::Pair(_), Val::Int(_) | Val::Int128(_) | Val::Ptr(_) | Val::Mem(_) | Val::Zst)
            | (Val::Ptr(_), Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Mem(_) | Val::Zst)
            | (Val::Mem(_), Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Ptr(_) | Val::Zst)
            | (Val::Zst, Val::Int(_) | Val::Int128(_) | Val::Pair(_) | Val::Ptr(_) | Val::Mem(_)) => return Err(unsupported("a pattern compared with a value of this shape")),
        })
    }

    /// Two `[u8; N]` byte arrays at `pa` and `pb` compare equal.
    fn same_byte_array(&mut self, pa: Pointer, pb: Pointer, arr: PTy) -> R<'a, bool> {
        let PNode::Array(elem, len) = self.node(arr)? else {
            return Err(unsupported("a pattern compared with a value of this shape"));
        };
        if self.node(elem)? != PNode::Uint(UintTy::U8) {
            return Err(unsupported("a pattern compared with a value of this shape"));
        }
        let n = self.len(len)?;
        if n == 0 {
            return Ok(true);
        }
        self.ensure_loaded(pa.alloc)?;
        self.ensure_loaded(pb.alloc)?;
        let left = self.work.mem.read_bytes(pa, n)?;
        let right = self.work.mem.read_bytes(pb, n)?;
        Ok(left == right)
    }

    // ---- The result ----

    /// Materialize the final bytes once, including any stronger alignment of the source.
    fn result_root(&mut self, v: Val, t: PTy) -> R<'a, Pointer> {
        let (size, ty_align) = self.size_align(t)?;
        let align = ty_align.max(self.result_align);
        // A value already a whole temporary of its size and alignment is the root as it is.
        let whole = match v {
            Val::Mem(p) if p.offset == 0 => {
                let a = self.work.mem.get(p.alloc)?;
                (a.live && a.origin == Origin::Data && a.len() == size && a.align_log2 >= align).then_some(p.alloc)
            }
            Val::Mem(_) | Val::Int(_) | Val::Int128(_) | Val::Ptr(_) | Val::Pair(_) | Val::Zst => None,
        };
        let root = match whole {
            Some(id) => id,
            None => {
                let root = self.grow_memory(|mem| mem.allocate(size, align, true, Origin::Data))?;
                self.store(Place::of(Pointer { alloc: root, offset: 0 }), t, v)?;
                root
            }
        };
        Ok(Pointer { alloc: root, offset: 0 })
    }

    /// The value as a record: the root, then every allocation it reaches, in the order reached
    /// (rule 25: no address, no map order).
    /// A static's record marks the allocations written in place
    /// ([`Machine::mark_written_in_place`]); a copied value's marks none.
    fn intern(&mut self, key: RecordKey, checked: validity::CheckedValue) -> R<'a, ConstRecord<Alloc<'a>>> {
        let (Val::Mem(p), t) = checked.into_parts() else {
            return Err(malformed("a constant without a materialized root"));
        };
        let root = p.alloc;
        // First discovery assigns the record index, including back edges to the root.
        with alloc = self.work.mem.storage() { self.work.order.try_insert(root)?; }
        // blaze-build's data form holds core's `Vec` in the caller's allocator.
        let mut allocs = alloc::vec::Vec::new_in(self.alloc);
        let mut init_masks = Vec::new_in(self.alloc);
        let mut mut_statics = Vec::new_in(self.alloc);
        let mut next = 0;
        while let Some(&id) = self.work.order.get_index(next) {
            next += 1;
            self.ensure_loaded(id)?;
            // Back edges reuse an index, but every relocation and every
            // allocation (even a zero-sized one) still consumes work.
            let slots = self.work.mem.relocs(id)?.len();
            self.charge_steps(1 + host_count(slots))?;
            let limit = self.limits.memory;
            let mut bytes: alloc::vec::Vec<u8, Alloc<'a>> = alloc::vec::Vec::new_in(self.alloc);
            let source = self.work.mem.bytes(id)?;
            bytes.try_reserve_exact(source.len()).map_err(|_| Refusal::MemoryLimit { limit })?;
            bytes.extend_from_slice(source);
            // Bytes never written (padding) are zero in the record.
            init_masks.try_push(self.work.mem.init_mask(id, self.alloc)?)?;
            self.work.mem.zero_unwritten(id, &mut bytes)?;
            let a = self.work.mem.get(id)?;
            let mut relocs: alloc::vec::Vec<DataReloc, Alloc<'a>> = alloc::vec::Vec::new_in(self.alloc);
            relocs.try_reserve_exact(slots).map_err(|_| Refusal::MemoryLimit { limit })?;
            let align_log2 = a.align_log2;
            for &(off, target) in self.work.mem.relocs(id)? {
                let t = self.work.mem.get(target)?;
                let target = match t.origin {
                    Origin::Static(k) => {
                        if t.mut_static {
                            mut_statics.try_push(k)?;
                        }
                        DataTarget::Static(k)
                    }
                    Origin::Fn(key) => DataTarget::Fn(key),
                    Origin::Vtable(key) => DataTarget::Vtable(key),
                    Origin::Data | Origin::Local => {
                        if !t.live {
                            return Err(Stop::Refused(Refusal::Dangling));
                        }
                        let (at, _) = with alloc = self.work.mem.storage() { self.work.order.try_insert_full(target)? };
                        DataTarget::Local(u32::from_usize(at).ok_or(unsupported("constant allocation index past u32"))?)
                    }
                };
                relocs.push(DataReloc { offset: u32::try_from(off).map_err(|_| unsupported("a pointer past 4 GiB in a constant"))?, target });
            }
            allocs.try_reserve(1).map_err(|_| Refusal::MemoryLimit { limit })?;
            allocs.push(DataAlloc { bytes, align: align_log2, mutable: false, relocs });
        }
        if let Held::Static(_) = self.held {
            self.mark_written_in_place(&mut allocs, t)?;
        }
        mut_statics.sort_unstable();
        mut_statics.dedup();
        let data = DataRecord { allocs };
        data.check_for_ptr_size(self.target.ptr_bytes.bytes_u64()).map_err(data_failure)?;
        let mut reads = Vec::new_in(self.alloc);
        reads.try_reserve(self.work.reads.len())?;
        reads.extend(self.work.reads.iter().copied());
        reads.sort_unstable();
        let fns = self.fns_named(&data)?;
        let vtables = self.vtables_named(&data)?;
        let type_ids = self.type_ids_named(&data)?;
        Ok(ConstRecord { key, data, init_masks, mut_statics, reads, fns, vtables, type_ids })
    }

    /// Which allocations of a static's record, of type `t`, are written in place: the
    /// Reference, "Static items": a static "may contain interior mutability", so it is not
    /// placed in read-only memory when its type is not `Freeze` (core/src/marker.rs); nor is an
    /// allocation it points to whose pointee type is not (`static D: &AtomicU8 =
    /// &AtomicU8::new(0)`: the temporary lives as long as the static and is written through
    /// `D`), nor one behind a `&mut` or `*mut` (`static mut S: &mut [u8] = &mut [1, 2]`).
    ///
    /// The walk follows `t` over the record's bytes, only into parts that hold a relocation:
    /// each struct, tuple and union field at its offset, an array's and a slice's elements, and
    /// EVERY variant of an enum (the record does not say which is live, so a pointer any
    /// variant could hold at an offset is typed by each; one that is not `Freeze` decides).
    /// An allocation the walk reaches by no typed pointer (one behind a trait object, an
    /// unsized struct, a closure's environment) is written in place: read-only is decided
    /// only by a type that proves it.
    fn mark_written_in_place(&mut self, allocs: &mut [DataAlloc<Alloc<'a>>], t: PTy) -> R<'a, ()> {
        let n = allocs.len();
        if n == 0 {
            return Err(malformed("a static record without a root"));
        }
        // Both columns have one row per allocation. Validate relocation indices
        // against allocs before accessing either column.
        let mut written = scratch_vec::<bool>(self.alloc);
        let mut typed = scratch_vec::<bool>(self.alloc);
        let root_mut = self.interior_mut(t)?;
        with alloc = self.alloc {
            written.try_resize(n, false)?;
            typed.try_resize(n, false)?;
        }
        *written.first_mut().ok_or(malformed("missing root write flag"))? = root_mut;
        *typed.first_mut().ok_or(malformed("missing root type flag"))? = true;
        let mut todo = scratch_vec::<(u32, u64, PTy)>(self.alloc);
        with alloc = self.alloc { todo.try_push((0, 0, t))?; }
        let mut remaining = MOST_PARTS - 1;
        let too_many = || unsupported("a static whose value has more than 2^20 parts holding pointers to walk");
        // Charge before queueing, including empty variants which enqueue no fields.
        let mut reserve = |n: usize| {
            remaining = remaining.checked_sub(n).ok_or_else(too_many)?;
            Ok::<(), Stop<'a>>(())
        };
        while let Some((i, base, ty)) = todo.pop() {
            self.charge_steps(1)?;
            let a = allocs.get(host_index(i)).ok_or(malformed("a relocation to an allocation past the record"))?;
            // Raw pointers can be outside the allocation. No relocation can be
            // reached from such an addend, even if its pointee size would wrap.
            if base >= host_count(a.bytes.len()) {
                continue;
            }
            let project = |offset| base.checked_add(offset).ok_or(malformed("static projection offset overflow"));
            let end = project(self.size_align(ty)?.0)?;
            // intern preserves Memory::relocs' offset order. Locate the first slot
            // once per part, even for arrays containing many pointer fields.
            let first = a.relocs.partition_point(|r| u64::from(r.offset) < base);
            let Some(r) = a.relocs.get(first) else { continue };
            if u64::from(r.offset) >= end {
                continue;
            }
            match self.node(ty)? {
                PNode::Ref(m, p) | PNode::Ptr(m, p) => {
                    if u64::from(r.offset) != base { continue; }
                    let DataTarget::Local(j) = r.target else { continue };
                    let ju = host_index(j);
                    let target = allocs.get(ju).ok_or(malformed("a relocation to an allocation past the record"))?;
                    // The word holds the addend: where in the target the pointee starts.
                    let width = self.target.ptr_bytes.bytes_u64();
                    let addend = word(&a.bytes, base, width)?;
                    *typed.get_mut(ju).ok_or(malformed("missing static type flag"))? = true;
                    let writable = written.get_mut(ju).ok_or(malformed("missing static write flag"))?;
                    *writable |= m == Mutbl::Mut;
                    match self.node(p)? {
                        PNode::Str => {}
                        PNode::Slice(e) => {
                            *writable |= self.interior_mut(e)?;
                            let len = word(&a.bytes, project(width)?, width)?;
                            let es = self.size_align(e)?.0;
                            let first = target.relocs.partition_point(|r| u64::from(r.offset) < addend);
                            // Only elements containing a relocation can lead to more
                            // pointers. A relocation after the slice must not charge
                            // its entire length. The quotient avoids forming len * es.
                            if es != 0 {
                                let mut slots = target.relocs.get(first..).ok_or(malformed("invalid slice relocation start"))?;
                                while let Some(slot) = slots.first() {
                                    let k = (u64::from(slot.offset) - addend) / es;
                                    if k >= len {
                                        break;
                                    }
                                    reserve(1)?;
                                    // addend + k * es <= slot.offset by construction.
                                    let start = addend + k * es;
                                    with alloc = self.alloc { todo.try_push((j, start, e))?; }
                                    let next = slots.partition_point(|r| u64::from(r.offset) - start < es);
                                    slots = slots.get(next..).ok_or(malformed("invalid slice relocation step"))?;
                                }
                            }
                        }
                        PNode::Dynamic(_) => *writable = true,
                        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                        | PNode::Never | PNode::Tuple(..) | PNode::Record(..)
                        | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                        | PNode::Ptr(..) | PNode::Array(..) | PNode::Pat(..)
                        | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                        | PNode::Closure { .. } | PNode::Future(..)
                        | PNode::Coroutine { .. } | PNode::Param(..)
                        | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                        | PNode::Error | PNode::ConstValue { .. }
                        | PNode::ConstParam(..) | PNode::ExTrait(..)
                        | PNode::ExProj { .. } | PNode::ExAuto(..)
                        | PNode::Foreign(..) => {
                            if layout::is_unsized(self.world, self.ground, p, self.alloc)? {
                                *writable = true;
                                continue;
                            }
                            *writable |= self.interior_mut(p)?;
                            reserve(1)?;
                            with alloc = self.alloc { todo.try_push((j, addend, p))?; }
                        }
                    }
                }
                PNode::Tuple(l) | PNode::Record(_, l) => {
                    type_list(self.ground.view(), l).ok_or(malformed("a list past the ground table"))?;
                    reserve(host_index(l.len))?;
                    for f in 0..l.len {
                        let (off, ft) = (self.field_offset(ty, 0, f)?, self.field_ty(ty, 0, f)?);
                        with alloc = self.alloc { todo.try_push((i, project(off)?, ft))?; }
                    }
                }
                PNode::Union(l) => {
                    let variants = l.len;
                    let (mut cx, lay) = self.cx();
                    let tag = lay.tag(ty, &mut cx)?;
                    let live = match tag.at {
                        None if variants == 0 => 0..0,
                        None => {
                            let index = tag.variant(0, &[])?;
                            index..index.checked_add(1).ok_or(malformed("union variant range overflow"))?
                        }
                        Some(_) => 0..variants,
                    };
                    reserve(live.len())?;
                    for v in live {
                        let (off, ft) = (self.field_offset(ty, v, 0)?, self.field_ty(ty, v, 0)?);
                        with alloc = self.alloc { todo.try_push((i, project(off)?, ft))?; }
                    }
                }
                PNode::Array(e, _) => {
                    let es = self.size_align(e)?.0;
                    if es != 0 {
                        let count = (end - base) / es;
                        reserve(usize::try_from(count).map_err(|_| too_many())?)?;
                        // k * es < end - base by the quotient above.
                        for k in 0..count {
                            with alloc = self.alloc { todo.try_push((i, base + k * es, e))?; }
                        }
                    }
                }
                PNode::Adt(key, _) => {
                    let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                    let variants = u32::from_usize(adt.variants.len()).ok_or(malformed("static variant count overflow"))?;
                    // One laid-out variant (a struct, a union, an enum whose others are
                    // uninhabited): only its fields have offsets.
                    let (mut cx, l) = self.cx();
                    let tag = l.tag(ty, &mut cx)?;
                    let live = match tag.at {
                        None => {
                            let index = tag.variant(0, &[])?;
                            index..index.checked_add(1).ok_or(malformed("static variant range overflow"))?
                        }
                        Some(_) => 0..variants,
                    };
                    reserve(live.len())?;
                    for v in live {
                        let field_count = self.variant_fields(ty, v)?;
                        reserve(host_index(field_count))?;
                        for f in 0..field_count {
                            let (off, ft) = (self.field_offset(ty, v, f)?, self.field_ty(ty, v, f)?);
                            with alloc = self.alloc { todo.try_push((i, project(off)?, ft))?; }
                        }
                    }
                }
                PNode::Pat(e, _) => {
                    reserve(1)?;
                    with alloc = self.alloc { todo.try_push((i, base, e))?; }
                }
                // A closure's environment, a coroutine: the pointers they hold are typed by
                // nothing here, so what they point to is written in place (below).
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::OutRef(..) | PNode::Slice(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {}
            }
        }
        for (w, t) in written.iter_mut().zip(typed.iter()).skip(1) {
            *w |= !*t;
        }
        for (allocation, &flag) in allocs.iter_mut().zip(written.iter()) {
            allocation.mutable = flag;
        }
        Ok(())
    }

    fn interior_mut(&mut self, t: PTy) -> R<'a, bool> {
        let (mut cx, l) = self.cx();
        Ok(l.interior_mut(t, &mut cx)?)
    }

    fn permits(&mut self, check: blaze_build::intrinsics::validity::Check, t: PTy) -> R<'a, bool> {
        let (mut cx, l) = self.cx();
        Ok(l.permits(check, t, &mut cx)?)
    }
}

// TypeNames accepts an infallible sink. Keep the first failed write even
// when the producer supplies more fragments or reports a missing name.
fn collect_name(
    out: &mut cap::Vec<u8>,
    alloc: Alloc<'_>,
    visit: impl FnOnce(&mut dyn FnMut(&str)) -> bool,
) -> Result<bool, AllocFailure> {
    let mut written = Ok(());
    let found = visit(&mut |s| {
        if written.is_ok() {
            written = with alloc = alloc { out.try_extend_from_slice(s.as_bytes()) };
        }
    });
    written.map(|()| found)
}

fn push_decimal_u32(out: &mut cap::Vec<u8>, alloc: Alloc<'_>, mut n: u32) -> Result<(), AllocFailure> {
    // u32::MAX has ten digits. Collect least significant digits first.
    let mut digits = [0u8; 10];
    let mut len = 0;
    for digit in &mut digits {
        let [units, ..] = (n % 10).to_le_bytes();
        *digit = b'0' + units;
        len += 1;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    for &digit in digits.iter().take(len).rev() {
        with alloc = alloc { out.try_push(digit).map_err(|e| e.why)?; }
    }
    Ok(())
}

struct ResolvedSchemaAdt {
    adt: ItemKey,
    args: List,
    info: blaze_build::schema_hash::AdtSchemaInfo,
    variants_start: usize,
    variants_len: usize,
}

struct ResolvedSchemaVariant {
    info: blaze_build::schema_hash::VariantSchemaInfo,
    fields_start: usize,
    fields_len: usize,
}

struct ConstevalSchemaFacts<'w, 'g, 's, W: ConstWorld> {
    world: &'w W,
    tys: PTys<'g>,
    adts: &'s [ResolvedSchemaAdt],
    variants: &'s [ResolvedSchemaVariant],
    fields: &'s [blaze_build::schema_hash::FieldSchemaInfo],
    code: Option<FnCode<'s>>,
}

impl<W: ConstWorld> code_hash::FnCodeFacts for ConstevalSchemaFacts<'_, '_, '_, W> {
    // One call-scoped snapshot, prepared for the resolved instance of the requested root.
    fn fn_code(&self, _owner: ItemKey, _ordinal: Option<u32>, _args: List) -> Result<FnCode<'_>, FnCodeHashError> {
        self.code.ok_or(FnCodeHashError::MissingWorld)
    }
}

impl<W: ConstWorld> ConstevalSchemaFacts<'_, '_, '_, W> {
    fn find_adt(&self, adt: ItemKey, args: &[PTy]) -> Result<&ResolvedSchemaAdt, blaze_build::schema_hash::SchemaHashError> {
        self.adts
            .binary_search_by_key(&(adt, Some(args)), |entry| (entry.adt, type_list(self.tys, entry.args)))
            .and_then(|i| self.adts.get(i).ok_or(i))
            .map_err(|_| blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "ADT metadata not resolved for schema hash",
            })
    }
}

impl<W: ConstWorld> blaze_build::schema_hash::SchemaFacts for ConstevalSchemaFacts<'_, '_, '_, W> {
    fn adt_info(
        &self,
        adt: ItemKey,
        args: &[PTy],
    ) -> Result<blaze_build::schema_hash::AdtSchemaInfo, blaze_build::schema_hash::SchemaHashError> {
        Ok(self.find_adt(adt, args)?.info)
    }

    fn item_path(
        &self,
        adt: ItemKey,
        out: &mut dyn FnMut(&str),
    ) -> Result<(), blaze_build::schema_hash::SchemaHashError> {
        let Some(names) = self.world.type_names() else {
            return Err(blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "`blaze_type_schema_hash` in a world that names no items (`ConstWorld::type_names`)",
            });
        };
        if !names.item_path(adt, out) {
            return Err(blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "ADT item has no path in `TypeNames`",
            });
        }
        Ok(())
    }

    fn variant_info(
        &self,
        adt: ItemKey,
        args: &[PTy],
        variant: u32,
    ) -> Result<blaze_build::schema_hash::VariantSchemaInfo, blaze_build::schema_hash::SchemaHashError> {
        let entry = self.find_adt(adt, args)?;
        let idx = host_index(variant);
        if idx >= entry.variants_len {
            return Err(blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "variant index past ADT variants",
            });
        }
        entry.variants_start.checked_add(idx).and_then(|i| self.variants.get(i))
            .map(|v| v.info)
            .ok_or(blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "missing variant schema metadata",
            })
    }

    fn field_info(
        &self,
        adt: ItemKey,
        args: &[PTy],
        variant: u32,
        field: u32,
    ) -> Result<blaze_build::schema_hash::FieldSchemaInfo, blaze_build::schema_hash::SchemaHashError> {
        let entry = self.find_adt(adt, args)?;
        let v_idx = host_index(variant);
        if v_idx >= entry.variants_len {
            return Err(blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "variant index past ADT variants",
            });
        }
        let v = entry.variants_start.checked_add(v_idx).and_then(|i| self.variants.get(i))
            .ok_or(blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "missing variant schema metadata",
            })?;
        let f_idx = host_index(field);
        if f_idx >= v.fields_len {
            return Err(blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "field index past variant fields",
            });
        }
        v.fields_start.checked_add(f_idx).and_then(|i| self.fields.get(i)).copied()
            .ok_or(blaze_build::schema_hash::SchemaHashError::FactsFailed {
                what: "missing field schema metadata",
            })
    }
}

/// How the evaluated value is held: a static's record is the static's memory (its
/// interior-mutable allocations written in place); every other constant's is copied from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Held {
    Static(ItemKey),
    Copied,
}

/// The little-endian word at `at` of `bytes` (a relocation's addend, a slice's length).
fn word<'a>(bytes: &[u8], at: u64, width: u64) -> R<'a, u64> {
    let at = usize::try_from(at).map_err(malformed_integer("a word past its allocation"))?;
    let rest = bytes.get(at..).ok_or(malformed("a word past its allocation"))?;
    let mut buf = [0; 8];
    let n = match width {
        4 => 4,
        8 => 8,
        _ => return Err(malformed("an unsupported target pointer width")),
    };
    let src = rest.get(..n).ok_or(malformed("a word past its allocation"))?;
    buf.get_mut(..n).ok_or(malformed("a word wider than 64 bits"))?.copy_from_slice(src);
    Ok(u64::from_le_bytes(buf))
}

/// Keep the constructor private even to the interpreter. A proof travels with
/// its type, so publication cannot reinterpret the checked bytes again.
mod validity {
    use super::{
        AdtKind, Alloc, AllocId, Allocator, ConstWorld, HashSet, Held, IntTy, ItemKey, Layout,
        LenIdx, MOST_PARTS, Machine, Mutbl, NO_ALLOC, Origin, PNode, PTy, Place, Pointer, R,
        ReflectedFields, Refusal, Repr, Scalar, StaticLayout, Stop, TyInfo, UintTy, Val, Valid,
        VtableRef, discriminants_planted, host_count, host_index, layout, malformed,
        malformed_integer, mask, reflected_fields, scratch_vec, smax, smin, type_list, umax,
        unsupported,
    };
    use blaze_build::layout::WrappingRange;

    pub(super) struct CheckedValue(Val, PTy);

    enum Walk {
        Transmute,
        Publish,
    }

    impl CheckedValue {
        pub(super) fn into_parts(self) -> (Val, PTy) {
            (self.0, self.1)
        }
    }

    fn scalar_bits<'a>(size: u64) -> R<'a, u32> {
        if !(1..=16).contains(&size) {
            return Err(malformed("a scalar range outside 1..=16 bytes"));
        }
        u32::try_from(size * 8).map_err(malformed_integer("scalar width overflow"))
    }

    fn check_range<'a>(s: Scalar, size: u64, range: layout::ValidRange) -> R<'a, ()> {
        let bits = scalar_bits(size)?;
        let max = umax(bits);
        let start = range.start.unwrap_or(0) & max;
        let end = range.end.unwrap_or(max) & max;
        match s {
            Scalar::Ptr(_) if range.start.unwrap_or(0) <= 1 && end == max => Ok(()),
            Scalar::Ptr(_) => Err(Stop::Refused(Refusal::PointerAsInt)),
            Scalar::Int(value) if (WrappingRange { start, end }).contains(value, bits) => Ok(()),
            Scalar::Int(value) => Err(Stop::Refused(Refusal::InvalidRange { value, start, end })),
        }
    }

    impl<'w, 'l, 'g, 't, 'wk, 'a, W: ConstWorld, L: Layout, K: Allocator + Copy> Machine<'w, 'l, 'g, 't, 'wk, 'a, W, L, K> {
        pub(super) fn validate_value(&mut self, v: Val, ty: PTy) -> R<'a, CheckedValue> {
            let root = self.result_root(v, ty)?;
            self.validate_parts(root, ty, Walk::Publish)?;
            Ok(CheckedValue(Val::Mem(root), ty))
        }

        // A transmute can leave self-projections outstanding. Only the
        // publication walk may construct a CheckedValue for interning.
        pub(super) fn validate_place(&mut self, pl: Place, ty: PTy) -> R<'a, Val> {
            self.validate_parts(pl.ptr()?, ty, Walk::Transmute)?;
            self.load(pl, ty)
        }

        pub(super) fn validate_read(&mut self, pl: Place, info: TyInfo) -> R<'a, ()> {
            if info.size == 0 {
                // Even a zero-byte read produces a value. An aligned integer
                // address is sufficient, but an empty enum has no such value.
                if !self.permits(blaze_build::intrinsics::validity::Check::Inhabited, info.ty)? {
                    return Err(Stop::Refused(Refusal::Unreachable));
                }
                return Ok(());
            }
            self.validate_parts(pl.ptr()?, info.ty, Walk::Transmute)
        }

        fn validate_fn_ptr(&self, data: Scalar) -> R<'a, ()> {
            check_range(data, self.target.ptr_bytes.bytes_u64(), layout::ValidRange { start: Some(1), end: None })?;
            let Scalar::Ptr(p) = data else { return Err(Stop::Refused(Refusal::IntAsPointer)) };
            let Origin::Fn(_) = self.work.mem.get(p.alloc)?.origin else {
                return Err(malformed("a function pointer outside a function allocation"));
            };
            if p.offset != 0 {
                return Err(malformed("a function pointer with a nonzero offset"));
            }
            self.work.mem.check_access(p, 0)?;
            Ok(())
        }

        pub(super) fn validate_scalar(&self, s: Scalar, v: Valid) -> R<'a, ()> {
            match (s, v) {
                (Scalar::Int(_) | Scalar::Ptr(_), Valid::Ref) => check_range(s, self.target.ptr_bytes.bytes_u64(), layout::ValidRange { start: Some(1), end: None }),
                (Scalar::Int(_) | Scalar::Ptr(_), Valid::FnPtr) => self.validate_fn_ptr(s),
                (Scalar::Ptr(_), Valid::Num | Valid::Bool | Valid::Char) => Err(Stop::Refused(Refusal::PointerAsInt)),
                (Scalar::Int(x), Valid::Bool) if x > 1 => Err(Stop::Refused(Refusal::InvalidBool { value: x })),
                (Scalar::Int(x), Valid::Char) if !u32::try_from(x).is_ok_and(|n| char::from_u32(n).is_some()) => {
                    Err(Stop::Refused(Refusal::InvalidChar { value: x }))
                }
                (Scalar::Int(_), Valid::Bool | Valid::Char | Valid::Num | Valid::Any) | (Scalar::Ptr(_), Valid::Any) => Ok(()),
            }
        }

        pub(super) fn validate_metadata(&mut self, tail: PTy, meta: Scalar) -> R<'a, ()> {
            if matches!(self.node(tail)?, PNode::Slice(_) | PNode::Str) {
                return self.validate_scalar(meta, Valid::Num);
            }
            self.dyn_vtable(tail, meta)?;
            Ok(())
        }

        pub(super) fn dyn_vtable(&self, tail: PTy, meta: Scalar) -> R<'a, VtableRef> {
            let (principal, args, _) = self.vtable_predicate(tail)?;
            check_range(meta, self.target.ptr_bytes.bytes_u64(), layout::ValidRange { start: Some(1), end: None })?;
            let Scalar::Ptr(p) = meta else { return Err(Stop::Refused(Refusal::IntAsPointer)) };
            let named = self.vtable_at(p)?;
            let vt = named.vtable;
            if tail != named.object || (principal, args) != (vt.principal, vt.args) || vt.slot_mask.is_some() {
                return Err(malformed("trait-object metadata for a different vtable"));
            }
            Ok(vt)
        }

        /// Check the original allocation before redirecting self-references.
        /// A shared temporary can still hold cells writable by the interpreter.
        pub(super) fn require_writable(&mut self, pl: Place, size: u64) -> R<'a, ()> {
            let a = self.work.mem.get(pl.ptr()?.alloc)?;
            let loaded = a.loaded;
            let root = if let Some(root) = a.shared_root {
                root
            } else if a.mutable || a.mut_static {
                return Ok(());
            } else if let Origin::Static(item) = a.origin {
                self.static_type(item)?.ok_or(Stop::Refused(Refusal::WriteToImmutable))?
            } else {
                return Err(Stop::Refused(Refusal::WriteToImmutable));
            };
            if self.inside_cell(root, pl, size, loaded)? {
                return Ok(());
            }
            Err(Stop::Refused(Refusal::WriteToImmutable))
        }

        /// A single cell must cover the whole nonempty range. Keep offsets
        /// relative to each candidate, branching only at overlapping union
        /// fields. Their bytes cannot prove an inactive field's enum tag.
        fn inside_cell(&mut self, root: PTy, pl: Place, size: u64, loaded: bool) -> R<'a, bool> {
            let alloc = pl.ptr()?.alloc;
            let mut active_variant = Self::variant_reader(self.alloc);
            let mut pending = scratch_vec::<(PTy, u64, bool)>(self.alloc);
            let mut next = Some((root, pl.offset, loaded));
            let mut remaining = MOST_PARTS;
            while let Some((ty, offset, known)) = next.take().or_else(|| pending.pop()) {
                self.charge_steps(1)?;
                if remaining == 0 {
                    return Err(unsupported("more than 2^20 parts in a writable range check"));
                }
                remaining -= 1;
                if self.size_align(ty)?.0.checked_sub(offset).map_or(true, |available| size > available) {
                    continue;
                }
                let node = self.node(ty)?;
                if let PNode::Array(elem, n) = node {
                    let stride = self.size_align(elem)?.0;
                    if stride != 0 && offset / stride < self.len(n)? {
                        next = Some((elem, offset % stride, known));
                    }
                    continue;
                }
                let base = Place::of(Pointer { alloc, offset: pl.offset - offset });
                let (variant, fields, union) = match reflected_fields(node) {
                    ReflectedFields::Tuple(l) | ReflectedFields::Record(l) => (0, l.len, false),
                    ReflectedFields::Adt(key) => {
                        let attrs = self.world.repr(key).map_err(|m| layout::Stop::Need(m.item))?;
                        if attrs.hide_niche {
                            return Ok(true);
                        }
                        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                        match adt.kind {
                            AdtKind::Struct => (0, self.variant_fields(ty, 0)?, false),
                            AdtKind::Union => (0, self.variant_fields(ty, 0)?, true),
                            AdtKind::Enum => {
                                if !known {
                                    continue;
                                }
                                let count = u32::from_usize(adt.variants.len())
                                    .ok_or(malformed("too many enum variants"))?;
                                let (v, packed) = active_variant(self, base, ty, Some(key), count)?;
                                if packed {
                                    continue;
                                }
                                (v, self.variant_fields(ty, v)?, false)
                            }
                        }
                    }
                    ReflectedFields::None => {
                        let PNode::Union(l) = node else { continue };
                        if !known {
                            continue;
                        }
                        // Structural unions are tagged, unlike ADT unions.
                        let (v, packed) = active_variant(self, base, ty, None, l.len)?;
                        if packed {
                            continue;
                        }
                        (v, 1, false)
                    }
                };
                for f in 0..fields {
                    self.charge_steps(1)?;
                    let start = self.field_offset(ty, variant, f)?;
                    let Some(relative) = offset.checked_sub(start) else { continue };
                    let ft = self.field_ty(ty, variant, f)?;
                    if relative >= self.size_align(ft)?.0 {
                        continue;
                    }
                    if union {
                        if pending.len() >= remaining {
                            return Err(unsupported("more than 2^20 parts in a writable range check"));
                        }
                        with alloc = self.alloc { pending.try_push((ft, relative, false))?; }
                    } else {
                        next = Some((ft, relative, known));
                        break;
                    }
                }
            }
            Ok(false)
        }

        pub(super) fn variant_reader(alloc: Alloc<'a>) -> impl FnMut(&mut Self, Place, PTy, Option<ItemKey>, u32) -> R<'a, (u32, bool)> {
            // Reuse one discriminant table across adjacent elements of the same enum.
            let mut discrs = scratch_vec(alloc);
            let mut reads = scratch_vec(alloc);
            let mut previous = None;
            move |m: &mut Self, pl: Place, ty: PTy, key: Option<ItemKey>, count: u32| -> R<'a, (u32, bool)> {
                if count == 0 {
                    return Err(Stop::Refused(Refusal::Unreachable));
                }
                let (mut cx, lay) = m.cx();
                let tag = lay.tag(ty, &mut cx)?;
                // Layout consults written discriminants even when only one
                // variant survives. Keep their record dependencies as well.
                if previous != Some(ty) && (key.is_some() || tag.at.is_some()) {
                    if host_index(count) > MOST_PARTS {
                        return Err(unsupported("more than 2^20 discriminants to validate"));
                    }
                    m.charge_steps(u64::from(count))?;
                    discrs.clear();
                    if let Some(key) = key {
                        reads.clear();
                        discriminants_planted(m.world, m.target, key, count, |d| {
                            with alloc = alloc { discrs.try_push(d)?; }
                            Ok(())
                        }, &mut reads, m.alloc, m.plant)?;
                        for &id in reads.iter() {
                            m.read_add(id)?;
                        }
                    } else {
                        // A structural union's direct discriminants are its variant indices.
                        with alloc = alloc { discrs.try_extend_from_iter((0..count).map(i128::from))?; }
                    }
                    previous = Some(ty);
                }
                // A direct tag scans even a cached table. Limit the search to
                // affordable entries. A miss needs the whole table, so a
                // truncated miss reports fuel exhaustion before InvalidTag.
                // The table length caps this prefix at MOST_PARTS host indices.
                let available = usize::try_from(m.limits.steps.saturating_sub(m.steps).min(host_count(discrs.len())))
                    .map_err(malformed_integer("discriminant prefix exceeds host capacity"))?;
                let prefix = discrs.get(..available).ok_or(malformed("invalid discriminant prefix"))?;
                let mut comparisons = 0;
                let v = m.decode_tag(pl, tag.at, tag.ptr_variant(), |bits| {
                    let result = tag.variant(bits, prefix);
                    if tag.scans_discriminants() {
                        comparisons = match &result {
                            Ok(v) => u64::from(*v) + 1,
                            Err(_) => host_count(discrs.len()),
                        };
                    }
                    result
                });
                m.charge_steps(comparisons)?;
                let v = v?;
                if v >= count {
                    return Err(malformed("a variant outside its definition"));
                }
                Ok((v, tag.is_tbi()))
            }
        }

        /// A static's publication checks its declared subobjects. Follow only
        /// unambiguous fields, keeping the offset relative to the current type.
        /// Requiring the record for these addresses would create value cycles.
        fn declared_static(&mut self, pl: Place, ty: PTy) -> R<'a, bool> {
            if pl.alloc == NO_ALLOC {
                return Ok(false);
            }
            let a = self.work.mem.get(AllocId(pl.alloc))?;
            let Origin::Static(item) = a.origin else { return Ok(false) };
            if a.loaded && (a.mutable || a.mut_static || a.record_mutable) {
                return Ok(false);
            }
            let &(_, state) = self.work.statics.get(&item).ok_or(malformed("an unregistered static"))?;
            let mut cur = match state {
                // A byte load may precede the first request for layout.
                StaticLayout::Declared(t) | StaticLayout::Known(t, ..) => t,
                StaticLayout::Relocation => return Ok(false),
            };
            let mut offset = pl.offset;
            for _ in 0..MOST_PARTS {
                if offset == 0 && cur == ty && !pl.has_meta() {
                    return Ok(true);
                }
                self.charge_steps(1)?;
                let node = self.node(cur)?;
                if let PNode::Array(elem, n) = node {
                    let len = self.len(n)?;
                    if offset == 0 && pl.len_meta() == Some(len) && matches!(self.node(ty)?, PNode::Slice(t) if t == elem) {
                        return Ok(true);
                    }
                    let stride = self.size_align(elem)?.0;
                    if stride == 0 || offset / stride >= len {
                        return Ok(false);
                    }
                    offset %= stride;
                    cur = elem;
                    continue;
                }
                let fields = match reflected_fields(node) {
                    ReflectedFields::Tuple(l) | ReflectedFields::Record(l) => l.len,
                    ReflectedFields::Adt(key) => {
                        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                        if adt.kind != AdtKind::Struct {
                            return Ok(false);
                        }
                        let attrs = self.world.repr(key).map_err(|m| layout::Stop::Need(m.item))?;
                        if attrs.hide_niche || attrs.packed == Some(0) || attrs.wire_version.is_some() {
                            return Ok(false);
                        }
                        self.variant_fields(cur, 0)?
                    }
                    ReflectedFields::None => return Ok(false),
                };
                let mut child = None;
                for f in 0..fields {
                    self.charge_steps(1)?;
                    let start = self.field_offset(cur, 0, f)?;
                    if let Some(relative) = offset.checked_sub(start) {
                        let ft = self.field_ty(cur, 0, f)?;
                        if relative == 0 && ft == ty && !pl.has_meta() {
                            return Ok(true);
                        }
                        if relative < self.size_align(ft)?.0 {
                            child = Some((ft, relative));
                            break;
                        }
                    }
                }
                let Some((ft, relative)) = child else { return Ok(false) };
                cur = ft;
                offset = relative;
            }
            Err(unsupported("a static projection nested past the validity bound"))
        }

        fn validate_range(&mut self, pl: Place, ty: PTy, range: layout::ValidRange) -> R<'a, ()> {
            let size = self.range_size(ty)?;
            let value = self.read(pl.ptr()?, size)?;
            check_range(value, size, range)?;
            // Wrapping offsets preserve provenance even when the resulting
            // address could be zero. A NonZero wrapper needs a proof.
            if range.start == Some(1) && matches!(value, Scalar::Ptr(_))
                && self.guaranteed_cmp(value, Scalar::Int(0))? != 0
            {
                return Err(Stop::Refused(Refusal::PointerAsInt));
            }
            Ok(())
        }

        /// Layout narrows the first scalar of a pair. Follow transparent
        /// wrappers to distinguish a wide pointer from a 128-bit integer.
        fn range_size(&mut self, mut ty: PTy) -> R<'a, u64> {
            for _ in 0..MOST_PARTS {
                self.charge_steps(1)?;
                let fields = match self.repr(ty)? {
                    Repr::Scalar(n) => return Ok(n),
                    Repr::Pair(_) => return Ok(self.target.ptr_bytes.bytes_u64()),
                    Repr::Zst => return Err(unsupported("a scalar range on a zero-sized type")),
                    // Layout only admits a scalar or a wide pointer here. A
                    // smaller wrapper cannot contain two pointer words.
                    Repr::Mem(n) if n < 2 * self.target.ptr_bytes.bytes_u64() => return Ok(n),
                    Repr::Mem(_) => {
                        if let PNode::Pat(base, _) = self.node(ty)? {
                            ty = base;
                            continue;
                        }
                        if let PNode::Adt(key, _) = self.node(ty)? {
                            let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                            if adt.kind == AdtKind::Struct {
                                self.variant_fields(ty, 0)?
                            } else {
                                return Err(unsupported("a scalar range over a union or enum"));
                            }
                        } else if let PNode::Tuple(l) | PNode::Record(_, l) = self.node(ty)? {
                            l.len
                        } else {
                            return Err(unsupported("a scalar range over an aggregate"));
                        }
                    }
                };
                let mut first = None;
                for f in 0..fields {
                    self.charge_steps(1)?;
                    let ft = self.field_ty(ty, 0, f)?;
                    if self.field_offset(ty, 0, f)? == 0 && self.size_align(ft)?.0 != 0 {
                        first = Some(ft);
                        break;
                    }
                }
                ty = first.ok_or(unsupported("a scalar range without a leading scalar"))?;
            }
            Err(unsupported("a scalar range nested past the validity bound"))
        }

        fn publishes_read_only(&self, walk: &Walk, pl: Place) -> R<'a, bool> {
            Ok(matches!(walk, Walk::Publish) && self.held == Held::Copied
                && pl.alloc != NO_ALLOC
                && !matches!(self.work.mem.get(pl.ptr()?.alloc)?.origin, Origin::Static(_)))
        }

        /// Follow safe references iteratively. Only reference edges can close a
        /// cycle. Place includes metadata, and a shared visit cannot discharge
        /// an exclusive visit to the same bytes.
        fn validate_parts(&mut self, root: Pointer, ty: PTy, walk: Walk) -> R<'a, ()> {
            self.ensure_loaded(root.alloc)?;
            let mut todo = scratch_vec::<(Place, PTy, bool)>(self.alloc);
            let mut seen = HashSet::new_in(self.alloc);
            let mut first = Some((Place::of(root), ty, false));
            self.charge_steps(1)?;
            // Charge before expanding the worklist or scanning bytes. The local
            // bound still limits a single walk even with ample fuel left.
            let mut remaining = MOST_PARTS;
            let mut charge = |m: &mut Self, n: u64| -> R<'a, ()> {
                let count = usize::try_from(n).map_err(|_| unsupported("validation count exceeds host capacity"))?;
                remaining = remaining.checked_sub(count)
                    .ok_or(unsupported("a value with more than 2^20 parts to validate"))?;
                m.charge_steps(n)
            };
            // The completed initializer supplies the bytes for every deferred
            // projection. Share the publication walk's cycle detection and fuel.
            if let Walk::Publish = walk {
                let mut next = 0;
                while let Some(&(mut pl, target, shared)) = self.work.deferred.get_index(next) {
                    charge(self, 1)?;
                    pl.alloc = root.alloc.0;
                    let visit = (pl, target, shared);
                    seen.try_reserve(1)?;
                    seen.insert(visit);
                    with alloc = self.alloc { todo.try_push(visit)?; }
                    next += 1;
                }
            }
            let mut active_variant = Self::variant_reader(self.alloc);
            // Scalar roots need no stack allocation.
            while let Some((pl, ty, shared)) = first.take().or_else(|| todo.pop()) {
                // Check on pop so a validated vtable can first expose its
                // concrete type. Self-references already point at the root.
                if self.declared_static(pl, ty)? {
                    continue;
                }
                let node = self.node(ty)?;
                let (variant, fields) = match node {
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) => {
                        let info = self.tyinfo(ty)?;
                        let s = self.read(pl.ptr()?, info.size)?;
                        self.validate_scalar(s, info.valid)?;
                        match node {
                            PNode::Int(IntTy::Bits(w)) => {
                                let width = u32::from(w.get());
                                let storage = scalar_bits(info.size)?;
                                if width > storage {
                                    return Err(malformed("a signed integer wider than its storage"));
                                }
                                let max = u128::from_ne_bytes(smax(width).to_ne_bytes());
                                // The negative endpoint is its two's-complement storage pattern.
                                let min = mask(u128::from_ne_bytes(smin(width).to_ne_bytes()), storage);
                                check_range(s, info.size, layout::ValidRange { start: Some(min), end: Some(max) })?;
                            }
                            PNode::Uint(UintTy::Bits(w)) => {
                                let width = u32::from(w.get());
                                if width > scalar_bits(info.size)? {
                                    return Err(malformed("an unsigned integer wider than its storage"));
                                }
                                let max = umax(width);
                                check_range(s, info.size, layout::ValidRange { start: Some(0), end: Some(max) })?;
                            }
                            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) => {}
                            PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                            | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
                            | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                            | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
                            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                            | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                            | PNode::Foreign(..) => {}
                        }
                        continue;
                    }
                    PNode::Never => return Err(Stop::Refused(Refusal::Unreachable)),
                    PNode::FnDef(..) => (0, 0),
                    PNode::FnPtr(..) => {
                        let data = self.read(pl.ptr()?, self.target.ptr_bytes.bytes_u64())?;
                        self.validate_fn_ptr(data)?;
                        continue;
                    }
                    PNode::Ref(..) | PNode::Ptr(..) => {
                        let value = self.load(pl, ty)?;
                        if let PNode::Ref(mutbl, target) = node {
                            let mut referent = self.deref(value)?;
                            // A copied constant's local allocations become read-only.
                            // A named static retains its own storage and mutability.
                            if mutbl == Mutbl::Mut && self.publishes_read_only(&walk, referent)?
                                && self.reference_access(referent, target, 0)? != 0
                            {
                                return Err(Stop::Refused(Refusal::WriteToImmutable));
                            }
                            // A self-projection reads the completed initializer,
                            // even though its record cannot yet exist. Redirect
                            // only the walk, preserving the static relocation.
                            if let Held::Static(item) = self.held {
                                if self.work.statics.get(&item).is_some_and(|&(id, _)| id.0 == referent.alloc) {
                                    match walk {
                                        Walk::Transmute => {
                                            charge(self, 1)?;
                                            self.work.mem.mark_escaped(AllocId(referent.alloc));
                                            if let Some(Scalar::Ptr(p)) = referent.meta() {
                                                self.work.mem.mark_escaped(p.alloc);
                                            }
                                            with alloc = self.work.mem.storage() {
                                                self.work.deferred.try_insert((referent, target, mutbl == Mutbl::Not))?;
                                            }
                                            if self.work.deferred.len() > MOST_PARTS {
                                                return Err(unsupported("more than 2^20 deferred static projections"));
                                            }
                                            continue;
                                        }
                                        Walk::Publish => referent.alloc = root.alloc.0,
                                    }
                                }
                            }
                            let visit = (referent, target, mutbl == Mutbl::Not);
                            seen.try_reserve(1)?;
                            if seen.insert(visit) {
                                charge(self, 1)?;
                                with alloc = self.alloc { todo.try_push(visit)?; }
                            }
                        }
                        continue;
                    }
                    PNode::Str => {
                        let len = pl.len_meta().ok_or(malformed("a str without length metadata"))?;
                        if len != 0 {
                            charge(self, len)?;
                            let ptr = self.loaded_ptr(pl)?;
                            let bytes = self.work.mem.read_bytes(ptr, len)?;
                            core::str::from_utf8(bytes).map_err(|_| malformed("invalid UTF-8 in a str"))?;
                        }
                        continue;
                    }
                    PNode::Dynamic(_) => {
                        let Some(meta) = pl.meta() else { return Err(malformed("a dyn value without a vtable")) };
                        let concrete = self.dyn_vtable(ty, meta)?.concrete;
                        charge(self, 1)?;
                        let mut data = pl;
                        data.drop_meta();
                        with alloc = self.alloc { todo.try_push((data, concrete, shared))?; }
                        continue;
                    }
                    PNode::Array(elem, _) | PNode::Slice(elem) => {
                        let len = if let PNode::Array(_, n) = node {
                            self.len(n)?
                        } else {
                            pl.len_meta().ok_or(malformed("a slice without length metadata"))?
                        };
                        if len == 0 {
                            self.layout_access(pl, 0, 0)?;
                            continue;
                        }
                        let stride = self.size_align(elem)?.0;
                        // A valid full extent bounds every k * stride below. ZST
                        // lengths impose no byte offset even at u64::MAX.
                        let size = len.checked_mul(stride).ok_or(malformed("a sequence larger than isize::MAX"))?;
                        self.check_extent(size, 0)?;
                        let count = if stride == 0 { 1 } else { len };
                        charge(self, count)?;
                        for k in (0..count).rev() {
                            with alloc = self.alloc { todo.try_push((self.place_offset(pl, k * stride, None)?, elem, shared))?; }
                        }
                        continue;
                    }
                    PNode::Tuple(l) | PNode::Record(_, l) => (0, l.len),
                    PNode::Union(l) => {
                        let (v, is_tbi) = active_variant(self, pl, ty, None, l.len)?;
                        if is_tbi {
                            let ft = self.field_ty(ty, v, 0)?;
                            if self.size_align(ft)?.0 != 0 {
                                return Err(unsupported("validity of a packed tagged-pointer union payload"));
                            }
                        }
                        (v, 1)
                    }
                    PNode::Adt(key, _) => {
                        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                        match adt.kind {
                            AdtKind::Union => {
                                let size = self.size_align(ty)?.0;
                                self.layout_access(pl, size, 0)?;
                                // Untagged unions have no active field to follow.
                                if shared && size != 0 && self.publishes_read_only(&walk, pl)? && self.interior_mut(ty)? {
                                    return Err(Stop::Refused(Refusal::WriteToImmutable));
                                }
                                continue;
                            }
                            AdtKind::Struct => {
                                let attrs = self.world.repr(key).map_err(|m| layout::Stop::Need(m.item))?;
                                // The same primitive marker as Freeze. The enclosing
                                // reference already proved extent and alignment. Only a
                                // shared borrow makes the cell's contents opaque.
                                if shared && attrs.hide_niche {
                                    // Check actual cells, including those behind dyn tails.
                                    // Empty slices and inactive variants contain no cells.
                                    if self.publishes_read_only(&walk, pl)? && self.reference_access(pl, ty, 0)? != 0 {
                                        return Err(Stop::Refused(Refusal::WriteToImmutable));
                                    }
                                    continue;
                                }
                                let fields = self.variant_fields(ty, 0)?;
                                if !attrs.transparent && (attrs.packed == Some(0) || attrs.wire_version.is_some()) {
                                    for f in 0..fields {
                                        self.charge_steps(1)?;
                                        let ft = self.field_ty(ty, 0, f)?;
                                        if matches!(self.node(ft)?, PNode::Int(IntTy::Bits(_)) | PNode::Uint(UintTy::Bits(_))) {
                                            return Err(unsupported("validity of a bit-packed struct"));
                                        }
                                    }
                                }
                                let range = self.world.valid_range(key).map_err(|m| layout::Stop::Need(m.item))?;
                                if range.start.is_some() || range.end.is_some() {
                                    self.validate_range(pl, ty, range)?;
                                }
                                (0, fields)
                            }
                            AdtKind::Enum => {
                                let count = u32::from_usize(adt.variants.len())
                                    .ok_or(malformed("too many enum variants"))?;
                                let (v, is_tbi) = active_variant(self, pl, ty, Some(key), count)?;
                                let fields = self.variant_fields(ty, v)?;
                                if is_tbi && fields > 0 {
                                    return Err(unsupported("validity of a packed tagged-pointer enum payload"));
                                }
                                (v, fields)
                            }
                        }
                    }
                    PNode::Pat(base, ranges) => {
                        let view = self.ground.view();
                        let values = type_list(view, ranges).ok_or(malformed("a pattern past the ground table"))?;
                        let &[lo, hi] = values else { return Err(unsupported("validity of a pattern other than one range")) };
                        let (PNode::ConstValue { bits: start, .. }, PNode::ConstValue { bits: end, .. }) = (self.node(lo)?, self.node(hi)?) else {
                            return Err(unsupported("validity of a non-range pattern"));
                        };
                        self.validate_range(pl, base, layout::ValidRange { start: Some(start), end: Some(end) })?;
                        charge(self, 1)?;
                        with alloc = self.alloc { todo.try_push((pl, base, shared))?; }
                        continue;
                    }
                    PNode::Closure { .. } => {
                        if self.size_align(ty)?.0 == 0 {
                            (0, 0)
                        } else {
                            return Err(unsupported("validity of a closure whose captures hold bytes"));
                        }
                    }
                    PNode::Future(..) | PNode::Coroutine { .. } | PNode::OutRef(..)
                    | PNode::Param(..) | PNode::Alias { .. }
                    | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                    | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {
                        return Err(unsupported("validity of an opaque, unsized or non-value type"));
                    }
                };
                self.layout_access(pl, 0, 0)?;
                charge(self, u64::from(fields))?;
                for f in (0..fields).rev() {
                    let ft = self.field_ty(ty, variant, f)?;
                    let off = self.field_offset(ty, variant, f)?;
                    with alloc = self.alloc { todo.try_push((self.field_place(pl, off, f + 1 == fields)?, ft, shared))?; }
                }
            }
            Ok(())
        }
    }
}

#[cfg(test)]
impl<A: Allocator + Copy> Codes<A> {
    pub(crate) fn alloc_count(&self) -> usize {
        self.work.mem.alloc_count()
    }
}

/// `value_of` with a planted bug, for the tests' controls.
#[cfg(test)]
pub(crate) fn value_of_planted<'a, W: ConstWorld, L: Layout, A: Allocator + Copy>(
    world: &W,
    layout: &mut L,
    codes: &mut Codes<A>,
    item: ItemKey,
    ground: &mut PortableTys<'_>,
    plant: Plant,
    alloc: Alloc<'a>,
) -> Result<Outcome<'a>, ConstError<'a>> {
    let Codes { table, work } = codes;
    let target = evaluation_target(layout, item)?;
    let mut m = Machine::new(world, layout, target, ground, Limits::DEFAULT, alloc, work);
    m.plant = plant;
    let out = m.evaluate(table, item, List::EMPTY);
    let at = m.at;
    match out {
        Ok(record) => Ok(Answer::Done(record)),
        Err(Stop::Need(n)) => Ok(Answer::Need(n)),
        Err(Stop::Refused(refusal)) => Err(ConstError { constant: item, at, refusal }),
    }
}

#[cfg(test)]
#[test]
fn vtable_projection_names_do_not_overlap_trait_keys() -> Result<(), blaze_typeck::CheckError> {
    let world = crate::fixture::World::new();
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layout = crate::Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    let concrete = ground.intern(PNode::Bool)?;
    let principal = ground.intern(PNode::ExTrait(ItemKey(7), List::EMPTY))?;
    let mut object = |trait_, name| {
        let proj = ground.intern(PNode::ExProj { trait_, name, args: List::EMPTY, term: concrete })?;
        ground.dynamic(&[principal, proj])
    };
    // Both packed payloads used to be (3 << 64) + 9.
    let a = object(ItemKey((1u128 << 64) + 9), Name(2))?;
    let b = object(ItemKey((2u128 << 64) + 9), Name(1))?;
    let target = TargetLayout::new(PtrBytes::B8);
    let mut machine = Machine::new(&world, &mut layout, target, &mut ground, Limits::DEFAULT, alloc, &mut codes.work);
    let Ok(first) = machine.const_vtable(concrete, a) else { panic!("expected a projection vtable") };
    let Ok(second) = machine.const_vtable(concrete, b) else { panic!("expected a projection vtable") };
    assert_ne!(first.key, second.key);
    Ok(())
}

#[cfg(test)]
#[test]
fn a_principal_vtable_cannot_prove_other_existential_predicates() -> Result<(), blaze_typeck::CheckError> {
    let world = crate::fixture::World::new();
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layout = crate::Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    let concrete = ground.intern(PNode::Bool)?;
    let principal = ItemKey(7);
    let tr = ground.intern(PNode::ExTrait(principal, List::EMPTY))?;
    let auto = ground.intern(PNode::ExAuto(ItemKey(8)))?;
    let proj = ground.intern(PNode::ExProj {
        trait_: principal, name: Name(1), args: List::EMPTY, term: concrete,
    })?;
    let mut object = |predicates: &[PTy]| {
        let list = ground.intern_list(predicates)?;
        ground.intern(PNode::Dynamic(list))
    };
    let plain = object(&[tr])?;
    let auto_only = object(&[auto])?;
    let with_auto = object(&[tr, auto])?;
    let with_proj = object(&[tr, proj])?;
    let target = TargetLayout::new(PtrBytes::B8);
    let mut machine = Machine::new(&world, &mut layout, target, &mut ground, Limits::DEFAULT, alloc, &mut codes.work);
    let Ok(named) = machine.const_vtable(concrete, plain) else { panic!("expected a principal vtable") };
    let Ok(ptr) = machine.vtable_ptr(named) else { panic!("expected a registered vtable") };
    let meta = Scalar::Ptr(ptr);
    assert!(matches!(machine.dyn_vtable(plain, meta), Ok(vt) if vt == named.vtable));
    assert!(matches!(machine.object_principal(auto_only), Ok(None)));
    assert!(matches!(machine.dyn_vtable(auto_only, meta), Err(Stop::Refused(Refusal::Unsupported {
        what: "a trait object without a principal trait",
    }))));
    for ty in [with_auto, with_proj] {
        assert!(matches!(machine.dyn_vtable(ty, meta), Err(Stop::Refused(Refusal::Malformed {
            what: "trait-object metadata for a different vtable",
        }))));
        let Ok(bounded) = machine.const_vtable(concrete, ty) else { panic!("expected a bounded vtable") };
        let Ok(p) = machine.vtable_ptr(bounded) else { panic!("expected a distinct vtable") };
        assert!(matches!(machine.dyn_vtable(ty, Scalar::Ptr(p)), Ok(vt) if vt == named.vtable));
        assert!(machine.dyn_vtable(plain, Scalar::Ptr(p)).is_err());
    }

    // Reload with no live vtable registrations. A raw pointer may have a
    // null data word, so only its metadata needs a relocation here.
    let ty = machine.ground.intern(PNode::Ptr(Mutbl::Not, with_auto))?;
    let Ok(bounded) = machine.const_vtable(concrete, with_auto) else { panic!("expected a bounded vtable") };
    let Ok(p) = machine.vtable_ptr(bounded) else { panic!("expected a registered vtable") };
    let value = Val::Pair(Pair::of(Scalar::Int(0), Scalar::Ptr(p)));
    let Ok(checked) = machine.validate_value(value, ty) else { panic!("expected a valid raw pointer") };
    let key = RecordKey(ContentId([1; 32]));
    let Ok(mut record) = machine.intern(key, checked) else { panic!("expected a pointer record") };
    machine.work.reset(Limits::DEFAULT.memory);
    let Ok(root) = machine.decode(&record, None) else { panic!("expected a decoded pointer") };
    let Ok(meta) = machine.work.mem.read(Pointer { alloc: root, offset: PTR }, PTR) else {
        panic!("expected decoded vtable metadata");
    };
    assert!(matches!(machine.dyn_vtable(with_auto, meta), Ok(vt) if vt == named.vtable));
    assert!(machine.dyn_vtable(with_proj, meta).is_err());

    record.vtables.push(bounded);
    machine.work.reset(Limits::DEFAULT.memory);
    assert!(matches!(machine.decode(&record, None), Err(Stop::Refused(Refusal::Malformed {
        what: "a record with unsorted or duplicate vtable keys",
    }))));
    record.vtables.truncate(1);
    record.vtables[0].object = with_proj;
    machine.work.reset(Limits::DEFAULT.memory);
    assert!(matches!(machine.decode(&record, None), Err(Stop::Refused(Refusal::Malformed {
        what: "a record's vtable key disagrees with its object",
    }))));
    Ok(())
}

#[cfg(test)]
#[test]
fn record_readers_reject_invalid_masks_layout_and_metadata_order() -> Result<(), blaze_typeck::CheckError> {
    // A relocation can carry an arbitrary offset, including one whose
    // exclusive end cannot be represented by the host.
    assert!(matches!(word(&[0; 8], u64::MAX, 8), Err(Stop::Refused(Refusal::Malformed { .. }))));
    assert!(matches!(word(&[0; 8], 1, 8), Err(Stop::Refused(Refusal::Malformed { .. }))));
    assert!(matches!(word(&[0; 4], 1, 4), Err(Stop::Refused(Refusal::Malformed { .. }))));
    assert!(matches!(word(&[0x34, 0x12, 0, 0, 1, 2, 3, 4], 0, 4), Ok(0x1234)));
    let mut world = crate::fixture::World::new();
    let item = world.konst("LEN", "usize", "42");
    world.assert_build();
    let alloc = blaze_own::testing::heap().alloc();
    let mut ground = PortableTys::new_in(alloc);
    let mut layout = crate::Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    let result = eval_len(&world, &mut layout, &mut codes, item, &mut ground, Limits::DEFAULT, alloc);
    let Ok(Answer::Done((42, mut record))) = result else { panic!("expected a length of 42") };

    let target = TargetLayout::new(PtrBytes::B8);
    let mut machine = Machine::new(&world, &mut layout, target, &mut ground, Limits::DEFAULT, alloc, &mut codes.work);
    for second in [ItemKey(1), ItemKey(2)] {
        record.mut_statics.clear();
        record.mut_statics.push(ItemKey(2));
        record.mut_statics.push(second);
        assert!(matches!(machine.decode(&record, None), Err(Stop::Refused(Refusal::Malformed { .. }))));
    }
    record.mut_statics.clear();
    let align = record.data.allocs[0].align;
    record.data.allocs[0].align = blaze_build::data::MOST_ALIGN + 1;
    assert!(matches!(machine.decode(&record, None), Err(Stop::Refused(Refusal::Malformed { .. }))));
    record.data.allocs[0].align = align;
    let instance = Instance { item, args: List::EMPTY };
    for byte in [2, 1] {
        record.fns.push(ConstFn { key: InstanceKey(ContentId([byte; 32])), instance });
    }
    assert!(matches!(machine.decode(&record, None), Err(Stop::Refused(Refusal::Malformed {
        what: "a record with unsorted or duplicate function keys",
    }))));
    record.fns.clear();
    let ty = machine.ground.intern(PNode::Bool)?;
    let id = ConstTypeId { bits: 1, target: TypeIdTarget::Ty(ty) };
    record.type_ids.push(id);
    record.type_ids.push(id);
    assert!(matches!(machine.decode(&record, None), Err(Stop::Refused(Refusal::Malformed {
        what: "a record with unsorted or duplicate type ids",
    }))));
    assert!(machine.work.type_ids.is_empty());
    record.init_masks[0][0] = 0x7f;
    assert_eq!(len_of(&record, PtrBytes::B8), Err(Refusal::Uninit { offset: 7 }));
    assert!(matches!(len_of(&record, PtrBytes::B4), Err(Refusal::Malformed { .. })));
    record.data.allocs[0].bytes.truncate(4);
    record.data.allocs[0].bytes.copy_from_slice(&[1, 2, 3, 0x80]);
    record.init_masks[0][0] = 0xf;
    assert_eq!(len_of(&record, PtrBytes::B4), Ok(0x8003_0201));
    record.init_masks[0][0] = 0x7;
    assert_eq!(len_of(&record, PtrBytes::B4), Err(Refusal::Uninit { offset: 3 }));
    record.init_masks[0].clear();
    assert!(matches!(len_of(&record, PtrBytes::B4), Err(Refusal::Malformed { .. })));
    record.init_masks.clear();
    assert!(matches!(len_of(&record, PtrBytes::B4), Err(Refusal::Malformed { .. })));
    record.data.allocs.clear();
    assert!(matches!(crate::fixture::int_of(&record), Err(Refusal::Malformed { .. })));
    Ok(())
}
