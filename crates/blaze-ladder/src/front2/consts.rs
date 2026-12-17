//! Constants in front2: the constant evaluator's world ([`ConstWorld`], blaze-consteval) over
//! front2's records. A constant's body is lowered by [`lower_fn`] (a member's by
//! [`lower_member`]) and checked by [`check_body`], the same loop as any fn's body, then
//! evaluated by `value_of` under a [`Settle`] work list (no recursion): a body the evaluation
//! lacks (`NeedKind::Body`) is checked first, a constant it reads (`NeedKind::Value`) evaluated
//! first; a cycle of constants is the evaluator's typed `Cycle` refusal naming each one.
//!
//! A called fn is what its signature and the names library say ([`FnKind`]): a tuple ctor from
//! the store's ctor rows; a fn `#[lang]` names as one of core's panic entries is `Panic`; a fn
//! marked `#[rustc_intrinsic]` is `Intrinsic(Which::named(name))` (an unknown name is
//! [`ConstFail::UnknownIntrinsic`] naming it). For ordinary functions the caller's edition
//! selects explicit const qualification or the callee's effect and capability bounds.
//! [`ConstWorld::resolve`] selects trait functions and associated constants at ground
//! arguments through the checker's solver (const_select.rs, through
//! `blaze_typeck::resolve_instance`: the impl's definition at the impl's arguments, or the
//! trait's default); what that selection needs made is made and the step evaluated again.
//! An ADT's layout (`size_of::<S>()`) reads the store's row of the ADT ([`LayoutFacts::adt`]);
//! a row not made yet is made when the layout asks for it ([`adt_row`]): never a guessed
//! layout.

use std::alloc::Global;
use std::borrow::Cow;
use std::boxed::Box;
use std::format;
use std::string::String;
use std::vec::Vec;

use blaze_build::layout::LayoutArch;
use blaze_consteval::{
    ConstError, ConstRecord, ConstWorld, FnKind, LayoutFacts, Layouts, Lits, Missing as LayoutMissing, NeedKind, Refusal, ReprAttrs, Settle, Typed,
    ValidRange,
};
use blaze_consteval::{Answer, Codes, Limits, Need, RecordKey, value_of};
use blaze_driver::diag_witness::Witness;
use blaze_driver::world_hooks::ConstCallDecision;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_id::ItemKey as LibKey;
use blaze_ids::{ContentId, Hasher};
use blaze_ty::{PtrBytes, TargetLayout};
use blaze_scope::body_macros::Prepares;
use blaze_typeck::zir::{Refused, TypeckBody};
use blaze_zir::body::{TextAt, ZirBodyView};
use blaze_own::Alloc;
use super::source::NamesSource;
use blaze_typeck as tc;
use crate::front_words::integer_suffix;
use blaze_typeck::{Checked, ExprId, Fetch, ItemKey, List, Missing, PatId, PortableTys, Range};

use super::body::{BodyError, lower_fn, lower_member};
use super::check::{CheckFail, Records, check_body};
use super::heads::{HeadError, Infrastructure, Store};
use super::index::Index;
use super::keys::Keys;
use super::spell::Spelling;
use super::types::Why;

/// How deep constants may need each other (rule 18).
pub const MOST_NEEDS: u32 = 256;

/// The most evaluation steps (one `value_of` or one body checked) for one constant: past this
/// the needs do not settle (rule 18).
pub const MOST_STEPS: u32 = 4096;

/// Array types and repeat expressions share the evaluator's target-usize
/// conversion. A symbolic parameter stays a ConstParam until substitution.
pub(super) fn concrete_length<'n>(
    names: impl NamesSource<'n>, module: LibKey, bits: u128, at: blaze_surface::Range, alloc: Alloc<'_>,
) -> Result<u128, Why> {
    use blaze_consteval::comptime_types::UnifiedComptimeArg;
    // Small lengths are valid even in a synthetic unit with empty cfg.
    // A malformed target must still be reported.
    let target = super::optional_target_layout(names, module).map_err(|why| Why::Unsupported(why, at))?;
    if bits <= u128::from(u32::MAX) {
        return Ok(bits);
    }
    let layout = target.ok_or(Why::Unsupported("missing `target_pointer_width` in crate cfg", at))?;
    let overflow = || Why::Program(format!("array length `{bits}` overflows `usize` ({} bits)", layout.ptr_bits()).into_boxed_str(), at);
    let value = i128::try_from(bits).map_err(|_| overflow())?;
    let expr = blaze_ty::LinearConstExpr::constant(value, alloc);
    let arg = UnifiedComptimeArg::eval_array_len(&expr, &[], layout).map_err(|_| overflow())?;
    let UnifiedComptimeArg::Value(value) = arg else {
        return Err(Why::Unsupported("a non-scalar concrete array length", at));
    };
    Ok(value.bits)
}

/// A deliberately bounded subset of head constants. Only successful operations
/// on concrete primitives can bypass checking. The normal evaluator owns all
/// diagnostics (including invalid suffixes, overflow and division by zero).
pub(super) fn primitive_bits(text: &str, ty: tc::PNode) -> Option<u128> {
    use blaze_consteval::arith::{Plant, int_binop, int_info};
    use tc::{BinOp, PNode};

    if text.len() > 128 || (ty != PNode::Char && !text.is_ascii()) {
        return None;
    }
    let text = ungroup(text);
    if ty == PNode::Bool {
        return match text {
            "true" | "!false" => Some(1),
            "false" | "!true" => Some(0),
            _ => None,
        };
    }
    if ty == PNode::Char {
        return text.starts_with('\'').then(|| crate::front_words::int_value(text))?;
    }
    let (bits, signed) = int_info(ty)?;
    // At most one binary operation. Each side must independently consume
    // a complete literal, so there is no precedence or associativity guess.
    let Some((at, _)) = text.bytes().enumerate().skip(1).find(|&(_, b)| b"+-*/%<>&|^".contains(&b)) else {
        return integer_operand(text, ty);
    };
    let (left, rest) = (text.get(..at)?, text.get(at..)?);
    let (op, len) = match rest.as_bytes() {
        [b'<', b'<', ..] => (BinOp::Shl, 2),
        [b'>', b'>', ..] => (BinOp::Shr, 2),
        [b'+', ..] => (BinOp::Add, 1),
        [b'-', ..] => (BinOp::Sub, 1),
        [b'*', ..] => (BinOp::Mul, 1),
        [b'/', ..] => (BinOp::Div, 1),
        [b'%', ..] => (BinOp::Rem, 1),
        [b'&', ..] => (BinOp::BitAnd, 1),
        [b'|', ..] => (BinOp::BitOr, 1),
        [b'^', ..] => (BinOp::BitXor, 1),
        _ => return None,
    };
    let right = ungroup(rest.get(len..)?);
    let rhs = if matches!(op, BinOp::Shl | BinOp::Shr) {
        integer_suffix(right).map_or(PNode::Int(tc::IntTy::I32), |(_, ty)| ty)
    } else {
        ty
    };
    let a = integer_operand(left, ty)?;
    let b = integer_operand(right, rhs)?;
    // Even 0 << 32 and 0 >> 32 are invalid on a 32-bit target. The
    // evaluator's arithmetic works on 64-bit pointer integers, but the
    // record's byte width is determined by the defining crate.
    if matches!(op, BinOp::Shl | BinOp::Shr) && b >= 32 && is_pointer_int(ty) {
        return None;
    }
    match int_binop(op, a, b, bits, signed, int_info(rhs)?, Plant::None) {
        Ok(value) => portable_bits(ty, value),
        Err(_) => None, // rerun with the source span and the evaluator's diagnostic
    }
}

fn ungroup(text: &str) -> &str {
    let mut s = text.trim();
    // Do not peel the two independent groups of `(1) + (2)`.
    for _ in 0..8 {
        let Some(inner) = s.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else { break };
        let mut depth = 0i32;
        for b in inner.bytes() {
            depth += i32::from(b == b'(') - i32::from(b == b')');
            if depth < 0 { return s; }
        }
        if depth != 0 { return s; }
        s = inner.trim();
    }
    s
}

fn integer_magnitude(text: &str, ty: tc::PNode) -> Option<u128> {
    let digits = match integer_suffix(text) {
        Some((digits, suffix)) if suffix == ty => digits,
        Some(_) => return None,
        None => text,
    };
    crate::front_words::int_value(digits)
}

/// A cast names a type. Resolve it for this owner even when another head
/// wrote the same expression. Hygiene, local scopes and aliases require the
/// full checker. Only a single literal (possibly signed) may precede `as`.
pub(super) fn literal_cast<'n, S: NamesSource<'n>>(names: S, ask: &super::anon::Ask) -> Option<u128> {
    use crate::resolve::{Kind, Ns, Paths};
    use blaze_consteval::arith::num_cast;
    if ask.text.len() > 128 || !ask.text.is_ascii() || !matches!(ask.ty, tc::PNode::Int(_) | tc::PNode::Uint(_)) {
        return None;
    }
    let (input, target) = ungroup(&ask.text).split_once(" as ")?;
    let target = target.trim();
    if super::anon::prim_name(ask.ty)? != target
        || super::keys::anon_const_key(super::keys::checker_of(ask.module), &ask.name) != super::keys::checker_of(ask.need)
        || ask.body.is_some() || ask.self_ty.is_some()
    {
        return None;
    }
    let input = ungroup(input);
    let from = integer_suffix(input).map_or(tc::PNode::Int(tc::IntTy::I32), |(_, ty)| ty);
    let value = integer_operand(input, from)?;
    let Ok(found) = (Paths { names }).path(ask.module, false, &[target], Ns::Type) else { return None };
    if !matches!(found.kind, Kind::Builtin(name) if name == target) {
        return None;
    }
    match num_cast(from, ask.ty, value) {
        Ok(value) => portable_bits(ask.ty, value),
        Err(_) => None, // Let the checked body report the cast refusal.
    }
}

pub(super) fn is_pointer_int(ty: tc::PNode) -> bool {
    matches!(ty, tc::PNode::Int(tc::IntTy::Isize) | tc::PNode::Uint(tc::UintTy::Usize))
}

/// Only memoize values with identical validity and bits at both pointer
/// widths. Check each operand too, before a later operation can hide a
/// too-large literal, signed overflow, or width-dependent complement.
fn portable_bits(ty: tc::PNode, value: u128) -> Option<u128> {
    if is_pointer_int(ty) {
        let signed = matches!(ty, tc::PNode::Int(_));
        if value > (u128::from(u32::MAX) >> u32::from(signed)) {
            return None;
        }
    }
    Some(value)
}

fn literal_max(bits: u32, signed: bool) -> u128 {
    blaze_consteval::arith::mask(u128::MAX, bits - u32::from(signed))
}

fn integer_operand(text: &str, ty: tc::PNode) -> Option<u128> {
    use blaze_consteval::arith::{int_info, mask};
    let text = ungroup(text);
    let (bits, signed) = int_info(ty)?;
    let neg = text.starts_with('-');
    let invert = text.starts_with('!');
    let literal = if neg || invert { ungroup(text.get(1..)?) } else { text };
    if !literal.as_bytes().first()?.is_ascii_digit() {
        return None;
    }
    let value = integer_magnitude(literal, ty)?;
    let max = literal_max(bits, signed);
    if neg {
        if !signed || value > max + 1 { return None; }
        return portable_bits(ty, mask(value.wrapping_neg(), bits));
    }
    if value > max { return None; }
    portable_bits(ty, value)?;
    portable_bits(ty, if invert { mask(!value, bits) } else { value })
}

/// A failed source read or an index outside the literal table's u32 domain.
#[derive(Debug)]
enum LiteralError {
    Source(TextAt),
    Overflow(blaze_own::blaze_int::Narrowed),
}

impl LiteralError {
    fn in_body(self, body: &super::body::Body<'_>) -> ConstFail {
        let item = body.owner;
        let error = match self {
            Self::Source(cause) => HeadError::infrastructure(body.item, Infrastructure::BodySource { item: body.item, cause }),
            Self::Overflow(cause) => return ConstFail::body_table(item, tc::CheckError::Limit(tc::Limit::Narrowed(cause))),
        };
        ConstFail::Body { item, error: BodyError::Head { item: body.item, error } }
    }
}

/// The first failure encountered while preparing a body for interpretation.
pub enum RequiredBodyCause {
    Lower(BodyError),
    Spelling(Why),
    Check(CheckFail),
    Diagnostic(Box<str>),
    Literal,
}

// The body task prints its verdict through Debug. Use the checker's diagnostic
// rendering there too, including the Rust error code, item and range.
impl core::fmt::Debug for RequiredBodyCause {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self, f)
    }
}

impl core::fmt::Display for RequiredBodyCause {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Lower(error) => write!(f, "{error}"),
            Self::Spelling(why) => write!(f, "spelling the body's names: {why:?}"),
            Self::Check(error) => write!(f, "{error}"),
            Self::Diagnostic(code) => write!(f, "the body has the error {code}"),
            Self::Literal => write!(f, "a literal's spelling is missing from the lowered body"),
        }
    }
}

/// Why a constant has no value.
#[derive(Debug)]
pub enum ConstFail {
    /// Checking a body demanded by this anonymous constant stopped. The
    /// expression is quoted source. The original failure retains its type.
    RequiredBody {
        constant: ItemKey,
        expression: blaze_typeck::zir::GapText,
        needed: ItemKey,
        shown: Option<Box<str>>,
        cause: RequiredBodyCause,
    },
    /// A body the evaluation needs could not be lowered.
    Body { item: ItemKey, error: BodyError },
    /// Its names could not be spelled for the check.
    Spelling { item: ItemKey, why: Why },
    /// A body the evaluation needs did not check.
    Check { item: ItemKey, error: CheckFail },
    /// The body checked with an error of the program (the checker's diagnostic code).
    Diag { item: ItemKey, code: Box<str> },
    /// A literal's written text could not be read back from the lowering.
    Literal { item: ItemKey },
    /// The work list returned a record key absent from its own value table.
    MissingRecord { item: ItemKey, key: RecordKey },
    /// A fn marked `#[rustc_intrinsic]` whose name blaze's intrinsics table does not hold.
    UnknownIntrinsic { item: ItemKey, name: Box<str> },
    /// Failed `?` in a constant, retaining the payload and item-relative span.
    Try(blaze_air::const_eval_seam::ConstTryFailure),
    /// The evaluator refused (a cycle of constants included): its error names the constant.
    Eval(Box<str>),
    /// The needs did not settle in [`MOST_STEPS`]; `last` is the need being met then.
    Steps { item: ItemKey, last: Need },
    /// An array length in a head names `item` while another constant is being evaluated (or
    /// where the caller gave no evaluator): not evaluated nested; owed: one work list.
    /// `shown`: what `item` names (check.rs `key_shown`: rule 19), beside the key.
    Nested { item: ItemKey, shown: Box<str, Global> },
    /// An array length's constant `item` is not a `usize` value that fits in 64 bits.
    NotUsize { item: ItemKey },
    /// One fill named more than `most` array-length constants.
    TooManyLengths { item: ItemKey, most: u32 },
    /// The layout of a type constant `item` reads (`size_of::<S>()`) needs the row of ADT
    /// `adt`, which could not be made or cannot be laid out here: `why` names the cause.
    AdtRow { item: ItemKey, adt: ItemKey, why: Box<str> },
    /// The evaluation of `item` asked for the value of a TRAIT's constant `constant` with no
    /// arguments, so with no `Self` to select an impl by. A checked body records a constant
    /// path as `Def::Const(key)` alone (blaze-typeck `Checked::expr_defs`) and the evaluator
    /// instances it at `List::EMPTY` (blaze-consteval machine/code.rs, `Expr::Path`), never
    /// asking [`ConstWorld::resolve`]. Refused by name: evaluating the trait's own text would
    /// give the DEFAULT where an impl overrides it. Owed in those two crates.
    TraitConstNoSelf { item: ItemKey, constant: ItemKey },
    /// A trait's constant `constant` of `trait_` at `Self` = `self_ty` (a qualified path in a
    /// head, [`super::const_qpath`], or a path an evaluation reads): no impl of the trait
    /// holds for that type by the checker's solver (front2/const_select.rs).
    NoImplConst { trait_: ItemKey, self_ty: tc::PNode, constant: ItemKey },
    /// `<Self as Trait>::NAME` in a head: the trait `trait_` declares no constant under the
    /// member key `constant`.
    NoTraitConst { trait_: ItemKey, constant: ItemKey },
    /// `<Self as Trait>::NAME` in a head: the type of the trait's constant `constant` is not
    /// `bool`, `char` or an integer, or its value is not one of at most 16 bytes.
    QPathType { constant: ItemKey },
    /// The qualified constant leaf under need key `need` is needed while it is being answered
    /// (an impl header of its own selection writes it).
    QPathCycle { need: ItemKey },
    /// More than `most` qualified constant leaves are being answered inside one another.
    QPathDepth { need: ItemKey, most: u32 },
    /// A key of the qualified constant leaf `need` (its trait, its type, the trait's
    /// constant) clashes in the front end's key map.
    QPathKey { need: ItemKey, clash: super::keys::KeyClash },
    /// Expression `block` of `owner`'s body, as this evaluator lowered it, is not the
    /// `const { .. }` block an instance's build asked the value of (const_at.rs).
    NotConstBlock { owner: ItemKey, block: ExprId },
    /// Expression `borrow` of `owner`'s body, as this evaluator lowered and checked it, is not
    /// a `&operand` its check lists in `Checked::promoted`: the promoted borrow an instance's
    /// build asked the value of (const_at.rs).
    NotPromoted { owner: ItemKey, borrow: ExprId },
    /// A type `item`'s evaluation lays out or grounds (a field's type: `Atomic<T>`'s
    /// `UnsafeCell<T::Storage>`) holds a projection the checker's solver did not normalize:
    /// that type has no ground form (front2/const_project.rs).
    Projection { item: ItemKey, refused: super::const_project::ProjectionRefused },
    /// A trait's constant the solver selected no definition for, for a reason other than no
    /// impl (two impls hold, a question the world has no answer to, a trait declared in a
    /// body): front2/const_select.rs.
    SelectConst { refused: super::const_select::ConstSelectRefused },
    /// A call of `callee` (`shown`: its path, item_shown.rs) whose head was read and has no
    /// `const` (the Reference, "Constant evaluation": a call in a constant context is of a
    /// const fn or a tuple constructor).
    NotConstFn { callee: ItemKey, shown: Box<str> },
    /// A caller-specific refusal, including explicit const fns with host authority.
    Purity { callee: ItemKey, shown: Box<str>, decision: ConstCallDecision },
    /// A call of `callee` (`shown`: its path) carrying `#[rustc_const_unstable(feature = ..)]`
    /// without the caller enabling that feature.
    UnstableConstFn { callee: ItemKey, shown: Box<str>, feature: Box<str> },
    /// A call of `callee` (`shown`: its path) whose kind needs `fact`, which front2 does not
    /// hold: `made` is the want made for it in this evaluation, if one was; `why` the store's or
    /// the head maker's own words, if any.
    FnFact { callee: ItemKey, shown: Box<str>, fact: blaze_consteval::Fact, made: Option<super::heads::Want>, why: Option<Box<str>> },
    /// Constants whose values need each other (blaze-consteval's `Refusal::Cycle`), in the
    /// order met, the first needed again last; `shown`: each by its path (rule 19). rustc's
    /// E0391, "cycle detected when const-evaluating": no value, the program is refused.
    /// `chain` stays on `Global` until the error values take a `SharedAlloc<'static>`: a
    /// `ConstFail` rides in `BodyError`, which must be `Send + 'static` (body.rs `worker_error`),
    /// and `Alloc` is not `Send`.
    Cycle { chain: Vec<ItemKey, Global>, shown: Box<str> },
}

impl ConstFail {
    fn body_table(owner: ItemKey, error: tc::CheckError) -> Self {
        Self::Check { item: owner, error: CheckFail::Check { owner, error } }
    }

    /// Recover the typed cause of unreadable metadata or failed compiler storage.
    /// Infrastructure errors must never
    /// be swallowed into `Maps::anon_failed` or cached as a permanent `AliasGap` in `BZFZ`.
    pub(super) fn infra_head_error(&self) -> Option<super::heads::HeadError> {
        match self {
            Self::RequiredBody { needed, cause, .. } => match cause {
                RequiredBodyCause::Lower(error) => body_infra_head_error(error),
                RequiredBodyCause::Check(error) => check_infra_head_error(error),
                RequiredBodyCause::Spelling(why) => why_infra_head_error(why, super::anon::body_need_key(*needed)),
                RequiredBodyCause::Diagnostic(_) => None,
                RequiredBodyCause::Literal => Some(body_metadata_error(*needed, "unreadable lowered literal")),
            },
            Self::Body { error, .. } => body_infra_head_error(error),
            Self::Check { error, .. } => check_infra_head_error(error),
            Self::Spelling { item, why } => why_infra_head_error(why, super::anon::body_need_key(*item)),
            Self::QPathKey { clash, .. } if matches!(&clash.cause, super::keys::KeyFailure::Rows(_)) => Some(super::heads::HeadError::key(clash.clone())),
            Self::Literal { item } => Some(body_metadata_error(*item, "unreadable lowered literal")),
            Self::Diag { .. } | Self::MissingRecord { .. } | Self::UnknownIntrinsic { .. } | Self::Eval(..) | Self::Try(..)
            | Self::Steps { .. } | Self::Nested { .. } | Self::NotUsize { .. } | Self::TooManyLengths { .. } | Self::AdtRow { .. }
            | Self::TraitConstNoSelf { .. } | Self::NoImplConst { .. } | Self::NoTraitConst { .. } | Self::QPathType { .. }
            | Self::QPathCycle { .. } | Self::QPathDepth { .. } | Self::QPathKey { .. } | Self::NotConstBlock { .. }
            | Self::NotPromoted { .. } | Self::Projection { .. } | Self::SelectConst { .. } | Self::NotConstFn { .. }
            | Self::Purity { .. } | Self::UnstableConstFn { .. } | Self::FnFact { .. } | Self::Cycle { .. } => None,
        }
    }

    fn file_anonymous(self, maps: &mut super::heads::Maps, key: LibKey) -> Result<(), Self> {
        if self.infra_head_error().is_some() || super::const_open::needed_first(&self).is_some() {
            return Err(self);
        }
        maps.noted_const_result(key);
        maps.anon_failed.insert(key, format!("{self}").into_boxed_str());
        Ok(())
    }

    fn required_by<'n, S: NamesSource<'n>>(self, r: &Records<'_, 'n, S>, constant: ItemKey, needed: ItemKey) -> Self {
        if super::const_open::needed_first(&self).is_some()
            || !matches!(r.keys.origin(constant), Some(super::keys::Origin::Member { kind: super::keys::MemberKind::Anon, .. }))
        {
            return self;
        }
        let Some(head) = r.store.fns.get(&constant) else { return self };
        let cause = match self {
            Self::Body { error, .. } => RequiredBodyCause::Lower(error),
            Self::Spelling { why, .. } => RequiredBodyCause::Spelling(why),
            Self::Check { error, .. } => RequiredBodyCause::Check(error),
            Self::Diag { code, .. } => RequiredBodyCause::Diagnostic(code),
            Self::Literal { .. } => RequiredBodyCause::Literal,
            other => return other,
        };
        let shown = if needed == constant {
            None
        } else if let Some(local) = r.store.locals.head(needed) {
            r.store.locals.body(local.enclosing).and_then(|b| b.rows.iter().find(|row| row.key == local.lib)).map(|row| Box::from(row.name))
        } else {
            Some(super::check::key_shown(r, needed))
        };
        Self::RequiredBody { constant, expression: blaze_typeck::zir::GapText::of(head.text), needed, shown, cause }
    }
}

impl core::fmt::Display for ConstFail {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ConstFail::RequiredBody { constant, expression, needed, shown, cause } => {
                write!(f, "constant {constant:?} `{expression}` needs body {needed:?}")?;
                if let Some(name) = shown {
                    write!(f, " ({name})")?;
                }
                write!(f, ": {cause}")
            }
            ConstFail::Body { item, error } => write!(f, "constant {item:?}: a body it needs: {error}"),
            ConstFail::Spelling { item, why } => write!(f, "constant {item:?}: spelling its body's names: {why:?}"),
            ConstFail::Check { item, error } => write!(f, "constant {item:?}: a body it needs: {error}"),
            ConstFail::Diag { item, code } => write!(f, "constant {item:?}: the body of {item:?} has the error {code}"),
            ConstFail::Literal { item } => write!(f, "the body of {item:?}: a literal's text could not be read"),
            ConstFail::MissingRecord { item, key } => write!(f, "constant {item:?} settled with missing value record {key:?}"),
            ConstFail::UnknownIntrinsic { item, name } => write!(f, "fn {item:?} is the intrinsic `{name}`, which blaze's intrinsics table does not hold"),
            ConstFail::Eval(e) => write!(f, "{e}"),
            ConstFail::Try(failure) => write!(f, "{}", Witness::TryFailure(failure)),
            ConstFail::Purity { shown, decision, .. } => {
                write!(f, "a call of {shown}: ")?;
                match decision {
                    ConstCallDecision::Evaluated(verdict) => write!(f, "{}", Witness::Purity(*verdict)),
                    ConstCallDecision::Malformed(error) => write!(f, "malformed effect row ({error:?})"),
                    ConstCallDecision::UnsafeUnmarked => f.write_str("an unsafe function cannot be inferred const"),
                    ConstCallDecision::OpenRow => f.write_str("an open effect row cannot certify const evaluation"),
                }
            }
            ConstFail::Steps { item, last } => write!(f, "constant {item:?}: its needs did not settle in {MOST_STEPS} steps; the last: {last:?}"),
            ConstFail::Nested { item, shown } => write!(f, "constant {item:?} ({shown}): an array length needs it while another constant is evaluated"),
            ConstFail::NotUsize { item } => write!(f, "constant {item:?}: an array length's value is not a `usize` of 64 bits"),
            ConstFail::TooManyLengths { item, most } => write!(f, "constant {item:?}: one head named more than {most} array-length constants"),
            ConstFail::AdtRow { item, adt, why } => write!(f, "constant {item:?}: a layout it reads needs the row of ADT {adt:?}: {why}"),
            ConstFail::TraitConstNoSelf { item, constant } => write!(f, "constant {item:?}: the trait's constant {constant:?} is read with no `Self` (a checked body's constant path holds no arguments yet): no impl can be selected"),
            ConstFail::NoImplConst { trait_, self_ty, constant } => write!(f, "no impl of trait {trait_:?} holds for the type {self_ty:?} to give its associated item {constant:?} (rule: the value is the definition in the impl the solver selects for the trait reference, or the trait's default where that impl writes none)"),
            ConstFail::NoTraitConst { trait_, constant } => write!(f, "trait {trait_:?} declares no constant under the key {constant:?}"),
            ConstFail::QPathType { constant } => write!(f, "the trait's constant {constant:?}: a qualified path in a head has a value only at `bool`, `char` or an integer type of at most 16 bytes"),
            ConstFail::QPathCycle { need } => write!(f, "the qualified constant {need:?} needs itself: an impl header of its own selection writes it"),
            ConstFail::QPathDepth { need, most } => write!(f, "the qualified constant {need:?}: more than {most} are answered inside one another"),
            ConstFail::QPathKey { need, clash } if matches!(&clash.cause, super::keys::KeyFailure::Rows(_)) => write!(f, "the qualified constant {need:?}: {clash}"),
            ConstFail::QPathKey { need, clash } => write!(f, "the qualified constant {need:?}: two origins under one checker key: {clash:?}"),
            ConstFail::NotConstBlock { owner, block } => write!(f, "fn {owner:?}: expression {} of its body as the evaluator lowered it is not a `const {{ .. }}` block", block.0),
            ConstFail::NotPromoted { owner, borrow } => write!(f, "fn {owner:?}: expression {} of its body as the evaluator lowered and checked it is not a promoted borrow (`&operand` in `Checked::promoted`)", borrow.0),
            ConstFail::Projection { item, refused } => write!(f, "constant {item:?}: a type it lays out: {refused}"),
            ConstFail::SelectConst { refused } => write!(f, "{refused}"),
            ConstFail::NotConstFn { shown, .. } => write!(f, "a call of {shown}, which is not a `const fn` (its head was read and has no `const`)"),
            ConstFail::UnstableConstFn { shown, feature, .. } => {
                f.write_str(shown)?;
                f.write_str(" is not yet stable as a const fn (add `#![feature(")?;
                f.write_str(feature)?;
                f.write_str(")]` to enable)")
            }
            ConstFail::FnFact { shown, fact, made, why, .. } => {
                write!(f, "a call of {shown}: its kind is not known: {fact}")?;
                if let Some(w) = made {
                    write!(f, "; made {w:?}")?;
                }
                match why {
                    Some(why) => write!(f, ": {why}"),
                    None => Ok(()),
                }
            }
            ConstFail::Cycle { shown, .. } => write!(f, "a cycle of constants (E0391): {shown}"),
        }
    }
}

/// The constants of a cycle the evaluator met (`Refusal::Cycle`'s chain, the first needed
/// again last), each by its path: "`A` needs `B`, which needs `A`".
fn cycle_of<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, chain: &[ItemKey]) -> ConstFail {
    let mut shown = String::new();
    for (i, &k) in chain.iter().enumerate() {
        let name = super::check::key_shown(r, k);
        match i {
            0 => shown.push_str(&name),
            1 => shown.push_str(&format!(" needs {name}")),
            _ => shown.push_str(&format!(", which needs {name}")),
        }
    }
    // Carried in the refusal, which crosses tasks (`Send`): see `ConstFail::Cycle`.
    let mut kept = Vec::with_capacity_in(chain.len(), Global);
    kept.extend_from_slice(chain);
    ConstFail::Cycle { chain: kept, shown: shown.into_boxed_str() }
}

/// Makes the store's row of ADT `adt`, which the evaluator's layout asked for and did not find
/// (`size_of::<S>()` in constant `item`): by `Store::ensure(Want::Adt)`, the one maker of an
/// ADT's row (the run path's too: program.rs), so the evaluator and the code builder lay out
/// the same row. A row that cannot be made, or that is made and still gives no layout, is the
/// constant's refusal, naming the ADT. A row whose head names a constant (`struct S { b: [u8;
/// LEN] }`: the evaluator is busy with `item`, so the store cannot evaluate `LEN` inside) is
/// returned as the head's `NeedConst`, the form [`super::const_open::needed_first`] reads: the
/// work list (`Consts::value_listed`) evaluates `LEN` first, then this need again, which makes
/// the row (the Reference, "Constant evaluation": an array type's length is a const context,
/// evaluated as a constant item is, to any depth).
pub(super) fn head_infra_error(error: &super::heads::HeadError) -> Option<super::heads::HeadError> {
    match error {
        HeadError::NoText(k) => Some(HeadError::NoText(*k)),
        HeadError::Cfg(k) => Some(HeadError::Cfg(*k)),
        HeadError::Filed { location, what } => Some(HeadError::filed(location.0, location.1, what)),
        HeadError::Item(item, why) => why_infra_head_error(why, *item),
        HeadError::Key(clash) if matches!(&clash.cause, super::keys::KeyFailure::Rows(_)) => Some(HeadError::Key(clash.clone())),
        HeadError::NotAHead(..) | HeadError::Cycle(..) | HeadError::NeedMade { .. } | HeadError::Key(..) | HeadError::Seed { .. } => None,
    }
}

pub(super) fn why_infra_head_error(why: &Why, owner: LibKey) -> Option<super::heads::HeadError> {
    match why {
        Why::Infrastructure(detail) => Some(super::heads::HeadError::item(detail.key(owner), Why::Infrastructure(detail.clone()))),
        Why::Resolve(crate::resolve::ResolveError::NoText { key }, _) => Some(super::heads::HeadError::NoText(*key)),
        Why::Need(..) | Why::Unsupported(..) | Why::UnsupportedIn(..) | Why::Program(..) | Why::Resolve(..) | Why::NoCheckerType(..)
        | Why::AssocNotFound(..) | Why::AssocAmbiguous(..) | Why::TwoPrincipals(..) | Why::TypeMacro(..) | Why::PatternType(..)
        | Why::ConstPath(..) | Why::NeedConst(..) | Why::Regions(..) => None,
    }
}

pub(super) fn body_infra_head_error(error: &BodyError) -> Option<HeadError> {
    match error {
        BodyError::NoText(k) => Some(HeadError::NoText(*k)),
        BodyError::Cfg(k) => Some(HeadError::Cfg(*k)),
        BodyError::Head { error, .. } => head_infra_error(error),
        BodyError::Generics { item, why } | BodyError::Record { item, why, .. } => why_infra_head_error(why, *item),
        // A written type's refusal cannot explain away an unreadable ZIR row or range.
        BodyError::Convert { item, refused: Refused::Bad(row), .. } => Some(HeadError::infrastructure(*item,
            Infrastructure::BodySource { item: *item, cause: TextAt::Row(*row) },
        )),
        BodyError::Convert { item, refused: Refused::Text(cause), .. } => Some(HeadError::infrastructure(*item,
            Infrastructure::BodySource { item: *item, cause: *cause },
        )),
        BodyError::Convert { item, refused: Refused::Check(error), .. } if table_infrastructure(error) =>
            Some(HeadError::infrastructure(*item, Infrastructure::BodyTable { item: *item, cause: Box::new(*error) })),
        BodyError::Convert { item, why: Some(why), .. } => why_infra_head_error(why, *item),
        BodyError::PatternName { error: crate::resolve::ResolveError::NoText { key }, .. } => Some(HeadError::NoText(*key)),
        BodyError::Const { error, .. } => error.infra_head_error(),
        BodyError::Table { item, error } =>
            Some(HeadError::infrastructure(*item, Infrastructure::BodyTable { item: *item, cause: Box::new(*error) })),
        BodyError::Lowered { .. } | BodyError::Calls { .. } | BodyError::Convert { .. } | BodyError::Rounds { .. }
        | BodyError::PatternName { .. } | BodyError::Traits { .. } | BodyError::NoHead(..)
        | BodyError::NoBody(..) | BodyError::Made { .. } => None,
    }
}

// A checker key alone cannot identify the enclosing library item. Use the
// required-body request key, which projects back to the original owner.
fn body_metadata_error(owner: ItemKey, what: &'static str) -> super::heads::HeadError {
    let want = super::heads::Want::Fn(super::anon::body_need_key(owner));
    super::heads::HeadError::filed(want, super::head_record::HeadAt::Fn(owner), what)
}

// OwnTys::view also validates the split in the base's record-name column.
pub(super) fn table_infrastructure(error: &tc::CheckError) -> bool {
    matches!(error,
        tc::CheckError::Malformed(tc::Malformed::Overlay { .. } | tc::Malformed::List { column: "types.record_names", .. })
        | tc::CheckError::Limit(tc::Limit::Table | tc::Limit::Allocation(_) | tc::Limit::SoaLayoutAllocation
            | tc::Limit::Narrowed(_) | tc::Limit::Interner)
    )
}

pub(super) fn check_infra_head_error(error: &CheckFail) -> Option<super::heads::HeadError> {
    match error {
        CheckFail::Head { error, .. } => head_infra_error(error),
        CheckFail::Const { error, .. } => error.infra_head_error(),
        CheckFail::Check { owner, error } if table_infrastructure(error) => {
            let item = super::anon::body_need_key(*owner);
            Some(HeadError::infrastructure(item, Infrastructure::BodyTable { item, cause: Box::new(*error) }))
        }
        CheckFail::Frame { owner, error } => {
            use blaze_mem::MemError;
            // MemError is not Clone, but every field is Copy. Keep the full typed
            // cause when projecting a borrowed failure into an owned diagnostic.
            let cause = match *error {
                MemError::Reserve { tag, bytes, os } => MemError::Reserve { tag, bytes, os },
                MemError::Commit { tag, bytes, os } => MemError::Commit { tag, bytes, os },
                MemError::Exhausted { tag, reserved, wanted } => MemError::Exhausted { tag, reserved, wanted },
                MemError::TooLarge { tag, what, wanted } => MemError::TooLarge { tag, what, wanted },
                MemError::Evict { tag, os } => MemError::Evict { tag, os },
            };
            Some(HeadError::infrastructure(super::anon::body_need_key(*owner),
                Infrastructure::Frame { owner: *owner, cause: cause.into() },
            ))
        }
        CheckFail::Tables { owner, error } => Some(HeadError::infrastructure(super::anon::body_need_key(*owner),
            Infrastructure::ImplTables { owner: *owner, cause: Box::new(error.clone()) },
        )),
        CheckFail::Buckets { owner, error: super::buckets::Unfilled::Rows(error) } =>
            Some(HeadError::rows(super::heads::Want::Fn(super::anon::body_need_key(*owner)), *error)),
        CheckFail::Gap { .. } | CheckFail::NothingToFill { .. } | CheckFail::Buckets { .. }
        | CheckFail::ImplQuestion { .. } | CheckFail::Check { .. } | CheckFail::Diags { .. } | CheckFail::Rounds { .. }
        | CheckFail::Resolve { .. } | CheckFail::ReadsDiffer { .. } | CheckFail::InlineFor { .. } => None,
    }
}

fn adt_row<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>,item: ItemKey, adt: ItemKey) -> Result<(), ConstFail> {
    let refuse = |why: String| ConstFail::AdtRow { item, adt, why: why.into_boxed_str() };
    if r.store.adts.contains_key(&adt) {
        return Err(refuse(String::from("its row is made and the layout still does not find it")));
    }
    let lib = r.keys.library_in(r.names, adt).ok_or_else(|| refuse(String::from("it has no library key")))?;
    match r.store.ensure(r.names, &mut *r.keys, super::heads::Want::Adt(lib)) {
        Ok(()) => {}
        Err(error) if error.need_const().is_some() => {
            return Err(ConstFail::Body { item, error: BodyError::Head { item: lib, error } });
        }
        Err(e) => {
            if let Some(infra) = head_infra_error(&e) {
                return Err(ConstFail::Body { item, error: BodyError::Head { item: lib, error: infra } });
            }
            return Err(refuse(format!("{e}")));
        }
    }
    match r.store.adts.get(&adt) {
        Some(_) => Ok(()),
        None => Err(refuse(String::from("its head was made, but no row is filed under its key"))),
    }
}

/// Ordinary literals index the owner's retained source. Only rewritten or
/// macro-expanded bodies need a separate buffer after the ZIR is dropped.
struct LitTable<'n> {
    text: Cow<'n, str>,
    // Only copy the checked expression column when consteval needs a direct literal operand.
    normalized: Option<Vec<tc::Expr, Alloc<'static>>>,
    exprs: (Vec<ExprId, Alloc<'static>>, Vec<Range, Alloc<'static>>),
    pats: (Vec<PatId, Alloc<'static>>, Vec<Range, Alloc<'static>>),
}

impl<'n> LitTable<'n> {
    /// Every literal of `body`, read where it was written (`ZirBodyView::text_at`), never at its site.
    /// `alloc`: kept with the checked body in [`Consts`] past the body's check, so the store's
    /// own allocator (`store.tys.alloc()`), never the per-body scratch.
    fn of(view: &ZirBodyView<'_>, body: &TypeckBody, source: &'n str, alloc: Alloc<'static>) -> Result<Self, LiteralError> {
        let text = if view.expansion_keys.is_empty() && core::ptr::eq(view.item(), source) {
            Cow::Borrowed(source)
        } else {
            Cow::Owned(String::new())
        };
        let mut t = LitTable { text, normalized: None, exprs: (Vec::new_in(alloc), Vec::new_in(alloc)), pats: (Vec::new_in(alloc), Vec::new_in(alloc)) };
        let index = |value| blaze_own::blaze_int::len32(value).map_err(LiteralError::Overflow);
        let put = |text: &mut Cow<'n, str>, range: blaze_zir::body::BodyRange| -> Result<Range, LiteralError> {
            let s = view.text_at(range).map_err(LiteralError::Source)?;
            if let Cow::Borrowed(_) = text {
                if let Some(raw) = view.item_relative(range) {
                    return Ok(Range { start: raw.start, end: raw.end });
                }
            }
            // If a synthetic expansion has no expansion key, preserve all
            // preceding source offsets by materializing the borrowed text.
            let text = text.to_mut();
            let start = index(text.len())?;
            text.push_str(s);
            let end = index(text.len())?;
            Ok(Range { start, end })
        };
        let typed = body.view(tc::PTys::EMPTY);
        for (i, e) in body.exprs.iter().enumerate() {
            if let tc::Expr::Lit(_) = e {
                let id = ExprId(index(i)?);
                let range = view.expr_range(typed.source_expr(id)).map_err(TextAt::Row).map_err(LiteralError::Source)?;
                let r = put(&mut t.text, range)?;
                t.exprs.0.push(id);
                t.exprs.1.push(r);
            }
        }
        for (i, p) in body.pats.iter().enumerate() {
            if let tc::Pat::Lit(_) | tc::Pat::NegLit(_) = p {
                let id = PatId(index(i)?);
                let range = view.pat_range(typed.source_pat(id)).map_err(TextAt::Row).map_err(LiteralError::Source)?;
                let r = put(&mut t.text, range)?;
                t.pats.0.push(id);
                t.pats.1.push(r);
            }
        }
        Ok(t)
    }

    /// Consteval keeps only the low bits. Check the written magnitude before
    /// an enclosing operation can erase evidence of an overflowing operand.
    fn check_integers(
        &mut self, item: ItemKey, body: &TypeckBody, checked: &Checked<'_>,
        target: blaze_ty::TargetLayout, alloc: Alloc<'_>,
    ) -> Result<(), ConstFail> {
        let types = checked.types.view();
        let mut negated = None;
        let retained = *self.exprs.0.allocator();
        let missing = || ConstFail::Literal { item };
        let mut check = |range: &Range, ty: tc::PTy, expr: Option<ExprId>, negative: bool| {
            let ty = *types.get(ty).ok_or_else(missing)?;
            let Some((bits, signed)) = blaze_consteval::arith::int_info_for_layout(ty, target) else { return Ok(()) };
            let start = usize::try_from(range.start).map_err(|_| missing())?;
            let end = usize::try_from(range.end).map_err(|_| missing())?;
            let text = self.text.get(start..end).ok_or_else(missing)?;
            let overflow = || ConstFail::Eval(format!("constant {item:?}: literal `{text}` overflows {ty:?} ({bits} bits)").into_boxed_str());
            let literal = if negative {
                text.trim_start().strip_prefix('-').ok_or_else(missing)?.trim_start()
            } else { text };
            let value = integer_magnitude(literal, ty).ok_or_else(overflow)?;
            let max = literal_max(bits, signed);
            if negative {
                return if signed && value <= max + 1 { Ok(()) } else { Err(overflow()) };
            }
            if value <= max { return Ok(()); }
            // Parentheses preserve a direct unary minus on the signed minimum.
            if signed && value == max + 1 && let Some(id) = expr {
                let operands = if let Some(operands) = &negated {
                    operands
                } else {
                    let mut operands = blaze_hash::HashSet::new_in(alloc);
                    for (index, expr) in body.exprs.iter().enumerate() {
                        if let tc::Expr::Unary { op: tc::UnOp::Neg, operand: original } = expr {
                            let mut operand = *original;
                            let mut remaining = body.exprs.len();
                            while let tc::Expr::Paren(inner) = body.exprs
                                .get(usize::try_from(operand.0).map_err(|_| missing())?)
                                .ok_or_else(missing)?
                            {
                                remaining = remaining.checked_sub(1).ok_or_else(|| {
                                    ConstFail::body_table(item, tc::CheckError::Limit(tc::Limit::Steps))
                                })?;
                                operand = *inner;
                            }
                            let inner = usize::try_from(operand.0).map_err(|_| missing())?;
                            if matches!(body.exprs.get(inner), Some(tc::Expr::Lit(tc::Lit::Int(_)))) {
                                if operand != *original {
                                    // Consteval folds the sign only on a direct literal. Keep
                                    // the literal id so its spelling and checked type still match.
                                    let rows = self.normalized.get_or_insert_with(|| body.exprs.to_vec_in(retained));
                                    *rows.get_mut(index).ok_or_else(missing)? = tc::Expr::Unary { op: tc::UnOp::Neg, operand };
                                }
                                operands.insert(operand.0);
                            }
                        }
                    }
                    negated.insert(operands)
                };
                if operands.contains(&id.0) { return Ok(()); }
            }
            Err(overflow())
        };
        for (&id, range) in self.exprs.0.iter().zip(self.exprs.1.iter()) {
            let index = usize::try_from(id.0).map_err(|_| missing())?;
            let tc::Expr::Lit(tc::Lit::Int(_)) = body.exprs.get(index).ok_or_else(missing)? else { continue };
            check(range, *checked.expr_ty.get(index).ok_or_else(missing)?, Some(id), false)?;
        }
        // Range bounds have their own literal PatIds and checked types.
        for (&id, range) in self.pats.0.iter().zip(self.pats.1.iter()) {
            let index = usize::try_from(id.0).map_err(|_| missing())?;
            let pat = body.pats.get(index).ok_or_else(missing)?;
            if let tc::Pat::Lit(tc::Lit::Int(_)) | tc::Pat::NegLit(tc::Lit::Int(_)) = pat {
                check(range, *checked.pat_ty.get(index).ok_or_else(missing)?, None, matches!(pat, tc::Pat::NegLit(_)))?;
            }
        }
        Ok(())
    }

    fn lend(&self) -> Lits<'_> {
        Lits { text: &self.text, exprs: (&self.exprs.0, &self.exprs.1), pats: (&self.pats.0, &self.pats.1) }
    }
}

#[cfg(test)]
#[test]
fn arbitrary_width_literals_use_the_declared_bits() {
    let unsigned = tc::PNode::Uint(crate::must_some(tc::UintTy::bits(7), "u7"));
    let signed = tc::PNode::Int(crate::must_some(tc::IntTy::bits(7), "i7"));
    assert_eq!(primitive_bits("1u7", unsigned), Some(1));
    assert_eq!(primitive_bits("0x7f_u7", unsigned), Some(127));
    assert_eq!(primitive_bits("128u7", unsigned), None);
    assert_eq!(primitive_bits("1i7", unsigned), None);
    assert_eq!(primitive_bits("1u6", unsigned), None);
    assert_eq!(primitive_bits("-64i7", signed), Some(64));
    assert_eq!(primitive_bits("64i7", signed), None);
}

#[cfg(test)]
#[test]
fn literal_ranges_borrow_only_the_lowered_source() {
    use super::tables::head_tests::{a, world_of};

    let (names, sized, frame) = world_of("#![no_std]\npub const PAIR: (char, char) = ('λ', 'Ω');");
    let mut pair = None;
    assert!(NamesSource::each_item(names, 0, &mut |key, _| {
        if NamesSource::name_of(names, key) == Some("PAIR") {
            pair = Some(key);
        }
    }));
    let prepared = Prepares::new_in(frame.alloc(blaze_own::Erased::new(frame)).bump());
    let mut keys = Keys::new_in(a());
    let mut store = Store::new(sized, frame, a());
    let item = crate::must_some(pair, "fixture constant");
    let body = crate::must_ok(lower_fn(names, prepared, &mut keys, &mut store, item), "lower PAIR");
    let view = body.lowered.view();
    let direct = crate::must_ok(LitTable::of(&view, &body.typeck, view.item(), a()), "source literals");
    let rewritten = crate::must_ok(LitTable::of(&view, &body.typeck, "different source", a()), "rewritten literals");
    assert!(matches!(&direct.text, Cow::Borrowed(_)));
    assert!(matches!(&rewritten.text, Cow::Owned(_)));
    assert_eq!(direct.exprs.0.len(), 2);
    for &id in &direct.exprs.0 {
        let range = crate::must_ok(view.expr_range(id), "literal range");
        let expected = crate::must_ok(view.text_at(range), "literal text");
        assert_eq!(direct.lend().expr(id), Some(expected));
        assert_eq!(rewritten.lend().expr(id), Some(expected));
    }
    // A signature has no expression ranges for the checked body's literals.
    let mut cfg = super::heads::CrateCfg::atoms_only(&[]);
    let signature = crate::must_ok(
        blaze_zir::body::lower_signature("fn empty() {}", blaze_zir::body::Edition::E2024, &mut cfg, a()),
        "empty signature",
    );
    let error = crate::must_some(LitTable::of(&signature.view(), &body.typeck, view.item(), a()).err(), "missing literal row");
    assert!(matches!(&error, LiteralError::Source(TextAt::Row(blaze_zir::body::BadRow { column: "expr_ranges", .. }))));
    let first = crate::must_some(direct.exprs.0.first(), "first literal");
    let source = body.typeck.view(tc::PTys::EMPTY).source_expr(*first);
    let row = crate::must_some(signature.view().expr_range(source).err(), "missing literal expression");
    let range = crate::must_ok(view.expr_range(source), "first literal range");
    let other = TextAt::OtherView(range);
    let malformed = TextAt::Malformed(range);
    for (failure, expected) in [(error, TextAt::Row(row)), (LiteralError::Source(other), other), (LiteralError::Source(malformed), malformed)] {
        let failure = failure.in_body(&body);
        assert!(matches!(failure.infra_head_error(), Some(HeadError::Item(key, why))
            if key == body.item && matches!(why.as_ref(), Why::Infrastructure(detail)
                if matches!(detail.as_ref(), Infrastructure::BodySource { cause, .. } if *cause == expected))));
    }
}

#[cfg(test)]
#[test]
fn malformed_conversion_never_files_an_anonymous_refusal() {
    let owner = ItemKey(7);
    let key = super::anon::need_key(owner);
    let mut maps = super::heads::Maps::new_in(super::tables::head_tests::a());
    let row = blaze_zir::body::BadRow { column: "expr_ranges", tag: 0 };
    for refused in [Refused::Bad(row), Refused::Text(TextAt::Row(row)), Refused::Check(tc::CheckError::Limit(tc::Limit::Table))] {
        let convert = || BodyError::Convert {
            item: key, refused, why: Some(Why::NeedConst(key, blaze_surface::Range::new(0, 0))), expanded_type: None,
        };
        assert!(convert().need_const().is_none());
        let direct = ConstFail::Body { item: owner, error: convert() };
        let required = ConstFail::RequiredBody {
            constant: ItemKey(8), expression: tc::zir::GapText::EMPTY, needed: owner, shown: None,
            cause: RequiredBodyCause::Lower(convert()),
        };
        for failure in [direct, required] {
            assert!(failure.infra_head_error().is_some());
            assert!(failure.file_anonymous(&mut maps, key).is_err());
            assert!(!maps.anon_failed.contains_key(&key));
        }
    }
    let diagnostic = ConstFail::Diag { item: owner, code: Box::from("E0308") };
    assert!(diagnostic.file_anonymous(&mut maps, key).is_ok());
    assert!(maps.anon_failed.contains_key(&key));
}

#[cfg(test)]
#[test]
fn malformed_constant_metadata_survives_required_body_wrapping() {
    let owner = ItemKey(7);
    let overlay = || tc::CheckError::Malformed(tc::Malformed::Overlay { base: 2, have: 1 });
    let required = |cause| ConstFail::RequiredBody {
        constant: ItemKey(8), expression: tc::zir::GapText::EMPTY, needed: owner, shown: None, cause,
    };
    assert!(ConstFail::body_table(owner, overlay()).infra_head_error().is_some());
    assert!(required(RequiredBodyCause::Check(CheckFail::Check { owner, error: overlay() })).infra_head_error().is_some());
    assert!(required(RequiredBodyCause::Literal).infra_head_error().is_some());
    assert!(required(RequiredBodyCause::Diagnostic(Box::from("E0308"))).infra_head_error().is_none());
}

#[cfg(test)]
#[test]
fn table_and_scratch_failures_retain_the_cause_and_never_file_a_refusal() {
    let owner = ItemKey(7);
    let item = super::anon::body_need_key(owner);
    let mut maps = super::heads::Maps::new_in(super::tables::head_tests::a());
    let narrowed = blaze_own::blaze_int::Narrowed {
        value: blaze_own::blaze_int::Value::Unsigned(1 << 32), from: "u64", to: "u32",
    };
    for limit in [
        tc::Limit::Table, tc::Limit::SoaLayoutAllocation, tc::Limit::Narrowed(narrowed),
        tc::Limit::Allocation(blaze_own::AllocFailure::CapacityOverflow { what: "table", len: usize::MAX, additional: 1 }),
    ] {
        let error = tc::CheckError::Limit(limit);
        let lower = ConstFail::Body { item: owner, error: BodyError::Table { item, error } };
        for failure in [lower, ConstFail::body_table(owner, error)] {
            assert!(matches!(failure.infra_head_error(), Some(HeadError::Item(key, why))
                if key == item && matches!(why.as_ref(), Why::Infrastructure(detail)
                    if matches!(detail.as_ref(), Infrastructure::BodyTable { cause, .. } if **cause == error))));
            assert!(failure.file_anonymous(&mut maps, item).is_err());
        }
    }
    let error = blaze_mem::MemError::Exhausted { tag: blaze_mem::Tag::Infer, reserved: 1, wanted: 2 };
    let failure = ConstFail::Check { item: owner, error: CheckFail::Frame { owner, error } };
    assert!(matches!(failure.infra_head_error(), Some(HeadError::Item(key, why))
        if key == item && matches!(why.as_ref(), Why::Infrastructure(detail)
            if matches!(detail.as_ref(), Infrastructure::Frame { owner: got, cause }
                if *got == owner && matches!(cause.as_ref(),
                    blaze_mem::MemError::Exhausted { tag: blaze_mem::Tag::Infer, reserved: 1, wanted: 2 })))));
    assert!(failure.file_anonymous(&mut maps, item).is_err());
    assert!(!maps.anon_failed.contains_key(&item));
}

/// One checked owner body the evaluator reads: its types in its own table (`tys`). Shared across
/// the owner itself (as a `const`, `static`, `const fn`, or opaque definer) and every
/// `const { .. }` block or promoted borrow inside it ([`BodyRootEntry`]).
struct ConstBody<'n> {
    inputs: Option<super::heads::ConstInputs>,
    text: &'n str,
    hash: ContentId,
    typeck: blaze_typeck::zir::Guarded<'static, TypeckBody>,
    tys: tc::OwnTys<'static>,
    checked: Checked<'static>,
    lits: LitTable<'n>,
}

#[cfg(test)]
#[test]
fn const_vtable_rebases_leaf_and_trait_arguments() {
    use blaze_build::vtable::{VtableKey, VtableRef};

    let alloc = Alloc::global();
    let mut unit = PortableTys::new_in(alloc);
    let leaf = tc::PNode::Adt(ItemKey(13), List::EMPTY);
    let concrete = crate::must_ok(unit.intern(leaf), "intern type");
    let arg = crate::must_ok(unit.intern(tc::PNode::Bool), "intern type");
    let args = crate::must_ok(unit.intern_list(&[arg]), "intern arguments");
    let key = VtableKey(ContentId([1; 32]));
    let table = VtableRef { concrete, principal: ItemKey(17), args, slot_mask: Some(5) };
    let mut consts = Consts::new_in(alloc);
    assert!(consts.ensure_index(alloc).vtable_by_key.insert(key, table).is_none());
    consts.unit = Some((unit, ConstLayouts::default(), Codes::new_in(alloc)));

    let mut ground = PortableTys::new_in(alloc);
    // Shift both columns so reusing either source index fails this check.
    let filler = crate::must_ok(ground.intern(tc::PNode::Char), "intern type");
    let filler_args = crate::must_ok(ground.intern_list(&[filler]), "intern arguments");
    assert_eq!(filler_args, table.args);
    let copied = crate::must_some(consts.vtable_ref(key, &mut ground, alloc), "rebased vtable");
    let concrete = crate::must_ok(ground.intern(leaf), "intern type");
    let arg = crate::must_ok(ground.intern(tc::PNode::Bool), "intern type");
    let args = crate::must_ok(ground.intern_list(&[arg]), "intern arguments");
    assert_eq!(copied, VtableRef { concrete, args, ..table });
}

/// Where in its owner's body a constant read from inside a body starts (front2/const_at.rs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyRoot {
    /// A `const { .. }` block: the block expression itself.
    Block(ExprId),
    /// A promoted borrow `&operand` (`Checked::promoted`): the value is the OPERAND's, and the
    /// builder takes its row's address (blaze-build walk/promote.rs). The Reference, "Constant
    /// promotion": the expression "could be written in a constant and borrowed".
    Promoted(ExprId),
}

/// A pre-lowered, pre-checked owner body borrowed from a caller (e.g. `LazyProgram`'s live body
/// paired with the maker's `Checked`) so evaluating `const { .. }` blocks and promoted borrows
/// inside `owner` performs zero redundant lowering or typechecking.
#[derive(Clone, Copy)]
pub(crate) struct PrecheckedBody<'a, 'c, 'n> {
    pub owner: ItemKey,
    pub body: &'a super::body::Body<'n>,
    pub checked: &'a Checked<'c>,
}

/// Lightweight entry for one `const { .. }` block or promoted borrow inside `owner`'s body:
/// points at `owner`'s unmodified checked body with its evaluation root and optional single
/// expression whose outer adjustments are skipped.
#[derive(Clone, Copy)]
struct BodyRootEntry {
    owner: ItemKey,
    root: ExprId,
    skip_adjusts: Option<ExprId>,
}

/// Cached text, hash and literal table for an owner body supplied by a caller via
/// [`PrecheckedBody`], so evaluating many promoted borrows of one owner scans literals once.
struct PrecheckedLits<'n> {
    text: &'n str,
    hash: ContentId,
    lits: LitTable<'n>,
}

/// O(1) lookup indices for [`Consts`], allocated lazily in the store's work allocator.
struct ConstsIndex<'n> {
    /// `owner -> index in Consts::bodies`.
    body_by_key: Map<ItemKey, usize, FixedState, Alloc<'static>>,
    /// `const_key (block_key / promoted_key) -> BodyRootEntry`.
    body_roots: Map<ItemKey, BodyRootEntry, FixedState, Alloc<'static>>,
    /// `owner -> cached (text, hash, lits)` for caller-supplied [`PrecheckedBody`] owners.
    prechecked_lits: Map<ItemKey, PrecheckedLits<'n>, FixedState, Alloc<'static>>,
    /// `RecordKey -> index in Consts::records`.
    record_by_key: Map<RecordKey, usize, FixedState, Alloc<'static>>,
    /// `Instance -> index in Consts::records`.
    record_by_instance: Map<blaze_build::Instance, usize, FixedState, Alloc<'static>>,
    /// `InstanceKey -> Instance` (first record naming that fn pointer).
    fn_by_key: Map<blaze_build::InstanceKey, blaze_build::Instance, FixedState, Alloc<'static>>,
    /// `VtableKey -> VtableRef` (first record naming that vtable).
    vtable_by_key: Map<blaze_build::vtable::VtableKey, blaze_build::vtable::VtableRef, FixedState, Alloc<'static>>,
}

impl<'n> ConstsIndex<'n> {
    fn new_in(alloc: Alloc<'static>) -> Self {
        ConstsIndex {
            body_by_key: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            body_roots: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            prechecked_lits: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            record_by_key: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            record_by_instance: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            fn_by_key: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            vtable_by_key: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        }
    }
}

/// Ground types are shared, but layout rows are target-specific (e.g. wasm32
/// proc macros and the 64-bit program they expand can both use `usize`).
#[derive(Default)]
struct ConstLayouts {
    narrow: ArchLayouts,
    wide: ArchLayouts,
}

type LayoutTable = blaze_own::Box<Layouts<Alloc<'static>>, Alloc<'static>>;

#[derive(Default)]
struct ArchLayouts {
    aarch64: Option<LayoutTable>,
    x86_64: Option<LayoutTable>,
    other: Option<LayoutTable>,
}

impl ConstLayouts {
    fn for_target(&mut self, (target, arch): (TargetLayout, LayoutArch), alloc: Alloc<'static>) -> &mut Layouts<Alloc<'static>> {
        let (ptr_bytes, tables) = match target.ptr_bytes {
            PtrBytes::B4 => (4, &mut self.narrow),
            PtrBytes::B8 => (8, &mut self.wide),
        };
        let slot = match arch {
            LayoutArch::Aarch64 => &mut tables.aarch64,
            LayoutArch::X86_64 => &mut tables.x86_64,
            LayoutArch::Other => &mut tables.other,
        };
        slot.get_or_insert_with(|| blaze_own::Box::new_in(Layouts::with_target_in(ptr_bytes, arch, alloc), alloc))
    }
}

#[cfg(test)]
#[test]
fn const_layouts_partition_equal_width_targets_by_architecture() {
    let mut cache = ConstLayouts::default();
    for (name, width, bytes, arch) in [
        ("aarch64", "64", 8, LayoutArch::Aarch64),
        ("x86_64", "64", 8, LayoutArch::X86_64),
        ("wasm32", "32", 4, LayoutArch::Other),
        ("wasm64", "64", 8, LayoutArch::Other),
        ("aarch64", "64", 8, LayoutArch::Aarch64),
    ] {
        let cfg = [("target_arch", Some(name)), ("target_pointer_width", Some(width))];
        let target = crate::must_ok(super::types::layout_target_from_cfg(&cfg), "layout target");
        let layouts = cache.for_target(target, Alloc::global());
        assert_eq!((layouts.ptr_bytes(), layouts.arch()), (bytes, arch));
        assert_eq!(layouts.tbi_top_byte(), arch == LayoutArch::Aarch64);
    }
}

/// The constants' state of one build: the bodies checked and the records made.
pub struct Consts<'n> {
    /// Each evaluator's instance cache belongs to one interpretation of width-free cfg.
    unspecified_width: blaze_ty::PtrBytes,
    bodies: Vec<ConstBody<'n>, Alloc<'static>>,
    records: Vec<Evaluated, Alloc<'static>>,
    index: Option<ConstsIndex<'n>>,
    unit: Option<(PortableTys<'static>, ConstLayouts, Codes<Alloc<'static>>)>,
    /// The facts of every closure written in a body checked here ([`Consts::check_one`]: a
    /// constant's, a const block's owner's), made by the build's one rule
    /// (`run::ClosureTable::add`); `None` until the first body with a closure is checked.
    closures: Option<crate::run::ClosureTable>,
    /// Memo of each crate's `#[define_opaque(..)]` defining fns (tait.rs `Definers`), read when
    /// a layout in constant evaluation meets a type alias's `impl Trait` (e.g. `std::backtrace::
    /// Backtrace`'s `LazyResolve` under `SizedTypeProperties::LAYOUT`).
    definers: Option<super::tait::Definers<'static>>,
}

/// An instance's arguments refer to this evaluator's ground table. Only the
/// content-keyed record leaves it.
struct Evaluated {
    instance: blaze_build::Instance,
    record: ConstRecord<Alloc<'static>>,
    inputs: Option<super::heads::ConstInputs>,
}

impl Consts<'_> {
    /// An evaluator with nothing checked or recorded: its bodies and records in `alloc`, which
    /// outlives the evaluator (a store's `tys.alloc()`, or the program's allocator; never a
    /// body's resettable scratch, as an evaluator is kept across bodies).
    pub fn new_in(alloc: Alloc<'static>) -> Self {
        Consts { unspecified_width: PtrBytes::B8, bodies: Vec::new_in(alloc), records: Vec::new_in(alloc), index: None, unit: None, closures: None, definers: None }
    }
}

/// The old form, over the ambient process heap: kept only for the callers outside this crate
/// (blaze-real examples/tempo_front.rs); they move to [`Consts::new_in`], then this goes.
impl Default for Consts<'_> {
    fn default() -> Self {
        Consts::new_in(Alloc::global())
    }
}

/// The world one evaluation step reads: front2's records as they are now.
struct ConstsWorld<'w, 'c, 'n, S> {
    names: S,
    /// Owned by this evaluation step, using Store::work_alloc. The map's
    /// destructor must not extend the step's borrows of the evaluator.
    code_inputs: core::cell::RefCell<super::code_id::CodeInputs>,
    keys: &'w Keys,
    index: &'w Index<'n>,
    store: &'w Store<'n>,
    bodies: &'w [ConstBody<'n>],
    records: &'w [Evaluated],
    tables: Option<&'w ConstsIndex<'n>>,
    prechecked: Option<PrecheckedBody<'w, 'c, 'n>>,
    /// Fetch can signal only Missing. Return a malformed overlay to the
    /// evaluation step before it retries a need or publishes a record.
    table_error: core::cell::OnceCell<(ItemKey, tc::CheckError)>,
    /// The last trait's constant [`ConstWorld::resolve`] asked the solver for and had refused
    /// (const_select.rs): the step's typed refusal when the evaluation stops there.
    selected: core::cell::Cell<Option<super::const_select::ConstSelectRefused>>,
    /// What the step's projections asked of the records ([`LayoutFacts::normalize`] below):
    /// [`Consts::value`] makes its fills and asks again, or refuses naming the projection.
    project: super::const_project::ProjectAsk<'w>,
    /// What a callee's head is lowered in ([`ConstWorld::fn_kind`]): handed down from the
    /// evaluation (D102), never named here.
    alloc: Alloc<'w>,
    /// The closures of the bodies this evaluator checked ([`Consts::closures`]) and of the
    /// build's checked fn bodies (the caller's table: a closure type among the instance's
    /// arguments, `<{closure} as SizedTypeProperties>::SIZE` under `Box::new`), which
    /// [`LayoutFacts::closure`] answers from.
    closures: Closures<'w>,
    /// The build's coroutine facts and laid states (when evaluated at an instance's arguments:
    /// `<{coroutine} as SizedTypeProperties>::LAYOUT` under `Box::new` / `Box::pin`), paired
    /// with the build's ground table their laid states' arguments live in.
    coroutines: Option<BuildCoroutines<'w>>,
    /// Each crate's `#[define_opaque(..)]` definers, for [`LayoutFacts::opaque_hidden`].
    definers: &'w super::tait::Definers<'static>,
}

/// Build-side coroutine facts and laid states paired with the build's ground table.
#[derive(Clone, Copy)]
struct BuildCoroutines<'w> {
    coroutines: &'w super::coroutines::Coroutines,
    ground: tc::PTys<'w>,
}

/// Build-side closure and coroutine tables passed into constant evaluation at ground arguments.
#[derive(Clone, Copy)]
struct EvalBuild<'w> {
    closures: &'w crate::run::ClosureTable,
    coroutines: Option<BuildCoroutines<'w>>,
}

/// Where [`ConstsWorld`]'s closure facts come from: the evaluator's own checked bodies and the
/// build's, both tables made by `run::ClosureTable::add` from the body that holds the closure.
#[derive(Clone, Copy)]
struct Closures<'w> {
    own: Option<&'w crate::run::ClosureTable>,
    build: Option<&'w crate::run::ClosureTable>,
}

impl Closures<'_> {
    fn get(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::layout::ClosureFacts<'_>> {
        self.own.and_then(|t| t.get(owner, ordinal)).or_else(|| self.build.and_then(|t| t.get(owner, ordinal)))
    }
}

/// Synthetic owners without a source crate use a separate identity from either syntax gate.
pub(super) fn item_verification<'n, S: NamesSource<'n>>(names: S, item: ItemKey) -> Option<parser::VerificationEnabled> {
    super::program::lazy::key_crate(names, item).map(|krate| names.verification_enabled(krate))
}

pub(super) fn verification_byte(gate: Option<parser::VerificationEnabled>) -> u8 {
    match gate {
        Some(parser::VerificationEnabled::Disabled) => 0,
        Some(parser::VerificationEnabled::Enabled) => 1,
        None => 2,
    }
}

/// An item's symbol identity from its key, text, edition and parse gate, which
/// the evaluator's fn pointers (their instance keys, in a static's record) and the run's
/// instance keys (`FrontEnd::code_of`) both take, so a static's fn word names the slot the run
/// built (rule 30). The reflection intrinsic has its own transitive identity.
pub(crate) fn item_code_id<'n, S: NamesSource<'n>>(names: S, item: ItemKey, text: Option<&str>) -> ContentId {
    item_code_in_unit(names, item, text, super::program::lazy::key_crate(names, item))
}

fn item_code_in_unit<'n, S: NamesSource<'n>>(names: S, item: ItemKey, text: Option<&str>, unit: Option<usize>) -> ContentId {
    let mut h = Hasher::new("blaze-ladder front2 constant item 3");
    h.update(&[
        verification_byte(unit.map(|id| names.verification_enabled(id))),
        blaze_driver::edition::blaze_byte(unit.and_then(|id| names.blaze_edition(id))),
    ]);
    h.update(&item.0.to_le_bytes());
    if let Some(t) = text {
        h.id(&hash_text(t));
    }
    h.finish()
}

fn hash_text(text: &str) -> ContentId {
    let mut h = Hasher::new("blaze-ladder front2 constant text");
    h.update(text.as_bytes());
    h.finish()
}

/// The panic entries of core, by the names `#[lang]` gives them.
pub(super) fn is_panic_lang(name: &str) -> bool {
    matches!(name, "panic" | "panic_fmt" | "const_panic_fmt" | "panic_display" | "panic_str_2015" | "panic_nounwind" | "panic_explicit" | "panic_bounds_check" | "panic_misaligned_pointer_dereference")
        || name.starts_with("panic_const_")
}

/// Library item `lib`'s name as written: its item text's own name (`Names::item_text`, as
/// program.rs `item_named` reads it). Not sliced from the outline's text by the entry's name
/// range: that range was not the text's (`size_of` came out as "onst_ev", seven bytes of
/// another item, and the intrinsic was refused as unknown).
pub(super) fn written_name<'n, S: NamesSource<'n>>(names: S, lib: LibKey) -> Option<&'n str> {
    names.name_of(lib)
}

use super::heads::is_trait_container;

impl<'n, S: NamesSource<'n>> ConstsWorld<'_, '_, 'n, S> {
    /// Inline constants and promoted expressions have their own code keys
    /// but inherit the defining function's module.
    fn caller_owner(&self, caller: ItemKey) -> ItemKey {
        self.tables.and_then(|t| t.body_roots.get(&caller)).map_or(caller, |e| e.owner)
    }

    fn const_eval_call_decision(&self, caller: ItemKey, callee: ItemKey) -> Result<ConstCallDecision, ItemKey> {
        super::const_fn_fact::call_decision(self.names, self.store, self.caller_owner(caller), callee)
    }

    /// Recover the defining crate and the full definition, including when a cached head
    /// holds only a signature. A closure's owner can itself be a constant.
    fn code_root(&self, item: ItemKey) -> Option<(LibKey, &'n str)> {
        let (owner, text) = if let Some(local) = self.store.locals.head(item) {
            (local.module, local.text)
        } else if let Some(lib) = self.keys.library_in(self.names, item) {
            (lib, self.names.text_of(lib)?.text)
        } else {
            let text = self.member_text_from_names(item)?;
            let (container, member) = self.keys.source_member(self.names, item, text)?;
            (container, member.text)
        };
        if let Some(head) = self.store.fns.get(&item) {
            if !head.has_body {
                return None;
            }
        } else {
            let lowered = super::heads::lower_alloc(self.names, owner, text, self.store.tys.alloc()).ok()?;
            let flags = *lowered.view().head.get(blaze_zir::body::head::FLAGS)?;
            if flags & blaze_zir::body::machine::sig::HAS_BODY == 0 {
                return None;
            }
        }
        Some((owner, text))
    }

    /// `item` as an associated constant DECLARED by a trait (`Specifier::BITS`): the trait and
    /// the constant's name; `None` for any other item (an impl's constant, a free one).
    fn trait_const(&self, item: ItemKey) -> Option<(ItemKey, tc::Name)> {
        match self.keys.origin(item)? {
            super::keys::Origin::Member { container, kind: super::keys::MemberKind::Const, name }
                if is_trait_container(self.names, self.keys, self.store, *container) =>
            {
                Some((*container, tc::Name::of(name)))
            }
            super::keys::Origin::Item(_) | super::keys::Origin::Member { .. } => None,
        }
    }

    /// The trait that declares fn `item`, when it is a trait's member (its call or its fn
    /// pointer is selected at the instance). Recognizes trait containers via `NamesSource` as
    /// well as `store.trait_defs`, matching [`Self::trait_const`] so cold cached-`Typed` runs
    /// where `Want::Members(trait_)` populated `store.fns` without `Want::Head(trait_)` never
    /// emit an unresolved bodiless trait method (e.g. `core::fmt::Debug::fmt<&u32>`).
    fn trait_fn(&self, item: ItemKey) -> Option<ItemKey> {
        if let Some(super::keys::Origin::Member { container, kind: super::keys::MemberKind::Fn, .. }) = self.keys.origin(item) {
            if is_trait_container(self.names, self.keys, self.store, *container) {
                return Some(*container);
            }
        }
        self.store
            .fns
            .get(&item)
            .and_then(|f| f.container)
            .filter(|c| is_trait_container(self.names, self.keys, self.store, *c))
    }

    /// Source text of an `Origin::Member` (an impl's or trait's fn or const) whose head is not
    /// yet filed in `store.fns`: read from `names` via `each_member_matching` so `code_id(item)`
    /// returns the same `ContentId` before and after `lower_member(item)` makes its head.
    /// Without this, a compiled caller bakes `item_code_id(names, item, None)` into its `Op::Const`
    /// `RecordKey`, then `check_one` populates `store.fns`, `value_of` records the evaluated
    /// constant under `item_code_id(names, item, Some(text))`, and `Settle` loops until `MOST_STEPS`.
    fn member_text_from_names(&self, item: ItemKey) -> Option<&'n str> {
        let super::keys::Origin::Member { container, kind, name } = self.keys.origin(item)? else {
            return None;
        };
        let item_kind = match kind {
            super::keys::MemberKind::Fn => blaze_surface::ItemKind::Function,
            super::keys::MemberKind::Const => blaze_surface::ItemKind::Const,
            super::keys::MemberKind::Type | super::keys::MemberKind::Ctor
            | super::keys::MemberKind::Anon => return None,
        };
        let owner = self.keys.library_in(self.names, *container)?;
        let wanted_name = name.as_ref();
        let mut first: Option<&'n str> = None;
        let mut active: Option<&'n str> = None;
        let mut count = 0u32;
        self.names.each_member_matching(
            owner,
            &mut |k, mname| {
                if k == item_kind && mname == Some(wanted_name) {
                    super::source::MemberWant::WithText
                } else {
                    super::source::MemberWant::Skip
                }
            },
            &mut |m| {
                self.names.read_member_body(m.key, m.written_by);
                count += 1;
                if count == 1 {
                    first = Some(m.text);
                } else {
                    if count == 2 {
                        if let Some(prev) = first {
                            if super::heads::lower_alloc(self.names, owner, prev, self.store.tys.alloc()).is_ok_and(|low| !low.view().cfg_out()) {
                                active = Some(prev);
                            }
                        }
                    }
                    if active.is_none()
                        && super::heads::lower_alloc(self.names, owner, m.text, self.store.tys.alloc())
                            .is_ok_and(|low| !low.view().cfg_out())
                    {
                        active = Some(m.text);
                    }
                }
            },
        );
        if count == 1 { first } else { active }
    }
}

impl<'n, S: NamesSource<'n>> LayoutFacts for ConstsWorld<'_, '_, 'n, S> {
    /// The store's row of the ADT (heads.rs `Store::adt`: the one maker, the same row the run
    /// path hands the code builder: program.rs `FrontEnd::adt`). `None` while the row is not
    /// made: the layout refuses naming the ADT, and [`Consts::value`] makes the row and asks
    /// again.
    fn adt(&self, key: ItemKey) -> Option<tc::Adt<'_>> {
        let a = self.store.adts.get(&key)?;
        Some(tc::Adt { kind: a.kind, generics: a.generics, variants: &a.variants, fields: &a.fields, types: self.store.tys.view() })
    }

    /// As the row read the ADT's `#[repr(..)]`; no row: `Missing` (the machine's head need, as
    /// `adt`'s `None`), never a default `repr(Rust)` (D194).
    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, LayoutMissing> {
        self.store.adts.get(&key).map(|a| a.repr).ok_or(LayoutMissing { item: key })
    }

    /// From the ADT's row: every variant's value, explicit or implicit (heads.rs `discrs`),
    /// evaluated when the row was made, exactly as the run path answers (program.rs
    /// `FrontEnd::discriminant`). Never `Err`: that names a constant's record to make, and no
    /// record is owed here (the row holds the values; the layout asks only after `adt`).
    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, LayoutMissing> {
        Ok(self.store.adts.get(&key).and_then(|a| usize::try_from(variant).ok().and_then(|i| a.discrs.as_slice().get(i))).copied())
    }

    /// From the ADT's row (heads.rs `AdtRow::valid`), as the run path answers (program.rs
    /// `FrontEnd::valid_range`): a constant and the code agree on every niche.
    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, LayoutMissing> {
        self.store.adts.get(&key).map(|a| a.valid).ok_or(LayoutMissing { item: key })
    }

    /// By the checker's solver over the store (front2/const_project.rs): a field's type
    /// grounded for a static's or constant's layout (`Atomic<usize>`'s
    /// `UnsafeCell<<usize as AtomicPrimitive>::Storage>`) normalizes exactly as the run path's
    /// layout does (program.rs `FrontEnd::normalize`). What it could not answer is kept in
    /// `project` for [`Consts::value`].
    fn normalize(&self, trait_: ItemKey, name: tc::Name, args: &[tc::PTy], ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, blaze_build::BuildError> {
        self.project
            .normalize(self.names, self.keys, self.index, self.store, trait_, name, args, ground)
            .map(blaze_build::NormStep::Reduced)
    }

    /// From the check record of the body that holds the closure, whatever kind of body it is
    /// ([`Closures`]): a constant's or const block's owner checked here, or a fn the build
    /// checked. `None`: no such body was checked, and the layout refuses naming the closure.
    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::layout::ClosureFacts<'_>> {
        self.closures.get(owner, ordinal)
    }

    /// From the build's coroutine table: an async block among the instance's ground arguments
    /// (`Box::new(async move { .. })` reading `<{coroutine} as SizedTypeProperties>::LAYOUT`).
    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::CoroutineFacts<'_>> {
        self.coroutines.and_then(|c| c.coroutines.table.get(owner, ordinal))
    }

    /// From the build's laid coroutine states (`run/lay_states.rs`), matched structurally across
    /// the evaluator's ground table and the build's (`coroutines::pty_eq_across`).
    fn coroutine_state(&self, owner: ItemKey, ordinal: u32, args: &[tc::PTy], ground: tc::PTys<'_>) -> Result<Option<blaze_build::StateShape>, LayoutMissing> {
        Ok(self.coroutines.and_then(|c| c.coroutines.state_across(owner, ordinal, args, ground, c.ground)))
    }

    /// The hidden type of `opaque` at ground `args` (coroutines.rs `opaque_hidden`'s rule for
    /// constant evaluation): a type alias's `impl Trait` (`#[define_opaque(Alias)]`, e.g. std's
    /// `LazyResolve` inside `std::backtrace::Backtrace` under `SizedTypeProperties::LAYOUT`) or a
    /// non-trait fn's return opaque. If the defining fn's body has not been checked here yet,
    /// returns `BuildError::OpaqueOwnerUnchecked` so `Consts::value_key` checks it and retries.
    fn opaque_hidden(&self, opaque: ItemKey, args: &[tc::PTy], ground: &mut PortableTys<'_>) -> Result<tc::PTy, blaze_build::BuildError> {
        let refused = |what| blaze_build::BuildError::UnsupportedSig { what };
        let filed = super::rpitit::filed_as(self.store, opaque);
        let Some(&(owner, index)) = self.store.opaques.get(&filed) else {
            return Err(refused("an `impl Trait` type no head of the store made (`store.opaques`)"));
        };
        let definer = if super::tait::of_alias(index) {
            if !args.is_empty() {
                return Err(refused("a generic type alias's `impl Trait` laid out (its defining fn's parameters are not mapped to the alias's yet)"));
            }
            let alias_lib = self.keys.library_in(self.names, owner).ok_or_else(|| refused(super::tait::DefinerMiss::NoLibraryKey.form()))?;
            let definer_lib = super::tait::defining_fn(self.definers, self.names, alias_lib).map_err(|miss| refused(miss.form()))?;
            super::keys::checker_of(definer_lib)
        } else {
            if filed == opaque && self.trait_fn(owner).is_some() {
                return Err(refused("a trait fn's `impl Trait` type in constant evaluation"));
            }
            owner
        };
        let checked: &Checked<'_> = if let Some(pre) = self.prechecked.filter(|pre| self.store.maps.const_proofs.is_none() && pre.owner == definer) {
            pre.checked
        } else {
            let Some(&idx) = self.tables.and_then(|t| t.body_by_key.get(&definer)) else {
                return Err(blaze_build::BuildError::OpaqueOwnerUnchecked { opaque, owner: definer });
            };
            let Some(body) = self.bodies.get(idx) else {
                return Err(blaze_build::BuildError::OpaqueOwnerUnchecked { opaque, owner: definer });
            };
            if self.store.maps.const_proofs.is_some() {
                self.store.maps.read_inputs(body.inputs.as_ref());
            }
            &body.checked
        };
        let Some(&(_, hidden)) = checked.hidden.iter().find(|h| h.0 == filed) else {
            return Err(refused("an `impl Trait` type its defining body gave no hidden type (a body that never returns)"));
        };
        let from = checked.types.view();
        match from.node(hidden) {
            Ok(tc::PNode::Future(..)) => Err(blaze_build::BuildError::Malformed {
                what: "a hidden type naming an async block by its expression (the checker writes it by identity, `PNode::Coroutine`, since async P3)",
            }),
            Ok(_) => blaze_build::ground(from, hidden, args, ground, self.alloc, self),
            Err(_) => Err(blaze_build::BuildError::Malformed { what: "a hidden type past its record's table" }),
        }
    }
}

impl<'n, S: NamesSource<'n>> ConstWorld for ConstsWorld<'_, '_, 'n, S> {
    fn entered_body(&self, item: ItemKey) {
        if self.store.maps.const_proofs.is_some() {
            if let Some(tables) = self.tables {
                let owner = tables.body_roots.get(&item).map_or(item, |e| e.owner);
                if let Some(&idx) = tables.body_by_key.get(&owner) {
                    if let Some(body) = self.bodies.get(idx) {
                        self.store.maps.read_inputs(body.inputs.as_ref());
                    }
                }
            }
        }
    }

    fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>> {
        let (owner, root_override, skip_adjusts) = match self.tables.and_then(|t| t.body_roots.get(&item).copied()) {
            Some(entry) => (entry.owner, Some(entry.root), entry.skip_adjusts),
            None => (item, None, None),
        };
        let malformed = |error| {
            let _first_error = self.table_error.get_or_init(|| (owner, error));
            Missing
        };
        if let Some(pre) = self.prechecked {
            if pre.owner == owner {
                if let Some(pl) = self.tables.and_then(|t| t.prechecked_lits.get(&owner)) {
                    let tys = pre.body.tys.view(&self.store.tys).map_err(malformed)?;
                    let mut view = pre.body.typeck.view(tys);
                    if let Some(rows) = &pl.lits.normalized { view.exprs = rows; }
                    if let Some(root) = root_override {
                        view.root = root;
                        view.params = &[];
                    }
                    let mut typed = Typed::new(view, pre.checked, pl.text, pl.lits.lend(), pl.hash);
                    typed.skip_adjusts = skip_adjusts;
                    return Ok(Some(typed));
                }
            }
        }
        let &idx = self.tables.and_then(|t| t.body_by_key.get(&owner)).ok_or(Missing)?;
        let b = self.bodies.get(idx).ok_or(Missing)?;
        let tys = b.tys.view(&self.store.tys).map_err(malformed)?;
        let mut view = b.typeck.view(tys);
        if let Some(rows) = &b.lits.normalized { view.exprs = rows; }
        // A const block's or promoted borrow's body: its owner's, evaluated from the root (const_at.rs).
        if let Some(root) = root_override {
            view.root = root;
            view.params = &[];
        }
        let mut typed = Typed::new(view, &b.checked, b.text, b.lits.lend(), b.hash);
        typed.skip_adjusts = skip_adjusts;
        Ok(Some(typed))
    }

    /// What a call of `item` does (front2/const_fn_fact.rs `fn_fact`). A fact it needs and
    /// does not find is `FnKind::Missing(fact)`: the evaluator refuses the call as the pending
    /// `Refusal::FnFact`, and [`Consts::value`] makes the fact or names it (const_fn_fact.rs
    /// `answer`). `NotConst` only from a head read without `const`.
    fn fn_kind(&self, item: ItemKey) -> FnKind {
        super::const_fn_fact::fn_fact(self.names, self.keys, self.index, self.store, item)
    }

    fn is_pure_consteval(&self, caller: ItemKey, callee: ItemKey) -> bool {
        self.const_eval_call_decision(caller, callee).is_ok_and(|d| d.is_pure_consteval())
    }

    fn const_purity_denied(&self, caller: ItemKey, callee: ItemKey) -> bool {
        self.const_eval_call_decision(caller, callee).map_or(true, |d| d.const_purity_denied())
    }

    fn const_unstable_denied(&self, caller: ItemKey, callee: ItemKey) -> Option<blaze_typeck::Name> {
        let owner = self.caller_owner(caller);
        let owner_head = self.store.fns.get(&owner)?;
        let callee_head = self.store.fns.get(&callee)?;
        super::const_fn_fact::const_unstable_denied(self.names, self.store, owner, owner_head.module, callee_head)
    }

    fn resolve(&self, item: ItemKey, args: List, ground: &mut PortableTys<'_>, alloc: Alloc<'_>) -> Option<(ItemKey, List)> {
        // A trait's constant (it has a row in `Store::fns` whose container is the trait:
        // heads.rs `trait_members`) or a trait's fn, selected by the checker's solver
        // (const_select.rs); what it asks the records to make is noted with the projections'
        // (`project`), its refusal kept in `selected`: either way `None` here, and
        // [`Consts::value`] makes the fills and evaluates again, or refuses by name. A default
        // selected is the trait's own item at the same arguments: asked again, the answer is
        // the same (the selection is idempotent).
        //
        // A trait's fn as its constant is (the Reference, "Associated Items": an associated
        // item named through a trait at a type is the definition in the impl of that trait for
        // that type, or the trait's default where the impl writes none): the fn pointer a
        // constant makes of `<T as Tr>::f`, or a call of it, is that definition's instance
        // (rustc reifies `Instance::resolve`'s answer, compiler/rustc_middle/src/ty/instance.rs;
        // specialization picks the most specific impl there). alloc's `in_place_collect`
        // `from_iter` (`const { if .. { from_iter_in_place } else { SpecFromIterNested::<T,
        // I>::from_iter } }`) at tempo's `[Bytes, Map<IntoIter<Vec<u8>>, ..>]` was refused
        // "the world has no impl for an associated item" (t1545): every trait fn was `None`.
        let trait_ = self.trait_const(item).map(|(t, _)| t).or_else(|| self.trait_fn(item));
        if let Some(trait_) = trait_ {
            return match super::const_select::select_once(self.names, self.keys, self.index, self.store, self.project.buckets(), item, trait_, args, ground, alloc) {
                super::const_select::Selection::Selected { item, args } => Some((item, args)),
                super::const_select::Selection::Asked { fills, gaps } => {
                    self.project.note(fills, gaps);
                    None
                }
                super::const_select::Selection::Refused(refused) => {
                    self.selected.set(Some(refused));
                    None
                }
            };
        }
        Some((item, args))
    }

    /// From the item's key and its text: the same whether or not its body is checked yet (a
    /// compiled caller keeps the record keys it computed, so the id must never change).
    fn code_id(&self, item: ItemKey) -> ContentId {
        let text = match (self.store.locals.head(item), self.keys.library_in(self.names, item)) {
            // An item declared in a body: its kept text, there from the lowering of its
            // enclosing body on (its key is derived from that body's key and its name, not
            // from its own text, so the text must be in the id: rule 21).
            (Some(local), _) => Some(local.text),
            (None, Some(lib)) => self.names.text_of(lib).map(|t| t.text),
            (None, None) => match self.store.fns.get(&item) {
                Some(f) => Some(super::tables::head::member_definition(self.names, self.keys, item, f)),
                None => self.member_text_from_names(item),
            },
        };
        // Synthetic keys hash the expression and carry no crate prefix. Keep
        // the expression identity but take both gates from the body owner.
        let owner = self.caller_owner(item);
        let unit = super::program::lazy::key_crate(self.names, owner)
            .or_else(|| super::program::lazy::key_crate(self.names, item));
        item_code_in_unit(self.names, item, text, unit)
    }

    fn code_signature(&self, item: ItemKey) -> Option<tc::FnSig<'_>> {
        let head = self.store.fns.get(&item).filter(|head| head.has_body)?;
        Some(head.fn_sig(self.store.fn_output(item)?, self.store.tys.view()))
    }

    fn transitive_code_id(
        &self, item: ItemKey, dependencies: &[ItemKey],
    ) -> Result<ContentId, blaze_build::code_hash::FnCodeHashError> {
        use blaze_build::code_hash::FnCodeHashError;
        use blaze_scope::items_record::IncompleteReason;
        use super::code_id::DigestError;

        let (owner, text) = self.code_root(item).ok_or(FnCodeHashError::MissingBody)?;
        super::code_id::linked_code_id(
            self.names, self.store.sources, self.keys, item, owner, text, dependencies,
            &mut self.code_inputs.borrow_mut(), self.alloc,
        ).map_err(|error| match error {
            DigestError::Allocation(..) => FnCodeHashError::Alloc,
            DigestError::InvalidDependency(_) => FnCodeHashError::InvalidArguments,
            DigestError::Incomplete(reason) => {
                if reason == IncompleteReason::UnsupportedSource {
                    FnCodeHashError::MissingWorld
                } else {
                    FnCodeHashError::MissingBody
                }
            }
            DigestError::Unit(_) | DigestError::At(..) | DigestError::Roots(_) => FnCodeHashError::MissingBody,
        })
    }

    /// From the heads' table of statics (heads.rs `statics`, the checker's `Def::Static`).
    fn is_static(&self, item: ItemKey) -> bool {
        self.store.statics.contains_key(&item)
    }

    fn record(&self, key: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>> {
        let &idx = self.tables.and_then(|t| t.record_by_key.get(&key)).ok_or(Missing)?;
        let row = self.records.get(idx).ok_or(Missing)?;
        self.store.maps.read_inputs(row.inputs.as_ref());
        Ok(&row.record)
    }

    fn explicit_discriminant(&self, _: ItemKey, _: u32) -> Option<ItemKey> {
        None
    }

    /// By the records (front2/const_drop.rs): the ADT's impl of the `Drop` lang trait in its
    /// own bucket (blaze-typeck `adt_drop_impl`, as run.rs answers the builder); what is not
    /// made yet is noted in `project` as fills, made by `value_key`, and the step asked again.
    fn drop_impl(&self, ty: tc::PTy, ground: &mut PortableTys<'_>) -> Option<Result<Option<ItemKey>, blaze_build::BuildError>> {
        super::const_drop::drop_impl(self.names, self.keys, self.index, self.store, &self.project, ty, ground)
    }

    fn implements_trait(&self, concrete: tc::PTy, trait_: ItemKey, args: List, ground: &mut PortableTys<'_>) -> Option<Result<bool, blaze_build::BuildError>> {
        super::const_drop::implements_trait(self.names, self.keys, self.index, self.store, &self.project, concrete, trait_, args, ground)
    }

    /// core's `#[lang = "manually_drop"]` ADT (front2/const_drop.rs).
    fn manually_drop(&self) -> Option<Option<ItemKey>> {
        super::const_drop::manually_drop(self.names, self.index, &self.project)
    }

    /// The item paths `type_name` prints (the `TypeNames` impl below).
    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        Some(self)
    }

    /// The `Fn*` lang trait's method by the one map (front2/langs.rs `fn_trait_method`), as the
    /// run answers the builder (program.rs `lang_trait_fn`: the trait `#[lang]` names, its
    /// member filed with its head), so a closure's fn pointer here names the instance the run
    /// builds. A member is filed only once its trait's head is made: until then the head is
    /// noted as a fill (its want's refusal as a gap) in `project`, which [`Consts::value`]
    /// makes before it evaluates the need again, or refuses by name. `None` with nothing noted:
    /// the library declares no such lang trait, and the evaluator refuses the coercion by name.
    fn fn_trait_method(&self, which: blaze_build::FnTrait) -> blaze_consteval::FnTraitMethod {
        let (lang, name) = super::langs::fn_trait_method(which);
        self.lang_trait_method(lang, name)
    }

    fn deref_method(&self, mutbl: tc::Mutbl) -> blaze_consteval::FnTraitMethod {
        match mutbl {
            tc::Mutbl::Not => self.lang_trait_method(tc::LangItem::Deref, "deref"),
            tc::Mutbl::Mut => self.lang_trait_method(tc::LangItem::DerefMut, "deref_mut"),
        }
    }
}

impl<'n, S: NamesSource<'n>> ConstsWorld<'_, '_, 'n, S> {
    fn lang_trait_method(&self, lang: tc::LangItem, name: &str) -> blaze_consteval::FnTraitMethod {
        use blaze_consteval::FnTraitMethod::{Absent, Found, Pending};
        let Some(lib) = super::langs::lang_name(lang).and_then(|n| self.index.lang(n)) else { return Absent };
        let trait_ = super::keys::checker_of(lib);
        if let Some(method) = self.keys.filed_member(trait_, super::keys::MemberKind::Fn, name) {
            return Found(method);
        }
        let mut fills = Vec::new_in(Global);
        let mut gaps = Vec::new_in(Global);
        // The trait's head made and still no such member: the trait declares none (`Absent`,
        // which the evaluator refuses by name); not made yet: noted as a fill, and the
        // evaluation is asked again once it is (`Pending`, naming the trait).
        let method = match super::fill::want_of_item(self.names, lib) {
            Ok(want) if self.store.made(want) => return Absent,
            Ok(want) => {
                fills.push(super::world_items::Fill::Store(want));
                Pending { trait_ }
            }
            Err(e) => {
                gaps.push(super::world_items::Gap::Fill(e));
                Absent
            }
        };
        self.project.note(fills, gaps);
        method
    }
}

/// `core::any::type_name`'s item paths over the names source and store
/// (`super::type_name::item_path`, shared with the build seam).
impl<'n, S: NamesSource<'n>> blaze_build::type_name::TypeNames for ConstsWorld<'_, '_, 'n, S> {
    fn item_path(&self, item: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
        super::type_name::item_path(self.names, self.keys, self.store, item, out)
    }

    fn assoc_type_name(&self, trait_: ItemKey, name: blaze_typeck::Name, out: &mut dyn FnMut(&str)) -> bool {
        super::type_name::assoc_type_name(self.names, self.keys, trait_, name, out)
    }

    fn variant_name(&self, adt: ItemKey, variant: u32, out: &mut dyn FnMut(&str)) -> bool {
        super::type_name::variant_name(self.names, self.keys, adt, variant, out)
    }

    fn field_name(&self, adt: ItemKey, variant: u32, field: u32, out: &mut dyn FnMut(&str)) -> bool {
        super::type_name::field_name(self.names, self.keys, adt, variant, field, out)
    }
}

/// Where an evaluation starts ([`Consts::value_at`]): `item` at no arguments; a trait's
/// constant selected for a ground `Self` (a head's qualified path); or `item` at ground
/// arguments already in the evaluator's own table (an instance's need: const_at.rs); or a
/// constant at `at` of `owner`'s body (a `const { .. }` block, a promoted operand) at the
/// owner's ground `args`, whose body check runs INSIDE the evaluation ([`Consts::body_value`]).
#[derive(Clone, Copy)]
enum Root {
    Plain,
    SelfTy(tc::PNode),
    Args(List),
    Body { owner: ItemKey, at: BodyRoot, args: List },
}

#[derive(Clone, Copy)]
pub(super) enum HeadEval {
    Standalone,
    /// An outer value_listed already owns the dependency work list.
    Dependency,
}

impl<'n> Consts<'n> {
    fn ensure_index(&mut self, alloc: Alloc<'static>) -> &mut ConstsIndex<'n> {
        self.index.get_or_insert_with(|| ConstsIndex::new_in(alloc))
    }

    fn record_by_key(&self, key: RecordKey) -> Option<&Evaluated> {
        let &idx = self.index.as_ref()?.record_by_key.get(&key)?;
        self.records.get(idx)
    }

    fn record_by_instance(&self, instance: blaze_build::Instance) -> Option<&Evaluated> {
        let &idx = self.index.as_ref()?.record_by_instance.get(&instance)?;
        self.records.get(idx)
    }

    fn body_root_owner(&self, item: ItemKey) -> Option<ItemKey> {
        self.index.as_ref()?.body_roots.get(&item).map(|e| e.owner)
    }

    fn has_owner_body(&self, owner: ItemKey, pre: Option<PrecheckedBody<'_, '_, 'n>>) -> bool {
        let Some(ix) = self.index.as_ref() else {
            return false;
        };
        if pre.is_some_and(|p| p.owner == owner) && ix.prechecked_lits.contains_key(&owner) {
            return true;
        }
        ix.body_by_key.contains_key(&owner)
    }

    fn has_body(&self, item: ItemKey, pre: Option<PrecheckedBody<'_, '_, 'n>>) -> bool {
        let owner = self.body_root_owner(item).unwrap_or(item);
        self.has_owner_body(owner, pre)
    }

    fn insert_record(&mut self, alloc: Alloc<'static>, instance: blaze_build::Instance, record: ConstRecord<Alloc<'static>>, inputs: Option<super::heads::ConstInputs>) -> RecordKey {
        let key = record.key;
        let at = self.records.len();
        let ix = self.ensure_index(alloc);
        if let Some(&existing) = ix.record_by_key.get(&key) {
            ix.record_by_instance.entry(instance).or_insert(existing);
            return key;
        }
        for f in record.fns.iter() {
            ix.fn_by_key.entry(f.key).or_insert(f.instance);
        }
        for v in record.vtables.iter() {
            ix.vtable_by_key.entry(v.key).or_insert(v.vtable);
        }
        ix.record_by_key.insert(key, at);
        ix.record_by_instance.entry(instance).or_insert(at);
        self.records.push(Evaluated { instance, record, inputs });
        key
    }

    /// Head scalars lose their layout when filed. Check the whole expression,
    /// including pointer-sized intermediates in fixed-width results, before filing.
    pub(super) fn head_bits<S: NamesSource<'n>>(
        &mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, item: ItemKey,
        self_ty: Option<tc::PNode>, mode: HeadEval,
    ) -> Result<Option<u128>, ConstFail> {
        let unspecified = crate_layout(r, item)?.is_none();
        let alloc = r.store.work_alloc();
        let root = self_ty.map_or(Root::Plain, Root::SelfTy);
        let mut evaluate = |eval: &mut Self| match mode {
            HeadEval::Standalone => eval.value_at(r, prepared, item, root, None, None).map(int_of),
            HeadEval::Dependency => {
                let key = eval.value_key(r, prepared, item, root, None, None)?;
                eval.record_by_key(key).map(|row| int_of(&row.record)).ok_or(ConstFail::MissingRecord { item, key })
            }
        };
        let bits = evaluate(self)?;
        if bits.is_some() && unspecified {
            // Instance keys alone cannot distinguish B4 records from B8 records.
            let mut other = Self::new_in(alloc);
            other.unspecified_width = match self.unspecified_width {
                blaze_ty::PtrBytes::B8 => blaze_ty::PtrBytes::B4,
                blaze_ty::PtrBytes::B4 => blaze_ty::PtrBytes::B8,
            };
            if evaluate(&mut other)? != bits {
                return Err(ConstFail::Eval(format!("constant {item:?} depends on `target_pointer_width`").into_boxed_str()));
            }
        }
        Ok(bits)
    }

    /// The record of constant `item` (a checker key), evaluating every constant it needs first.
    pub fn value<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>,prepared: &Prepares<'n>, item: ItemKey) -> Result<&ConstRecord<Alloc<'static>>, ConstFail> {
        self.value_at(r, prepared, item, Root::Plain, None, None)
    }

    /// The record of `<Self as Trait>::NAME` for the ground type `self_ty` (a primitive, or
    /// an ADT with no generic arguments), where `declared` is the TRAIT's constant
    /// (front2/const_qpath.rs: a qualified path leaf of a head's constant expression). The
    /// impl is selected by the checker's solver (const_select.rs `select_made`, which makes
    /// the candidates of (trait, type) it asks for), and what it selects (the impl's
    /// definition, or the trait's default at `[self_ty]`) is evaluated as [`Consts::value`]
    /// evaluates any constant. No impl selected: [`ConstFail::NoImplConst`].
    pub fn trait_const_value<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, declared: ItemKey, self_ty: tc::PNode) -> Result<&ConstRecord<Alloc<'static>>, ConstFail> {
        self.value_at(r, prepared, declared, Root::SelfTy(self_ty), None, None)
    }

    /// The record of constant `item` at the ground arguments `args` (types of `from`, the
    /// build's ground table: front2/const_at.rs): `[Self, trait args..]` for a trait's constant
    /// as declared, whose impl's definition (or the trait's default) is selected at that `Self`
    /// (const_select.rs `select_made`, the checker's solver, making the records it asks for);
    /// the impl's arguments for an inherent impl's. The arguments are copied into this
    /// evaluator's own table first; every constant the value needs is evaluated first by the
    /// same work list as [`Consts::value`]'s (a cycle is the evaluator's typed refusal).
    /// `build` is the build's table of its checked fn bodies' closures: a closure type among
    /// `args` is laid out from its owner's facts there.
    pub fn value_with_args<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, item: ItemKey, from: tc::PTys<'_>, args: &[tc::PTy], build: Option<super::const_at::BuildFacts<'_>>, scratch: Alloc<'_>) -> Result<&ConstRecord<Alloc<'static>>, ConstFail> {
        let list = self.args_in_unit(item, from, args, r.store.work_alloc(), scratch)?;
        let build = build.map(|b| EvalBuild { closures: b.closures, coroutines: b.coroutines.map(|coroutines| BuildCoroutines { coroutines, ground: from }) });
        self.value_at(r, prepared, item, Root::Args(list), build, None)
    }

    /// The record of the constant at `root` of `owner`'s body (a `const { .. }` block, or a
    /// promoted borrow's operand) at the owner's ground arguments `args` (types of `from`): the
    /// owner's body is lowered and checked for this evaluator at most once per `owner`, and
    /// read from the root expression (`BodyRootEntry`) under `key` (const_at.rs `block_key` /
    /// `promoted_key`), then evaluated as any constant. `build` as [`Consts::value_with_args`]
    /// takes it.
    pub fn body_value<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, owner: ItemKey, root: BodyRoot, key: ItemKey, from: tc::PTys<'_>, args: &[tc::PTy], build: Option<super::const_at::BuildFacts<'_>>, scratch: Alloc<'_>) -> Result<&ConstRecord<Alloc<'static>>, ConstFail> {
        self.body_value_prechecked(r, prepared, owner, root, key, from, args, build, None, scratch)
    }

    /// Like [`Consts::body_value`], reusing a caller-supplied pre-lowered and pre-checked owner
    /// body (`prechecked`) when `prechecked.owner == owner` and proof capture is inactive
    /// (`const_proofs.is_none()`), avoiding any redundant lowering or typechecking of `owner`.
    pub(crate) fn body_value_prechecked<S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        prepared: &Prepares<'n>,
        owner: ItemKey,
        root: BodyRoot,
        key: ItemKey,
        from: tc::PTys<'_>,
        args: &[tc::PTy],
        build: Option<super::const_at::BuildFacts<'_>>,
        prechecked: Option<PrecheckedBody<'_, '_, 'n>>,
        scratch: Alloc<'_>,
    ) -> Result<&ConstRecord<Alloc<'static>>, ConstFail> {
        // The owner's body is prepared inside `value_at` (`Root::Body`), never before it: a head
        // that check makes may name a constant, and only inside the count (`Maps::evaluating`)
        // is that a need the work list evaluates first. Checked outside it, a caller whose
        // evaluator is taken (const_at's `Records`, `consts: None`) had check.rs `make` file
        // the head's anonymous constant as "no constant evaluator" in `anon_failed` for good,
        // and every later check of a body using that head refused (tempo t2115d: RawVec's
        // `new_in`, a head's `1 << 0`).
        let list = self.args_in_unit(key, from, args, r.store.work_alloc(), scratch)?;
        let build = build.map(|b| EvalBuild { closures: b.closures, coroutines: b.coroutines.map(|coroutines| BuildCoroutines { coroutines, ground: from }) });
        self.value_at(r, prepared, key, Root::Body { owner, at: root, args: list }, build, prechecked)
    }

    /// The fn instance that key `key` names in a record this evaluator made (each record names
    /// the instance every fn word of its value was made from: blaze-consteval
    /// `ConstRecord::fns`), its arguments copied from this evaluator's own type table, where
    /// they were made, into `ground` (the build's): the seam's `FrontEnd::const_fn_instance`.
    /// Read from the record, never searched for among the program's fns, so a generic fn's
    /// instance (`const G: fn(u8) -> u8 = id::<u8>;`), a fn declared inside the constant's own
    /// block (std's `thread_local!` expansion) and a closure's `call_once` are answered alike.
    /// Equal keys name equal instances (the key is a hash of the fn's code identity and its
    /// arguments as trees), so the first record naming it answers. `None`: no record names the
    /// key, or its arguments do not copy (a full table): the builder refuses by name.
    pub fn fn_instance(&self, key: blaze_build::InstanceKey, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Option<blaze_build::Instance> {
        let instance = self.index.as_ref()?.fn_by_key.get(&key).copied()?;
        let (unit, _, _) = self.unit.as_ref()?;
        let from = unit.view();
        let args = from.list(instance.args).ok()?;
        let args = super::const_at::copy_ground(from, args, ground, scratch).ok()?;
        Some(blaze_build::Instance { item: instance.item, args })
    }

    /// The vtable reference that key `key` names in a record this evaluator made (blaze-consteval
    /// `ConstRecord::vtables`), its concrete type and trait arguments copied from this evaluator's
    /// ground table into `ground`: the seam's `FrontEnd::const_vtable_ref`.
    pub fn vtable_ref(&self, key: blaze_build::vtable::VtableKey, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Option<blaze_build::vtable::VtableRef> {
        let vtable = self.index.as_ref()?.vtable_by_key.get(&key).copied()?;
        let (unit, _, _) = self.unit.as_ref()?;
        let from = unit.view();
        // A table of &dyn Trait often has a distinct non-generic ADT per
        // entry. Such a node has no table-local children to walk or remap.
        let concrete = if let tc::PNode::Adt(item, List::EMPTY) = from.node(vtable.concrete).ok()? {
            ground.intern(tc::PNode::Adt(item, List::EMPTY)).ok()?
        } else {
            let list = super::const_at::copy_ground(from, &[vtable.concrete], ground, scratch).ok()?;
            *ground.view().list(list).ok()?.first()?
        };
        let args = from.list(vtable.args).ok()?;
        let args = super::const_at::copy_ground(from, args, ground, scratch).ok()?;
        Some(blaze_build::vtable::VtableRef { concrete, principal: vtable.principal, args, slot_mask: vtable.slot_mask })
    }

    /// `args` (types of `from`, all ground) copied into this evaluator's own type table, as
    /// one list of it.
    /// `alloc` is the store's: the unit's tables are kept with the evaluator.
    fn args_in_unit(&mut self, item: ItemKey, from: tc::PTys<'_>, args: &[tc::PTy], alloc: Alloc<'static>, scratch: Alloc<'_>) -> Result<List, ConstFail> {
        let (mut ground, layout, codes) = self.unit.take().unwrap_or_else(|| (PortableTys::new_in(alloc), ConstLayouts::default(), Codes::new_in(alloc)));
        let list = super::const_at::copy_ground(from, args, &mut ground, scratch).map_err(|why| ConstFail::Eval(format!("constant {item:?}: its arguments: {why}").into_boxed_str()));
        self.unit = Some((ground, layout, codes));
        list
    }

    /// The root of an evaluation that starts at constant `item` at ground `args` (a list of
    /// `ground`): a trait's constant is selected by the checker's solver with the records'
    /// fill loop (const_select.rs `select_made`): the impl's definition at the impl's
    /// arguments, or the trait's default at `args`. Any other constant is its own root.
    fn select_args<S: NamesSource<'n>>(&self, r: &mut Records<'_, 'n, S>, item: ItemKey, args: List, ground: &mut PortableTys<'_>, alloc: Alloc<'_>) -> Result<(ItemKey, List), ConstFail> {
        let Some(trait_) = self.trait_of_const(&*r, item) else {
            return Ok((item, args));
        };
        super::const_select::select_made(r, item, trait_, args, ground, alloc)
    }

    /// The root of an evaluation that starts at the trait's constant `declared` for the
    /// ground `self_ty`: `[self_ty]` as the arguments, selected as [`Consts::select_args`]
    /// selects them.
    fn select_root<S: NamesSource<'n>>(&self, r: &mut Records<'_, 'n, S>, declared: ItemKey, self_ty: tc::PNode, ground: &mut PortableTys<'_>, alloc: Alloc<'_>) -> Result<(ItemKey, List), ConstFail> {
        let Some(trait_) = self.trait_of_const(&*r, declared) else {
            return Err(ConstFail::TraitConstNoSelf { item: declared, constant: declared });
        };
        let table_error = |error| ConstFail::body_table(declared, error);
        let self_arg = ground.intern(self_ty).map_err(table_error)?;
        let args = ground.intern_list(&[self_arg]).map_err(table_error)?;
        super::const_select::select_made(r, declared, trait_, args, ground, alloc)
    }

    /// The trait that declares `item`, when `item` is a trait's associated constant
    /// ([`ConstsWorld::trait_const`], over the records as they are now).
    fn trait_of_const<S: NamesSource<'n>>(&self, r: &Records<'_, 'n, S>, item: ItemKey) -> Option<ItemKey> {
        match r.keys.origin(item)? {
            super::keys::Origin::Member { container, kind: super::keys::MemberKind::Const, .. }
                if is_trait_container(r.names, r.keys, r.store, *container) =>
            {
                Some(*container)
            }
            super::keys::Origin::Item(_) | super::keys::Origin::Member { .. } => None,
        }
    }

    /// [`Consts::value`] (`self_ty` is `None`: `item` at no arguments), or
    /// [`Consts::trait_const_value`] (`item` is a trait's constant, selected for `self_ty`).
    /// `build`: the build's closure facts, when an instance asked (const_at.rs).
    fn value_at<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, item: ItemKey, root: Root, build: Option<EvalBuild<'_>>, prechecked: Option<PrecheckedBody<'_, '_, 'n>>) -> Result<&ConstRecord<Alloc<'static>>, ConstFail> {
        // Counted in and out (`Maps::evaluating`): a head that needs a constant while this
        // runs finds the evaluator BUSY (`ConstFail::Nested`, which the work list below
        // reads), where a caller with no evaluator at all has the head refused by name
        // (check.rs `make`). Track the exact `NeedConst` key on `Store::active_consts` so
        // provisional impls are visible ONLY while the constant they wait on is active.
        let active_before = r.store.active_consts_len();
        let root_need = r.keys.library_in(r.names, item).or_else(|| {
            matches!(r.keys.origin(item), Some(super::keys::Origin::Member { kind: super::keys::MemberKind::Anon, .. }))
                .then(|| super::anon::need_key(item))
        });
        if let Some(need) = root_need {
            r.store.push_active_const(need);
        }
        r.store.maps.evaluating.set(r.store.maps.evaluating.get().saturating_add(1));
        let out = self.value_listed(r, prepared, item, root, build, prechecked);
        r.store.truncate_active_consts(active_before);
        let left = r.store.maps.evaluating.get().saturating_sub(1);
        r.store.maps.evaluating.set(left);
        if left == 0 {
            r.store.clear_all_provisional();
            if let Some(b) = r.buckets.as_ref() {
                b.clear_provisional();
            }
        } else if let Some(need) = root_need {
            if r.store.clear_provisional_for(need) {
                if let Some(b) = r.buckets.as_ref() {
                    b.clear_provisional();
                }
            }
        }
        out
    }

    /// [`Consts::value_at`]'s work: the root's evaluation, with every constant it needs first.
    fn value_listed<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, item: ItemKey, root: Root, build: Option<EvalBuild<'_>>, prechecked: Option<PrecheckedBody<'_, '_, 'n>>) -> Result<&ConstRecord<Alloc<'static>>, ConstFail> {
        // A work list of the constants to evaluate FIRST, innermost last: a head made while a
        // body of the evaluation was checked names one (front2/const_open.rs `needed_first`:
        // `[u8; size_of::<Self>()]` on a method of `u8`, met when `u8::MAX` is checked). The
        // failed evaluation is dropped whole, the constant evaluated and filed
        // ([`Consts::first`]), and the failed one evaluated again: never a nested evaluation.
        // One already on the list needs itself: the refusal it failed with is returned.
        let active_before = r.store.active_consts_len();
        // Lives across body checks (which reset the per-body scratch): the store's allocator.
        let mut firsts: Vec<LibKey, Alloc<'static>> = Vec::new_in(r.store.tys.alloc());
        let mut rounds = 0u32;
        let result = loop {
            let step = match firsts.last().copied() {
                None => self.value_key(r, prepared, item, root, build, prechecked).map(Some),
                Some(c) => self.first(r, prepared, c).map(|()| None),
            };
            match step {
                Ok(Some(key)) => break Ok(key),
                Ok(None) => {
                    if let Some(done_c) = firsts.pop() {
                        r.store.pop_active_const(done_c);
                        if r.store.clear_provisional_for(done_c) {
                            if let Some(b) = r.buckets.as_ref() {
                                b.clear_provisional();
                            }
                        }
                    }
                }
                Err(e) => {
                    let Some(c) = super::const_open::needed_first(&e) else { break Err(e) };
                    // Any constant `check::eval_len` evaluates (a plain item, an impl/trait
                    // member, an anonymous constant, an inherent/assoc leaf, or a qualified
                    // `<T as Trait>::NAME` leaf) is answered here by `Consts::first`. A key
                    // already on `firsts` or `r.store.active_consts` is a genuine cycle.
                    if rounds >= super::const_open::MOST_FIRSTS
                        || firsts.contains(&c)
                        || r.store.has_active_const(c)
                        || (firsts.is_empty() && super::keys::checker_of(c) == item)
                    {
                        break Err(e);
                    }
                    rounds += 1;
                    firsts.push(c);
                    r.store.push_active_const(c);
                }
            }
        };
        r.store.truncate_active_consts(active_before);
        let mut cleared = false;
        while let Some(c) = firsts.pop() {
            cleared |= r.store.clear_provisional_for(c);
        }
        if cleared {
            if let Some(b) = r.buckets.as_ref() {
                b.clear_provisional();
            }
        }
        let key = result?;
        self.record_by_key(key).map(|x| &x.record).ok_or(ConstFail::MissingRecord { item, key })
    }

    /// Evaluates `c` (and any constants it needs first, via `const_open::needed_first`) using
    /// this evaluator and files its value in `r.store.maps`, as `check::eval_len` does. Called
    /// when remaking waiting impl constants inside [`super::const_inherent::first`], where
    /// `r.consts` is currently taken by this evaluator.
    pub(super) fn eval_const_need<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, c: LibKey) -> Result<(), ConstFail> {
        let active_before = r.store.active_consts_len();
        // Lives across body checks (which reset the per-body scratch): the store's allocator.
        let mut firsts: Vec<LibKey, Alloc<'static>> = Vec::new_in(r.store.tys.alloc());
        firsts.push(c);
        r.store.push_active_const(c);
        let mut rounds = 0u32;
        let result = loop {
            let Some(&top) = firsts.last() else { break Ok(()) };
            match self.first(r, prepared, top) {
                Ok(()) => {
                    if let Some(done_c) = firsts.pop() {
                        r.store.pop_active_const(done_c);
                        if r.store.clear_provisional_for(done_c) {
                            if let Some(b) = r.buckets.as_ref() {
                                b.clear_provisional();
                            }
                        }
                    }
                }
                Err(e) => {
                    let Some(next) = super::const_open::needed_first(&e) else { break Err(e) };
                    if rounds >= super::const_open::MOST_FIRSTS
                        || firsts.contains(&next)
                        || r.store.has_active_const(next)
                    {
                        break Err(e);
                    }
                    rounds += 1;
                    firsts.push(next);
                    r.store.push_active_const(next);
                }
            }
        };
        r.store.truncate_active_consts(active_before);
        let mut cleared = false;
        while let Some(done_c) = firsts.pop() {
            cleared |= r.store.clear_provisional_for(done_c);
        }
        if cleared {
            if let Some(b) = r.buckets.as_ref() {
                b.clear_provisional();
            }
        }
        result
    }

    /// The evaluated primitive type (`bool`, `char`, float or integer) of the checked
    /// constant body `item`, when known.
    pub fn body_prim_ty(&self, item: ItemKey) -> Option<tc::PNode> {
        let body = self.bodies.get(*self.index.as_ref()?.body_by_key.get(&item)?)?;
        let root = body.typeck.root;
        let ty = *body.checked.expr_ty.get(usize::try_from(root.0).ok()?)?;
        let node = *body.checked.types.view().get(ty)?;
        matches!(node, tc::PNode::Bool | tc::PNode::Char | tc::PNode::Float(_) | tc::PNode::Int(_) | tc::PNode::Uint(_)).then_some(node)
    }

    /// Evaluates the constant `c` a head or a body's conversion needs before an evaluation
    /// can go on ([`Consts::value_at`]'s work list) and files it exactly as `check::eval_len`
    /// files the one it is asked: its bits in `Maps::const_bits` (and `const_lens` when they
    /// fit 64 bits); an ANONYMOUS constant the evaluator refuses is filed in
    /// `Maps::anon_failed`, so the head that wrote it is refused by name and only that head.
    /// A failure that itself names a constant to evaluate first is returned for the list.
    fn first<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, c: LibKey) -> Result<(), ConstFail> {
        // A qualified constant leaf `<T as Trait>::NAME` asked while this evaluation ran
        // (front2/const_qpath.rs): answered and filed with this evaluator.
        if let Some(done) = super::const_qpath::first(self, r, prepared, c) {
            return done;
        }
        // An inherent/associated constant leaf a head asked while this evaluation ran
        // (front2/const_inherent.rs): answered and filed with this evaluator.
        if let Some(done) = super::const_inherent::first(self, r, prepared, c) {
            return done;
        }
        let item = super::keys::checker_of(c);
        let anonymous = super::anon::need_key(item) == c;
        super::anon::file_asked(&mut *r.store, &mut *r.keys).map_err(|e| e.into_const_fail(c))?;
        let (bits, prim_ty) = match self.head_bits(r, prepared, item, None, HeadEval::Dependency) {
            Ok(bits) => (bits, self.body_prim_ty(item)),
            Err(e) if anonymous => return e.file_anonymous(&mut r.store.maps, c),
            Err(e) => return Err(e),
        };
        match bits {
            Some(bits) => {
                r.store.maps.file_bits_with_ty(c, bits, prim_ty);
                if let Ok(v) = u64::try_from(bits) {
                    r.store.maps.const_lens.insert(c, v);
                }
                Ok(())
            }
            None if anonymous => {
                r.store.maps.noted_const_result(c);
                r.store.maps.anon_failed.insert(c, Box::from("its value is not an integer of at most 16 bytes"));
                Ok(())
            }
            None => Err(ConstFail::NotUsize { item }),
        }
    }

    /// One evaluation of [`Consts::value_at`]'s root: the key of its record (kept in
    /// `self.records`), or the refusal.
    fn value_key<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, item: ItemKey, root: Root, build: Option<EvalBuild<'_>>, prechecked: Option<PrecheckedBody<'_, '_, 'n>>) -> Result<RecordKey, ConstFail> {
        let alloc = r.store.work_alloc();
        // Plain values and synthetic body roots need no trait selection.
        // Replay proof reads before touching target cfg or moving the unit.
        let direct = match root {
            Root::Plain => Some(List::EMPTY),
            Root::Body { args, .. } => Some(args),
            Root::SelfTy(_) | Root::Args(_) => None,
        };
        if let Some(args) = direct {
            let instance = blaze_build::Instance { item, args };
            if let Some(done) = self.record_by_instance(instance) {
                r.store.maps.read_inputs(done.inputs.as_ref());
                return Ok(done.record.key);
            }
        }
        let active_pre = if r.store.maps.const_proofs.is_none() {
            prechecked
        } else {
            None
        };
        let (target, arch) = crate_layout(r, match root {
            Root::Body { owner, .. } => owner,
            Root::Plain | Root::SelfTy(_) | Root::Args(_) => item,
        })?.unwrap_or_else(|| (TargetLayout::new(self.unspecified_width), LayoutArch::Other));
        // A body's constant: ensure its owner's body is available once (reusing `prechecked`
        // when supplied, otherwise lowering + checking `owner` once into `self.bodies`), and
        // record this constant's lightweight `(owner, root, skip_adjusts)` entry in `body_roots`.
        if let Root::Body { owner, at, .. } = root {
            self.ensure_body_root(r, prepared, owner, at, item, active_pre, build, target)?;
        }
        let (mut ground, mut layouts, mut codes) = self.unit.take().unwrap_or_else(|| (PortableTys::new_in(alloc), ConstLayouts::default(), Codes::new_in(alloc)));
        let root = match root {
            Root::Plain => Ok((item, List::EMPTY)),
            Root::SelfTy(node) => self.select_root(r, item, node, &mut ground, alloc),
            Root::Args(list) | Root::Body { args: list, .. } => self.select_args(r, item, list, &mut ground, alloc),
        };
        let (item, root_args) = match root {
            Ok(root) => root,
            Err(e) => {
                self.unit = Some((ground, layouts, codes));
                return Err(e);
            }
        };
        // A root ask does not go through ConstWorld::record as a nested value
        // read does. The same evaluator and ground table serve both.
        let instance = blaze_build::Instance { item, args: root_args };
        if direct.is_none() {
            if let Some(done) = self.record_by_instance(instance) {
                r.store.maps.read_inputs(done.inputs.as_ref());
                let key = done.record.key;
                self.unit = Some((ground, layouts, codes));
                return Ok(key);
            }
        }
        let mut settle = Settle::new(Need { kind: NeedKind::Value, item, args: root_args }, MOST_NEEDS, alloc);
        let mut last = None;
        let mut out = Ok(());
        let mut steps = 0u32;
        // The callees whose missing record (an impl's fn's signature) this evaluation made
        // (const_fn_fact.rs `answer`): each at most once. Lives across the bodies the loop
        // checks: the store's allocator, not the per-body scratch.
        let mut made: Vec<ItemKey, Alloc<'static>> = Vec::new_in(r.store.tys.alloc());
        while let Some(n) = settle.next() {
            steps += 1;
            if steps > MOST_STEPS {
                out = Err(ConstFail::Steps { item, last: n });
                break;
            }
            // A trait's constant has `Self` among its parameters: a need for it with no
            // arguments has no impl to select ([`ConstFail::TraitConstNoSelf`]).
            let of_a_trait = self.trait_of_const(&*r, n.item).is_some();
            if of_a_trait && ground.view().list(n.args).map_or(true, |l| l.is_empty()) {
                out = Err(ConstFail::TraitConstNoSelf { item, constant: n.item });
                break;
            }
            // Machine::code needs the checked body for every fresh value.
            // Supply it here for dependencies as well as the root, avoiding
            // a guaranteed failed evaluation and extra Body need per child.
            if !self.has_body(n.item, active_pre) {
                let owner = self.body_root_owner(n.item).unwrap_or(n.item);
                if let Err(cause) = self.check_one(r, prepared, owner, target) {
                    // Leave pending needs visible to the work list. Annotate a
                    // final refusal while its item names and source are available.
                    out = Err(cause.required_by(r, item, owner));
                    break;
                }
                if n.kind == NeedKind::Body {
                    settle.done();
                }
                continue;
            }
            let capture = r.store.maps.capture_const(alloc);
            let definers = self.definers.get_or_insert_with(|| super::tait::Definers::new_in(alloc));
            let world = ConstsWorld {
                names: r.names,
                code_inputs: core::cell::RefCell::new(blaze_hash::HashMap::new_in(alloc)),
                keys: r.keys,
                index: r.index,
                store: r.store,
                bodies: &self.bodies,
                records: &self.records,
                tables: self.index.as_ref(),
                prechecked: active_pre,
                table_error: core::cell::OnceCell::new(),
                selected: core::cell::Cell::new(None),
                project: super::const_project::ProjectAsk::new(r.buckets.as_ref()),
                alloc,
                closures: Closures { own: self.closures.as_ref(), build: build.map(|b| b.closures) },
                coroutines: build.and_then(|b| b.coroutines),
                definers,
            };
            let layout = layouts.for_target((target, arch), alloc);
            let answer = if capture.is_some() {
                // A fresh recorder per attempt requires replaying all reads.
                value_of(&world, layout, &mut codes, n.item, n.args, &mut ground, Limits::DEFAULT, alloc)
            } else {
                settle.evaluate(&world, layout, &mut codes, &mut ground, Limits::DEFAULT)
            };
            let selected = world.selected.take();
            // The evaluator represents a revoked const qualifier and a legacy
            // missing qualifier alike. Recover the policy at the actual call site.
            let called = match &answer {
                Err(e) => match e.refusal {
                    Refusal::NotConstFn { item: callee } => {
                        let caller = e.at.map_or(e.constant, |at| at.body);
                        Some((callee, Err(world.const_eval_call_decision(caller, callee))))
                    }
                    Refusal::FnFact { item: callee, fact } => Some((callee, Ok(fact))),
                    Refusal::Overflow { .. } | Refusal::DivByZero | Refusal::RemByZero | Refusal::ShiftTooFar { .. } | Refusal::IndexOutOfBounds { .. }
                    | Refusal::Uninit { .. } | Refusal::OutOfBounds { .. } | Refusal::Misaligned { .. } | Refusal::Dangling
                    | Refusal::PointerAsInt | Refusal::IntAsPointer | Refusal::PartialPointer { .. } | Refusal::PointerCompare
                    | Refusal::WriteToImmutable | Refusal::MutableStatic { .. } | Refusal::UnstableConstFn { .. }
                    | Refusal::UnknownIntrinsic { .. } | Refusal::InvalidBool { .. } | Refusal::InvalidChar { .. }
                    | Refusal::InvalidTag { .. } | Refusal::InvalidRange { .. } | Refusal::TransmuteSize { .. }
                    | Refusal::Unreachable | Refusal::NonzeroOnZero { .. } | Refusal::Panic { .. }
                    | Refusal::DiscriminantOverflow { .. } | Refusal::StepLimit { .. } | Refusal::MemoryLimit { .. }
                    | Refusal::CallDepth { .. } | Refusal::Cycle { .. } | Refusal::Unsupported { .. } | Refusal::Malformed { .. }
                    | Refusal::Literal(..) | Refusal::Missing { .. } | Refusal::NeedsDrop { .. } | Refusal::Projection { .. }
                    | Refusal::FieldGround { .. } | Refusal::NoSize { .. } => None,
                },
                Ok(_) => None,
            };
            let asked = world.project.into_asked();
            let table_error = world.table_error.into_inner();
            let inputs = r.store.maps.finish_capture(capture);
            if let Some((owner, error)) = table_error {
                out = Err(ConstFail::body_table(owner, error));
                break;
            }
            let step = match answer {
                Ok(Answer::Done(rec)) => {
                    let key = self.insert_record(alloc, blaze_build::Instance { item: n.item, args: n.args }, rec, inputs);
                    last = Some(key);
                    settle.done();
                    Ok(())
                }
                Ok(Answer::Need(m)) => settle.need(m).map_err(|e: ConstError<'_>| {
                    if let Refusal::Cycle { chain } = &e.refusal {
                        cycle_of(&*r, chain)
                    } else {
                        ConstFail::Eval(format!("{e}").into_boxed_str())
                    }
                }),
                Err(e) => {
                    if let Some(failure) = e.as_const_try_failure() {
                        out = Err(ConstFail::Try(failure));
                        break;
                    }
                    // The layout met an ADT whose row the store has not made (`size_of::<S>()`:
                    // blaze-consteval's layout.rs turns the layout's `NoAdt` into this typed
                    // refusal): the row is made now and the same need is evaluated again
                    // (`settle.next()` gives it again; a refusal caches no layout). Each ADT
                    // is made at most once (`adt_row` refuses one already made), and every
                    // round counts against `MOST_STEPS`.
                    let no_adt = if let Refusal::Missing { what: "ADT definition", item } = e.refusal {
                        Some(item)
                    } else {
                        None
                    };
                    // A layout or `needs_drop` met an opaque type whose defining fn has not been
                    // checked here yet (e.g. `std::backtrace::Backtrace`'s `LazyResolve` under
                    // `SizedTypeProperties::LAYOUT`): check that fn's body once (recording its
                    // hidden type and any closures in `self.bodies`/`self.closures`) and retry.
                    let no_opaque_owner = if let Refusal::Missing {
                        what: "opaque defining body" | "closure facts" | "coroutine facts", item,
                    } = e.refusal {
                        Some(item)
                    } else {
                        None
                    };
                    // `<T as Trait>::NAME` reached at a ground `T` that the solver selected no
                    // definition for (const_select.rs, kept in `selected` by `resolve`): the
                    // step's refusal is that one, by name. A selection that asked for records
                    // (the impls of (trait, `T`), a header) noted them with the projections'
                    // and is answered below: made, and the same need evaluated again.
                    let no_impl = if matches!(e.refusal, Refusal::Missing { what: "impl for an associated item", .. }) {
                        selected
                    } else {
                        None
                    };
                    // A call of a `#[rustc_intrinsic]` fn the table does not hold (`free_fn_kind`
                    // answered `UnknownIntrinsic`): named by the item's written name, the same
                    // read `free_fn_kind` made, in this evaluation and every later one that runs
                    // the kept code.
                    let unknown = if let Refusal::UnknownIntrinsic { item } = e.refusal { Some(item) } else { None };
                    if let Refusal::UnstableConstFn { item: callee, .. } = e.refusal {
                        let feat = r
                            .store
                            .fns
                            .get(&callee)
                            .and_then(|f| f.const_unstable.as_ref())
                            .map_or("<unknown>", |u| u.feature.as_ref());
                        out = Err(ConstFail::UnstableConstFn {
                            callee,
                            shown: super::const_fn_fact::shown(r, callee),
                            feature: feat.into(),
                        });
                        break;
                    }
                    let text = format!("{e}").into_boxed_str();
                    match (called, unknown, no_adt, no_opaque_owner, no_impl) {
                        (Some((_, Err(Err(missing)))), _, _, _, _) => {
                            // The machine caches NotConstFn as final. A missing
                            // row must not leave that instruction in this unit.
                            codes = Codes::new_in(alloc);
                            Err(super::const_fn_fact::missing_metadata(r, missing))
                        }
                        (Some((callee, Err(Ok(decision)))), _, _, _, _) => {
                            let shown = super::const_fn_fact::shown(r, callee);
                            if decision.const_purity_denied() {
                                Err(ConstFail::Purity { callee, shown, decision })
                            } else {
                                Err(ConstFail::NotConstFn { callee, shown })
                            }
                        }
                        (Some((callee, Ok(fact))), _, _, _, _) => match super::const_fn_fact::answer(r, &mut made, callee, fact) {
                            // The fact was made: the code holding the refusal is pending
                            // (blaze-consteval machine/late.rs `Wait::FnFact`), so the
                            // evaluator compiles it again; the same need is evaluated again.
                            Ok(()) => continue,
                            Err(e) => Err(e),
                        },
                        (None, Some(item), _, _, _) => Err(match r.keys.library_in(r.names, item).and_then(|lib| written_name(r.names, lib)) {
                            Some(name) => ConstFail::UnknownIntrinsic { item, name: Box::from(name) },
                            // Not reached: `free_fn_kind` answers `UnknownIntrinsic` only after
                            // reading this name; the evaluator's own text names the item and why.
                            None => ConstFail::Eval(text),
                        }),
                        (None, None, Some(adt), _, _) => match adt_row(r, n.item, adt) {
                            Ok(()) => continue,
                            Err(e) => Err(e),
                        },
                        (None, None, None, Some(owner), _) => {
                            if self.has_owner_body(owner, active_pre) {
                                Err(ConstFail::Eval(text))
                            } else {
                                match self.check_one(r, prepared, owner, target) {
                                    Ok(_) => continue,
                                    Err(cause) => Err(cause.required_by(r, item, owner)),
                                }
                            }
                        }
                        (None, None, None, None, Some(refused)) => Err(refused.into_fail()),
                        // A projection a type of the step holds (a field's `T::Storage`): the
                        // records its normalization needs are made now and the same need is
                        // evaluated again; one the solver refuses is named
                        // (front2/const_project.rs `answer`).
                        (None, None, None, None, None) => match super::const_project::answer(r, n.item, asked) {
                            // The fills change what a type grounds to: code that met the
                            // unanswered projection is not complete (blaze-consteval
                            // machine/late.rs), so the evaluator compiles that body again.
                            Some(Ok(())) => continue,
                            Some(Err(e)) => Err(e),
                            None => Err(ConstFail::Eval(text)),
                        },
                    }
                }
            };
            if let Err(e) = step {
                out = Err(e);
                break;
            }
        }
        self.unit = Some((ground, layouts, codes));
        out?;
        last.ok_or_else(|| ConstFail::Eval(format!("constant {item:?}: the evaluation settled with no record").into_boxed_str()))
    }

    /// Ensures `owner`'s checked body is available (reusing `prechecked` if its owner matches and
    /// proof capture is off, otherwise lowering and checking `owner` once into `self.bodies`) and
    /// caches the lightweight `(owner, root, skip_adjusts)` entry under `key` in `body_roots`.
    fn ensure_body_root<S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        prepared: &Prepares<'n>,
        owner: ItemKey,
        at: BodyRoot,
        key: ItemKey,
        prechecked: Option<PrecheckedBody<'_, '_, 'n>>,
        build: Option<EvalBuild<'_>>,
        target: blaze_ty::TargetLayout,
    ) -> Result<(), ConstFail> {
        let alloc = r.store.work_alloc();
        if let Some(pre) = prechecked.filter(|p| p.owner == owner) {
            first_diag(owner, pre.checked)?;
            let tv = pre.body.typeck.view(body_types(owner, &pre.body.tys, r.store)?);
            let exec = tc::CheckedExecBody::from_published(&tv, pre.checked)
                .ok_or_else(|| ConstFail::Eval("unprojected prechecked constant owner".into()))?;
            let has_lits = self.index.as_ref().is_some_and(|ix| ix.prechecked_lits.contains_key(&owner));
            if !has_lits {
                let view = pre.body.lowered.view();
                let text = pre.body.expanded_text.or_else(|| owner_text(r, owner))
                    .ok_or(ConstFail::Body { item: owner, error: BodyError::NoHead(owner) })?;
                let mut lits = LitTable::of(&view, &pre.body.typeck, text, r.store.tys.alloc()).map_err(|error| error.in_body(pre.body))?;
                lits.check_integers(owner, &pre.body.typeck, pre.checked, target, alloc)?;
                let hash = hash_text(text);
                if build.is_none() && !pre.checked.closures.is_empty() {
                    let generics = r.store.fns.get(&owner).map_or(0, |h| h.parent + h.own);
                    self.closures.get_or_insert_with(|| crate::run::ClosureTable::new(alloc)).add(&exec, generics, alloc);
                }
                self.ensure_index(alloc).prechecked_lits.insert(owner, PrecheckedLits { text, hash, lits });
            }
            let has_root = self.index.as_ref().is_some_and(|ix| ix.body_roots.contains_key(&key));
            if !has_root {
                let entry = resolve_body_root(owner, at, &pre.body.typeck, pre.checked)?;
                self.ensure_index(alloc).body_roots.insert(key, entry);
            }
            return Ok(());
        }
        let owner_idx = match self.index.as_ref().and_then(|ix| ix.body_by_key.get(&owner).copied()) {
            Some(idx) => idx,
            None => self.check_one(r, prepared, owner, target)?,
        };
        let has_root = self.index.as_ref().is_some_and(|ix| ix.body_roots.contains_key(&key));
        if !has_root {
            let entry = {
                let Some(b) = self.bodies.get(owner_idx) else {
                    return Err(ConstFail::Body { item: owner, error: BodyError::NoHead(owner) });
                };
                resolve_body_root(owner, at, &b.typeck, &b.checked)?
            };
            self.ensure_index(alloc).body_roots.insert(key, entry);
        }
        Ok(())
    }

    /// Lowers and checks the body of `item` (a constant, a static, a `const fn`, or the owner of
    /// const blocks / promoted borrows) once for the evaluator, returning its index in
    /// `self.bodies`.
    fn check_one<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, item: ItemKey, target: blaze_ty::TargetLayout) -> Result<usize, ConstFail> {
        if let Some(&existing) = self.index.as_ref().and_then(|ix| ix.body_by_key.get(&item)) {
            return Ok(existing);
        }
        let alloc = r.store.work_alloc();
        let capture = r.store.maps.capture_const(alloc);
        let result = self.checked_body(r, prepared, item);
        let inputs = r.store.maps.finish_capture(capture);
        let mut body = result?;
        body.lits.check_integers(item, &body.typeck, &body.checked, target, alloc)?;
        body.inputs = inputs;
        let idx = self.bodies.len();
        self.bodies.push(body);
        self.ensure_index(alloc).body_by_key.insert(item, idx);
        Ok(idx)
    }

    fn checked_body<S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, item: ItemKey) -> Result<ConstBody<'n>, ConstFail> {
        // A constant declared in a body has its head made first (const_open.rs `local_head`).
        super::const_open::local_head(r, item)?;
        let lowered = match r.keys.library_in(r.names, item) {
            Some(lib) => lower_fn(r.names, prepared, r.keys, r.store, lib),
            None => lower_member(r.names, prepared, r.keys, r.store, item),
        };
        // Lowering a member may make its head. Record the defining tokens even
        // on a refusal, retaining lowering's original diagnostic when it failed.
        let source = r.store.read_const_body(r.names, r.keys, item);
        let mut lowered = lowered.map_err(|error| ConstFail::Body { item, error })?;
        source.map_err(|error| ConstFail::Body { item, error })?;
        if !lowered.typeck.inline_fors.is_empty() {
            super::inline_for::expand_concrete_body(r, prepared, &mut lowered)
                .map_err(|error| ConstFail::Check { item, error })?;
        }
        let mut checked = {
            let spell = Spelling::of_body(&lowered).map_err(|why| ConstFail::Spelling { item, why })?;
            let scope = lowered.scope(&spell);
            check_body(r, &lowered, &scope).map_err(|error| ConstFail::Check { item, error })?
        };
        first_diag(item, &checked)?;
        if !super::program::publish_exec(&mut lowered, &mut checked, r.store.tys.alloc())
            .map_err(|error| ConstFail::Check { item, error })?
        {
            return Err(ConstFail::Eval("a verification function has no executable constant body".into()));
        }
        super::program::require_source_order(r.store, &lowered, &checked)
            .map_err(|error| ConstFail::Check { item, error })?;
        let (lits, text) = {
            let view = lowered.lowered.view();
            // A macro-bearing head anonymous constant may carry the enclosing item's generic
            // parameters into lowering/typeck so any expanded reference shadows same-named module
            // items instead of silently reading them. If the expanded expression still references
            // any generic parameter, refuse loudly; if the macro expanded it away (e.g. zerocopy's
            // `#[repr(transparent)]` padding check -> `0`), evaluation proceeds cleanly.
            if matches!(r.keys.origin(item), Some(super::keys::Origin::Member { kind: super::keys::MemberKind::Anon, .. }))
                && r.store.fns.get(&item).is_some_and(|h| !h.params.is_empty())
            {
                let uses_param = checked.expr_defs.column::<1>().iter().any(|d| matches!(d, tc::Def::TyParam(_)))
                    || checked.pat_defs.column::<1>().iter().any(|d| matches!(d, tc::Def::TyParam(_)))
                    || checked.types.view().nodes().any(|n| matches!(n, tc::PNode::Param(_) | tc::PNode::ConstParam(_)));
                if uses_param {
                    return Err(ConstFail::Eval("a constant expression over a generic parameter".into()));
                }
            }
            let text = owner_text(r, item).ok_or(ConstFail::Body { item, error: BodyError::NoHead(item) })?;
            let lits = LitTable::of(&view, &lowered.typeck, text, r.store.tys.alloc()).map_err(|error| error.in_body(&lowered))?;
            (lits, text)
        };
        // Its closures' facts, by the build's one rule (`run::ClosureTable::add`): a closure
        // written in a constant's body is laid out from the body that holds it, as a fn's is.
        // Its owner's parameters: the head's (a free constant has none and no row).
        if !checked.closures.is_empty() {
            let alloc = r.store.work_alloc();
            let generics = r.store.fns.get(&item).map_or(0, |h| h.parent + h.own);
            let tys = body_types(item, &lowered.tys, r.store)?;
            let view = lowered.typeck.view(tys);
            let exec = tc::CheckedExecBody::from_published(&view, &checked)
                .ok_or_else(|| ConstFail::Eval("unprojected constant owner".into()))?;
            self.closures.get_or_insert_with(|| crate::run::ClosureTable::new(alloc)).add(&exec, generics, alloc);
        }
        Ok(ConstBody { inputs: None, text, hash: hash_text(text), typeck: lowered.typeck, tys: lowered.tys, checked, lits })
    }
}

fn body_types<'a>(owner: ItemKey, tys: &'a tc::OwnTys<'_>, store: &'a Store<'_>) -> Result<tc::PTys<'a>, ConstFail> {
    tys.view(&store.tys).map_err(|error| ConstFail::body_table(owner, error))
}

fn first_diag(item: ItemKey, checked: &Checked<'_>) -> Result<(), ConstFail> {
    if let Some(d) = checked.diags.first() {
        return Err(ConstFail::Diag { item, code: format!("{:?}", d.code).into_boxed_str() });
    }
    Ok(())
}

fn owner_text<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, item: ItemKey) -> Option<&'n str> {
    match (r.store.locals.head(item), r.keys.library_in(r.names, item)) {
        // An item declared in a body: its kept text (the names library holds none for
        // it; body.rs `lower_fn_into` lowered it from the same text).
        (Some(local), _) => Some(local.text),
        (None, Some(lib)) => r.names.text_of(lib).map(|t| t.text),
        (None, None) => r.store.fns.get(&item).map(|f| super::tables::head::member_definition(r.names, r.keys, item, f)),
    }
}

/// Resolves a `const { .. }` block or promoted borrow within `owner`'s executable body into a
/// lightweight [`BodyRootEntry`] naming the root expression and any single expression whose outer
/// adjustments belong to the enclosing context (`Typed::skip_adjusts`).
fn resolve_body_root(owner: ItemKey, at: BodyRoot, typeck: &TypeckBody, checked: &Checked<'_>) -> Result<BodyRootEntry, ConstFail> {
    // Record keys use source IDs. Both prechecked and freshly lowered bodies
    // evaluate by dense ID, preserving source order among retained expressions.
    let dense = |id: ExprId, error: ConstFail| -> Result<ExprId, ConstFail> {
        if typeck.source_exprs.is_empty() {
            return Ok(id);
        }
        let Ok(i) = typeck.source_exprs.binary_search(&id) else { return Err(error) };
        blaze_own::blaze_int::len32(i).map(ExprId).map_err(|cause| {
            ConstFail::body_table(owner, tc::CheckError::Limit(tc::Limit::Narrowed(cause)))
        })
    };
    let at = match at {
        BodyRoot::Block(block) => BodyRoot::Block(dense(block, ConstFail::NotConstBlock { owner, block })?),
        BodyRoot::Promoted(borrow) => BodyRoot::Promoted(dense(borrow, ConstFail::NotPromoted { owner, borrow })?),
    };
    match at {
        BodyRoot::Block(block) => match usize::try_from(block.0).ok().and_then(|i| typeck.exprs.get(i)) {
            Some(tc::Expr::ConstBlock { .. }) => {
                // Adjustments on `block` itself belong to the enclosing expression (e.g.
                // `bytes!("...").to_vec()` puts `Bytes::deref` + autoref on the `const { .. }`
                // receiver); the const block's own record is its unadjusted value, and the
                // builder applies `block`'s adjustments after loading it (blaze-build walk.rs).
                Ok(BodyRootEntry { owner, root: block, skip_adjusts: Some(block) })
            }
            Some(tc::Expr::Missing | tc::Expr::Lit(..) | tc::Expr::Local(..) | tc::Expr::Path(..)
                | tc::Expr::Paren(..) | tc::Expr::Block { .. } | tc::Expr::If { .. } | tc::Expr::Let { .. }
                | tc::Expr::Match { .. } | tc::Expr::Loop { .. } | tc::Expr::Break { .. }
                | tc::Expr::Continue { .. } | tc::Expr::Return { .. } | tc::Expr::Become { .. }
                | tc::Expr::Call { .. } | tc::Expr::MethodCall { .. } | tc::Expr::Field { .. }
                | tc::Expr::TupleField { .. } | tc::Expr::Unary { .. } | tc::Expr::Binary { .. }
                | tc::Expr::Assign { .. } | tc::Expr::AssignOp { .. } | tc::Expr::Ref { .. }
                | tc::Expr::Cast { .. } | tc::Expr::Tuple { .. } | tc::Expr::Array { .. }
                | tc::Expr::Repeat { .. } | tc::Expr::Struct { .. } | tc::Expr::Record { .. }
                | tc::Expr::Index { .. } | tc::Expr::Closure { .. } | tc::Expr::FormatArgs { .. }
                | tc::Expr::Await(..) | tc::Expr::Do(..) | tc::Expr::Defer(..) | tc::Expr::AsyncBlock { .. }
                | tc::Expr::Underscore | tc::Expr::OffsetOf { .. } | tc::Expr::RawRef { .. }
                | tc::Expr::OutRef { .. } | tc::Expr::Asm { .. }) | None => {
                Err(ConstFail::NotConstBlock { owner, block })
            }
        },
        // The operand is evaluated; the builder borrows its row. Only a borrow THIS check
        // promoted: one it did not is a runtime temporary, never a constant.
        BodyRoot::Promoted(borrow) => {
            if checked.promoted.binary_search_by_key(&borrow.0, |x| x.0).is_err() {
                return Err(ConstFail::NotPromoted { owner, borrow });
            }
            match usize::try_from(borrow.0).ok().and_then(|i| typeck.exprs.get(i)) {
                Some(&tc::Expr::Ref { operand, .. }) => Ok(BodyRootEntry { owner, root: operand, skip_adjusts: None }),
                Some(&tc::Expr::Index { base, .. }) => {
                    // A promoted shared index base (`&[("/b", B)][..]`, `Checked::promoted`
                    // names the `Expr::Index`): the promoted value is `base` before its
                    // array-to-slice/deref adjustments.
                    Ok(BodyRootEntry { owner, root: base, skip_adjusts: Some(base) })
                }
                Some(_) => {
                    // A promoted autoref (`AdjustKind::Borrow { raw: false }` at index 0 —
                    // shared autorefs or mutable empty arrays) or shared overloaded `Deref`
                    // (`AdjustKind::Deref { overloaded: Some(Not) }` at index 0): the promoted
                    // value is `borrow`'s unadjusted value before its leading adjustment.
                    let adj_e = checked.adjusts.column::<0>();
                    let start = adj_e.partition_point(|e| e.0 < borrow.0);
                    let end = adj_e.partition_point(|e| e.0 <= borrow.0);
                    if start == end
                        || !matches!(
                            checked.adjusts.column::<1>().get(start),
                            Some(
                                tc::AdjustKind::Borrow { raw: false, .. }
                                    | tc::AdjustKind::Deref { overloaded: Some(tc::Mutbl::Not) }
                            )
                        )
                    {
                        return Err(ConstFail::NotPromoted { owner, borrow });
                    }
                    Ok(BodyRootEntry { owner, root: borrow, skip_adjusts: Some(borrow) })
                }
                None => Err(ConstFail::NotPromoted { owner, borrow }),
            }
        }
    }
}

/// Return a key in the defining crate for cfg lookup. A member inherits
/// its container's cfg, and anonymous constants can be owned by a module.
pub(super) fn defining_module<'n, S: NamesSource<'n>>(names: S, keys: &Keys, store: &Store<'n>, mut item: ItemKey) -> Option<LibKey> {
    // Each member edge consumes a distinct origin unless the map contains a cycle.
    for _ in 0..=keys.len() {
        if let Some(head) = store.fns.get(&item) {
            return Some(head.module);
        }
        if let Some(local) = store.locals.head(item) {
            return Some(local.module);
        }
        match keys.origin(item) {
            Some(super::keys::Origin::Member { container, .. }) => item = *container,
            Some(super::keys::Origin::Item(lib)) => return Some(*lib),
            None => return keys.library_in(names, item),
        }
    }
    None
}

pub(super) fn defining_layout<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, item: ItemKey) -> Result<TargetLayout, ConstFail> {
    defining_layout_from_cfg(r, item, super::types::layout_from_cfg)
}

/// Only synthetic units with empty cfg can be evaluated at both widths.
fn crate_layout<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, item: ItemKey) -> Result<Option<(TargetLayout, LayoutArch)>, ConstFail> {
    defining_layout_from_cfg(r, item, |atoms| {
        if atoms.is_empty() {
            return Ok(None);
        }
        super::types::layout_target_from_cfg(atoms).map(Some)
    })
}

fn defining_layout_from_cfg<'n, S: NamesSource<'n>, T>(
    r: &Records<'_, 'n, S>,
    item: ItemKey,
    decode: impl FnOnce(&[(&str, Option<&str>)]) -> Result<T, &'static str>,
) -> Result<T, ConstFail> {
    let unavailable = |reason| ConstFail::Body {
        item,
        error: BodyError::Head { item: super::anon::body_need_key(item), error: body_metadata_error(item, reason) },
    };
    let module = defining_module(r.names, r.keys, r.store, item)
        .ok_or_else(|| unavailable("no defining crate for constant target layout"))?;
    super::types::module_cfg(r.names, module).and_then(decode).map_err(unavailable)
}

/// A fully initialized root of at most 16 bytes, read as an unsigned integer.
pub fn int_of(record: &ConstRecord<Alloc<'_>>) -> Option<u128> {
    let root = record.data.allocs.first()?;
    if !root.relocs.is_empty() || root.bytes.len() > 16 || record.init_masks.len() != record.data.allocs.len() {
        return None;
    }
    // The evaluator zeroes unwritten bytes. Only the mask distinguishes them from real zeros.
    let words = record.init_masks.first()?.as_slice();
    if root.bytes.is_empty() {
        return words.is_empty().then_some(0);
    }
    let &[mask] = words else { return None };
    let required = (1u64 << root.bytes.len()) - 1;
    if mask & required != required {
        return None;
    }
    let mut v = 0u128;
    for (k, &b) in root.bytes.iter().enumerate() {
        v |= u128::from(b) << (8 * k);
    }
    Some(v)
}

#[cfg(test)]
#[test]
fn int_of_requires_an_initialized_root() {
    use blaze_consteval::DataRecord;
    use blaze_own::Vec;

    let alloc = Alloc::global();
    let value = (1u128 << 127) | 0x1234;
    let mut record = ConstRecord {
        key: RecordKey(ContentId([0; 32])),
        data: DataRecord::literal(&value.to_le_bytes(), alloc),
        init_masks: Vec::new_in(alloc),
        mut_statics: Vec::new_in(alloc),
        reads: Vec::new_in(alloc),
        fns: Vec::new_in(alloc),
        vtables: Vec::new_in(alloc),
        type_ids: Vec::new_in(alloc),
    };
    assert_eq!(int_of(&record), None);
    record.init_masks.push(Vec::new_in(alloc));
    assert_eq!(int_of(&record), None);
    record.init_masks[0].push(0xffff);
    assert_eq!(int_of(&record), Some(value));
    for byte in 0..16 {
        record.init_masks[0][0] = 0xffff ^ (1u64 << byte);
        assert_eq!(int_of(&record), None);
    }
    record.data = DataRecord::literal(&[0x34, 0x12], alloc);
    record.init_masks[0][0] = 0b11;
    assert_eq!(int_of(&record), Some(0x1234));
    record.init_masks[0].push(0);
    assert_eq!(int_of(&record), None);

    record.data = DataRecord::literal(&[], alloc);
    record.init_masks[0].clear();
    assert_eq!(int_of(&record), Some(0));
    record.init_masks.push(Vec::new_in(alloc));
    assert_eq!(int_of(&record), None);
}
