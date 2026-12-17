//! Canonical Union Type / Anonymous Enum Algebra (`blaze-ty::union_ty`).
//!
//! First-class compiler representation for structural union types (`A | B | C`), implementing
//! Blaze's union-type rules:
//!
//! 1. **Order-independent, lifetime-erased identity**: members are sorted by their lifetime-erased
//!    [`Ty`] key ([`crate::type_set::erase_regions`]), so `A | B | C` and `C | A | B` are
//!    structurally identical, and `&'a str | &'b str` collapses to one member. Two members that
//!    might instantiate to the same type (e.g., generic parameters `T | U` or `T | u32`) are
//!    rejected unless an explicit `T != U` [`DisjointBound`] rules out overlap.
//! 2. **Small local-tag representation**: each distinct union gets a compact local discriminant
//!    (`0` bytes for `<= 1` member or niche-elided, `u8` for `<= 256` members, `u16` otherwise)
//!    plus optimal payload size/alignment and niche-reuse hints ([`UnionLayout`]).
//! 3. **By-value widening only**: `A | B` widens by value to `A | B | C` via an O(N + M)
//!    compile-time `source_tag -> target_tag` re-tag table ([`UnionTy::widen_tag_map`]). Reference
//!    widening (`&(A | B)` -> `&(A | B | C)`) is explicitly rejected ([`UnionError::RefCannotWiden`])
//!    because local tag encodings differ across unions.
//! 4. **Type-safe narrowing**: matching a member `M` removes it from `U`, yielding `U \ {M}` as
//!    [`NarrowResult::Empty`], [`NarrowResult::Single`], or [`NarrowResult::Union`].
//! 5. **Fixed auto-traits & zero user impls**: only the fixed allowlist ([`AUTO_TRAITS`]:
//!    `Debug`, `Display`, `Error`, `Clone`, `Copy`, `PartialEq`, `Eq`, `Hash`, `Send`, `Sync`,
//!    `Unpin`) is automatically lifted when every member implements the trait; user-written `impl`
//!    blocks on union types are forbidden ([`UnionError::ImplForbidden`]) to avoid coherence issues.
//! 6. **No implicit union inference**: unannotated heterogeneous branches (`if c { 1u8 } else { "x" }`)
//!    never infer a union type ([`UnionError::NoImplicitUnion`]).

use core::alloc::Allocator;

use blaze_own::{Alloc, Vec, cap};

use crate::guarded::guard;

use crate::cx::TyCx;
use crate::flags::Flags;
use crate::ids::{Mutability, Ty};
use crate::type_set::erase_regions;
use crate::tys::{ConstKind, TyKind, Tys};

/// One member of a canonical [`UnionTy`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnionMember {
    /// Lifetime-erased canonical key used for ordering, deduplication, lookup, and widening.
    pub key: Ty,
    /// Full member type preserving concrete lifetimes.
    pub ty: Ty,
}

/// An explicit disjointness bound `T != U` proving two type expressions cannot instantiate to the
/// same concrete type. Stored symmetrically with `lhs <= rhs` (lifetimes erased).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DisjointBound {
    pub lhs: Ty,
    pub rhs: Ty,
}

impl DisjointBound {
    /// Constructs a canonicalized, symmetric `T != U` bound with lifetimes erased.
    pub fn new(cx: &mut TyCx<'_>, a: Ty, b: Ty, scratch: Alloc<'_>) -> Self {
        let ka = erase_regions(cx, a, scratch);
        let kb = erase_regions(cx, b, scratch);
        if ka <= kb {
            Self { lhs: ka, rhs: kb }
        } else {
            Self { lhs: kb, rhs: ka }
        }
    }

    /// Constructs a canonicalized `T != U` bound from already-erased keys.
    #[inline]
    pub const fn from_erased(a: Ty, b: Ty) -> Self {
        if a.index() <= b.index() {
            Self { lhs: a, rhs: b }
        } else {
            Self { lhs: b, rhs: a }
        }
    }
}

/// How identical lifetime-erased member keys (such as `&'a str | &'b str` or `A | A`) are handled
/// during union construction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DuplicatePolicy {
    /// Deduplicate identical erased keys into a single member (standard algebraic union identity:
    /// `&'a str | &'b str` is one member).
    CollapseIdentical,
    /// Reject any duplicate erased key with [`UnionError::DuplicateMember`].
    RejectDuplicate,
}

/// How a union value is being passed when checking widening eligibility.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WidenMode {
    /// Owned by-value move (`A | B` -> `A | B | C`): allowed via local re-tagging.
    ByValue,
    /// Behind a shared or mutable reference (`&(A | B)` -> `&(A | B | C)`): forbidden when the
    /// target union differs from the source union.
    ByRef(Mutability),
}

/// Errors produced by union construction, widening, narrowing, impl checks, or branch inference.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnionError {
    /// Construction, retagging, narrowing or match checking could not allocate storage.
    AllocationRefused(blaze_own::AllocFailure),
    /// The overlap walk exhausted its budget before reaching a decision.
    StepLimitExceeded,
    /// Local tags and widening maps can address at most 65,536 distinct members.
    TooManyMembers { count: usize },
    /// Two members have the same lifetime-erased key under [`DuplicatePolicy::RejectDuplicate`].
    DuplicateMember { key: Ty },
    /// Two members (involving generic params, aliases, or infer vars) might instantiate to the
    /// same type and no `T != U` [`DisjointBound`] rules out overlap.
    ParamOverlap { lhs: Ty, rhs: Ty },
    /// Source union contains a member not present in the target union.
    NotSubset { missing_member: Ty },
    /// Widening behind a reference (`&(A | B)` -> `&(A | B | C)`) is forbidden because local tags
    /// differ between distinct unions.
    RefCannotWiden,
    /// Queried or narrowed member is not present in this union.
    UnknownMember { key: Ty },
    /// A `match` arm matched a union member that was already covered by an earlier arm.
    RedundantArm { key: Ty },
    /// User-written `impl` blocks (inherent or trait) on a union type are forbidden.
    ImplForbidden,
    /// Unannotated heterogeneous branches (`if c { 1u8 } else { "x" }`) do not implicitly infer a
    /// union type.
    NoImplicitUnion { lhs: Ty, rhs: Ty },
}

blaze_own::enum_from!(UnionError { AllocationRefused(blaze_own::AllocFailure) });

impl<T: Copy> From<blaze_own::Refused<T>> for UnionError {
    fn from(refused: blaze_own::Refused<T>) -> Self {
        Self::AllocationRefused(refused.why)
    }
}

/// Niche availability of a single union member payload.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NicheKind {
    /// No unused bit patterns available for tag elision.
    None,
    /// `bool`-like niche: 1 byte, 2 valid values (`0..=1`), 254 niche states.
    Bool,
    /// Non-zero / non-null niche (e.g., `&T`, `NonZeroU32`, `fn()`): 1 unused state (`0`).
    NonZero,
    /// General niche with `invalid_values` unused states at byte `offset` within the payload.
    Range { offset: u32, invalid_values: u32 },
}

impl NicheKind {
    /// Maximum number of additional ZST variants that can be stored inside this niche.
    #[inline]
    pub const fn capacity(self) -> u32 {
        match self {
            NicheKind::None => 0,
            NicheKind::Bool => 254,
            NicheKind::NonZero => 1,
            NicheKind::Range { invalid_values, .. } => invalid_values,
        }
    }
}

/// Infers the built-in [`NicheKind`] of a primitive or reference [`Ty`].
pub fn niche_for_ty(tys: &Tys<'_>, ty: Ty) -> NicheKind {
    match tys.ty_kind(ty) {
        TyKind::Bool => NicheKind::Bool,
        TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::FnPtr(..) => NicheKind::NonZero,
        TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::SubByteInt(_)
        | TyKind::SmallFloat(_)
        | TyKind::Str
        | TyKind::Never
        | TyKind::Adt(..)
        | TyKind::Foreign(_)
        | TyKind::Array(..)
        | TyKind::Slice(_)
        | TyKind::Pat(..)
        | TyKind::RawPtr(..)
        | TyKind::FnDef(..)
        | TyKind::Dynamic(..)
        | TyKind::Closure(..)
        | TyKind::CoroutineClosure(..)
        | TyKind::Coroutine(..)
        | TyKind::CoroutineWitness(..)
        | TyKind::Tuple(_)
        | TyKind::Record(..)
        | TyKind::Union(_)
        | TyKind::Alias { .. }
        | TyKind::Param(_)
        | TyKind::Bound(..)
        | TyKind::Canonical(_)
        | TyKind::Placeholder(..)
        | TyKind::TyVar(_)
        | TyKind::IntVar(_)
        | TyKind::FloatVar(_)
        | TyKind::Error
        | TyKind::NotAType => NicheKind::None,
    }
}

/// Physical size, alignment, and niche metadata of a single union member.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MemberLayout {
    pub key: Ty,
    pub size: u32,
    pub align: u32,
    pub niche: NicheKind,
}

/// Failures specific to physical layout, separate from type-checking errors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnionLayoutError {
    AllocationRefused(blaze_own::AllocFailure),
    InvalidAlignment { key: Ty, align: u32 },
    MissingMember { key: Ty },
    ConflictingMember { key: Ty },
    Overflow,
}

/// A residual requires exactly one decision per canonical member.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnionMaskError {
    Length { expected: usize, actual: usize },
    AllocationRefused(blaze_own::AllocFailure),
}

/// Computed local-tag physical layout of a canonical [`UnionTy`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnionLayout {
    /// Local discriminant size in bytes:
    /// - `0` when `<= 1` member or when `niche_reused` is `true`
    /// - `1` (`u8`) when `2..=256` members
    /// - `2` (`u16`) when `257..=65536` members
    pub tag_bytes: u32,
    /// Byte offset of the payload within the union (`0` when `tag_bytes == 0`).
    pub payload_offset: u32,
    /// Maximum payload size across all members.
    pub payload_size: u32,
    /// Total union size in bytes, rounded up to a multiple of `align`.
    pub size: u32,
    /// Total union alignment in bytes.
    pub align: u32,
    /// `true` iff a member's niche absorbs the local discriminant (zero extra tag bytes).
    pub niche_reused: bool,
    /// Canonical member index providing the reused niche, if `niche_reused` is `true`.
    pub niche_member: Option<u32>,
}

/// The exact fixed set of traits automatically implemented for a union `A | B | ...` whenever
/// every member implements the trait.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AutoTrait {
    Debug,
    Display,
    Error,
    Clone,
    Copy,
    PartialEq,
    Eq,
    Hash,
    Send,
    Sync,
    Unpin,
}

/// Complete fixed allowlist of traits automatically lifted across union members.
pub const AUTO_TRAITS: &[AutoTrait] = &[
    AutoTrait::Debug,
    AutoTrait::Display,
    AutoTrait::Error,
    AutoTrait::Clone,
    AutoTrait::Copy,
    AutoTrait::PartialEq,
    AutoTrait::Eq,
    AutoTrait::Hash,
    AutoTrait::Send,
    AutoTrait::Sync,
    AutoTrait::Unpin,
];

impl AutoTrait {
    /// Resolves a trait name against the fixed union allowlist. Any trait outside [`AUTO_TRAITS`]
    /// returns `None`.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Debug" => Some(Self::Debug),
            "Display" => Some(Self::Display),
            "Error" => Some(Self::Error),
            "Clone" => Some(Self::Clone),
            "Copy" => Some(Self::Copy),
            "PartialEq" => Some(Self::PartialEq),
            "Eq" => Some(Self::Eq),
            "Hash" => Some(Self::Hash),
            "Send" => Some(Self::Send),
            "Sync" => Some(Self::Sync),
            "Unpin" => Some(Self::Unpin),
            _ => None,
        }
    }

    /// Returns `true` iff `name` is in the fixed union auto-trait allowlist.
    #[inline]
    pub fn is_allowed_name(name: &str) -> bool {
        Self::from_name(name).is_some()
    }
}

/// Result of removing one matched member `M` from a union `U` (`U \ {M}`).
#[derive(Debug)]
pub enum NarrowResult<'a> {
    /// Removing the sole member leaves an uninhabited union (`!`).
    Empty,
    /// Removing a member from a 2-member union collapses to the single remaining [`Ty`].
    Single(Ty),
    /// Removing a member from a `>= 3`-member union produces the narrowed [`UnionTy`].
    Union(UnionTy<'a>),
}

/// Outcome of checking two branches (`if c { lhs } else { rhs }`) against an optional expected
/// union type annotation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BranchCheck {
    /// Both branches agree on a single non-union type (no expected union needed).
    Single(Ty),
    /// Both branches were checked against an explicitly annotated union type, yielding their
    /// local tag indices (`None` if that branch diverges with `!`).
    AnnotatedUnion { lhs_tag: Option<u16>, rhs_tag: Option<u16> },
}

/// Checks whether a user-written `impl` block on a union type is allowed.
///
/// Always returns `Err(UnionError::ImplForbidden)`: unions only receive the fixed [`AUTO_TRAITS`]
/// and never allow user-written inherent or trait `impl`s, eliminating coherence conflicts.
#[inline]
pub const fn check_impl_allowed() -> Result<(), UnionError> {
    Err(UnionError::ImplForbidden)
}

/// Checks unannotated branch typing (`if c { lhs } else { rhs }`).
///
/// Heterogeneous unannotated branches never implicitly infer a union type and return
/// `Err(UnionError::NoImplicitUnion { lhs, rhs })`.
#[inline]
pub const fn infer_branch_union(lhs: Ty, rhs: Ty) -> Result<Ty, UnionError> {
    if lhs.index() == rhs.index() {
        Ok(lhs)
    } else if lhs.index() == Ty::NEVER.index() {
        Ok(rhs)
    } else if rhs.index() == Ty::NEVER.index() {
        Ok(lhs)
    } else {
        Err(UnionError::NoImplicitUnion { lhs, rhs })
    }
}

/// Checks two branches against an optional expected union type annotation.
///
/// - When `expected` is `None`, delegates to [`infer_branch_union`] (rejecting heterogeneous
///   branches with [`UnionError::NoImplicitUnion`]).
/// - When `expected` is `Some(u)`, verifies every non-diverging branch is a member of `u` and
///   returns its local tag index.
pub fn check_branch_against_expected(
    cx: &mut TyCx<'_>,
    lhs: Ty,
    rhs: Ty,
    expected: Option<&UnionTy<'_>>,
    scratch: Alloc<'_>,
) -> Result<BranchCheck, UnionError> {
    let Some(union_ty) = expected else {
        return infer_branch_union(lhs, rhs).map(BranchCheck::Single);
    };
    let lhs_tag = if lhs == Ty::NEVER {
        None
    } else {
        let key = erase_regions(cx, lhs, scratch);
        let idx = union_ty.tag_of_key(key).ok_or(UnionError::UnknownMember { key })?;
        Some(idx)
    };
    let rhs_tag = if rhs == Ty::NEVER {
        None
    } else {
        let key = erase_regions(cx, rhs, scratch);
        let idx = union_ty.tag_of_key(key).ok_or(UnionError::UnknownMember { key })?;
        Some(idx)
    };
    Ok(BranchCheck::AnnotatedUnion { lhs_tag, rhs_tag })
}

#[inline]
fn align_up(value: u32, align: u32) -> Result<u32, UnionLayoutError> {
    value.checked_next_multiple_of(align).ok_or(UnionLayoutError::Overflow)
}

/// Hard step budget for [`may_overlap`] so pathological or cyclic type graphs terminate (Rule 18).
const MAX_OVERLAP_STEPS: usize = 4096;

/// Returns `true` iff `ty` contains any generic parameter, inference variable, alias, placeholder,
/// canonical/bound variable, or error that could cause two distinct erased keys to unify.
#[inline]
fn may_be_polymorphic(tys: &Tys<'_>, ty: Ty) -> bool {
    let f = tys.flags(ty);
    f.has(Flags::PARAM | Flags::INFER | Flags::ALIAS | Flags::PLACEHOLDER | Flags::CANONICAL | Flags::ERROR)
        || f.outer_binder() > 0
}

/// Non-recursive check whether two distinct lifetime-erased types `a` and `b` might instantiate to
/// the same concrete type given a sorted slice of `T != U` [`DisjointBound`]s.
pub fn may_overlap(
    tys: &Tys<'_>,
    a: Ty,
    b: Ty,
    disjoint_bounds: &[DisjointBound],
    scratch: Alloc<'_>,
) -> Result<bool, UnionError> {
    let mut stack = guard(cap::Vec::new(), scratch);
    with alloc = scratch { may_overlap_with_stack(tys, a, b, disjoint_bounds, &mut stack.0) }
}

fn may_overlap_with_stack(
    tys: &Tys<'_>,
    a: Ty,
    b: Ty,
    disjoint_bounds: &[DisjointBound],
    stack: &mut cap::Vec<(Ty, Ty)>,
) -> Result<bool, UnionError> using alloc: Alloc<'_> {
    stack.clear();
    // Charge work when scheduled, including pending siblings. Each list slot
    // pays for at most one child, even when the argument has no type to push.
    let mut remaining = MAX_OVERLAP_STEPS;
    let mut charge = |count: usize| -> Result<(), UnionError> {
        remaining = remaining.checked_sub(count).ok_or(UnionError::StepLimitExceeded)?;
        Ok(())
    };
    charge(1)?;
    stack.try_push((a, b))?;

    while let Some((x, y)) = stack.pop() {
        if x == y {
            continue;
        }
        let bound = DisjointBound::from_erased(x, y);
        if disjoint_bounds.binary_search(&bound).is_ok() {
            return Ok(false);
        }

        let kx = tys.ty_kind(x);
        let ky = tys.ty_kind(y);

        // A generic union can collapse to one member after substitution (T | A
        // with T = A or !). Its current head cannot prove it distinct from A.
        if let (TyKind::Union(args), _) | (_, TyKind::Union(args)) = (kx, ky) {
            if (matches!(kx, TyKind::Union(_)) && may_be_polymorphic(tys, x))
                || (matches!(ky, TyKind::Union(_)) && may_be_polymorphic(tys, y))
            {
                let other = if matches!(kx, TyKind::Union(_)) { y } else { x };
                if !may_be_polymorphic(tys, other) && !matches!(tys.ty_kind(other), TyKind::Union(_)) {
                    // Every rigid, inhabited alternative survives substitution.
                    let members = tys.list(args);
                    charge(members.len())?;
                    for arg in members {
                        if let Some(member) = arg.ty() {
                            if member != Ty::NEVER && member != other && !may_be_polymorphic(tys, member) {
                                return Ok(false);
                            }
                        }
                    }
                }
                continue;
            }
        }

        match (kx, ky) {
            // Unconstrained type parameters, inference variables, aliases, placeholders, or error
            // types can unify with any type unless ruled out by an explicit `T != U` bound above.
            (
                TyKind::Param(_)
                | TyKind::TyVar(_)
                | TyKind::Alias { .. }
                | TyKind::Placeholder(..)
                | TyKind::Bound(..)
                | TyKind::Canonical(_)
                | TyKind::Error,
                _,
            )
            | (
                _,
                TyKind::Param(_)
                | TyKind::TyVar(_)
                | TyKind::Alias { .. }
                | TyKind::Placeholder(..)
                | TyKind::Bound(..)
                | TyKind::Canonical(_)
                | TyKind::Error,
            ) => {}

            (TyKind::IntVar(_), TyKind::Int(_) | TyKind::Uint(_) | TyKind::SubByteInt(_) | TyKind::IntVar(_))
            | (TyKind::Int(_) | TyKind::Uint(_) | TyKind::SubByteInt(_), TyKind::IntVar(_)) => {}
            (TyKind::IntVar(_), _) | (_, TyKind::IntVar(_)) => return Ok(false),

            (TyKind::FloatVar(_), TyKind::Float(_) | TyKind::SmallFloat(_) | TyKind::FloatVar(_))
            | (TyKind::Float(_) | TyKind::SmallFloat(_), TyKind::FloatVar(_)) => {}
            (TyKind::FloatVar(_), _) | (_, TyKind::FloatVar(_)) => return Ok(false),

            (TyKind::Adt(d1, args1), TyKind::Adt(d2, args2))
            | (TyKind::FnDef(d1, args1), TyKind::FnDef(d2, args2))
            | (TyKind::Closure(d1, args1), TyKind::Closure(d2, args2))
            | (TyKind::CoroutineClosure(d1, args1), TyKind::CoroutineClosure(d2, args2))
            | (TyKind::Coroutine(d1, args1), TyKind::Coroutine(d2, args2))
            | (TyKind::CoroutineWitness(d1, args1), TyKind::CoroutineWitness(d2, args2)) => {
                if d1 != d2 {
                    return Ok(false);
                }
                let (l1, l2) = (tys.list(args1), tys.list(args2));
                if l1.len() != l2.len() {
                    return Ok(false);
                }
                charge(l1.len())?;
                for (a1, a2) in l1.iter().zip(l2.iter()) {
                    if let (Some(t1), Some(t2)) = (a1.ty(), a2.ty()) {
                        stack.try_push((t1, t2))?;
                    } else if let (Some(c1), Some(c2)) = (a1.konst(), a2.konst()) {
                        if let (ConstKind::Value(t1, v1), ConstKind::Value(t2, v2)) =
                            (tys.const_kind(c1), tys.const_kind(c2))
                        {
                            if v1 != v2 {
                                return Ok(false);
                            }
                            stack.try_push((t1, t2))?;
                        }
                    }
                }
            }
            (TyKind::Ref(_, t1, m1), TyKind::Ref(_, t2, m2))
            | (TyKind::RawPtr(t1, m1), TyKind::RawPtr(t2, m2)) => {
                if m1 != m2 {
                    return Ok(false);
                }
                charge(1)?;
                stack.try_push((t1, t2))?;
            }
            (TyKind::OutRef(_, t1), TyKind::OutRef(_, t2))
            | (TyKind::Slice(t1), TyKind::Slice(t2)) => {
                charge(1)?;
                stack.try_push((t1, t2))?;
            }
            (TyKind::Pat(b1, r1), TyKind::Pat(b2, r2)) => {
                let rigid = |f: Flags| f.is_ground() && !f.has(Flags::ALIAS | Flags::ERROR);
                if r1 != r2 && rigid(tys.node_flags(r1.node())) && rigid(tys.node_flags(r2.node())) {
                    return Ok(false);
                }
                charge(1)?;
                stack.try_push((b1, b2))?;
            }
            (TyKind::Array(t1, c1), TyKind::Array(t2, c2)) => {
                if let (ConstKind::Value(a, v1), ConstKind::Value(b, v2)) =
                    (tys.const_kind(c1), tys.const_kind(c2))
                {
                    if v1 != v2 {
                        return Ok(false);
                    }
                    charge(1)?;
                    stack.try_push((a, b))?;
                }
                charge(1)?;
                stack.try_push((t1, t2))?;
            }
            (TyKind::Record(h1, _), TyKind::Record(h2, _)) if h1 != h2 => return Ok(false),
            (TyKind::FnPtr(_, h1), TyKind::FnPtr(_, h2)) if h1 != h2 => return Ok(false),
            (TyKind::Tuple(l1), TyKind::Tuple(l2))
            | (TyKind::Record(_, l1), TyKind::Record(_, l2))
            | (TyKind::FnPtr(l1, _), TyKind::FnPtr(l2, _)) => {
                let (s1, s2) = (tys.list(l1), tys.list(l2));
                if s1.len() != s2.len() {
                    return Ok(false);
                }
                charge(s1.len())?;
                for (a1, a2) in s1.iter().zip(s2.iter()) {
                    if let (Some(t1), Some(t2)) = (a1.ty(), a2.ty()) {
                        stack.try_push((t1, t2))?;
                    }
                }
            }
            (TyKind::Dynamic(p1, _), TyKind::Dynamic(p2, _)) => {
                if p1 != p2
                    && !may_be_polymorphic(tys, x)
                    && !may_be_polymorphic(tys, y)
                {
                    return Ok(false);
                }
            }
            // Any other distinct rigid heads are provably disjoint.
            (
                TyKind::Bool
                | TyKind::Char
                | TyKind::Int(_)
                | TyKind::Uint(_)
                | TyKind::Float(_)
                | TyKind::SubByteInt(_)
                | TyKind::SmallFloat(_)
                | TyKind::Str
                | TyKind::Never
                | TyKind::Adt(..)
                | TyKind::Foreign(_)
                | TyKind::Array(..)
                | TyKind::Slice(_)
                | TyKind::Pat(..)
                | TyKind::RawPtr(..)
                | TyKind::Ref(..)
                | TyKind::OutRef(..)
                | TyKind::FnDef(..)
                | TyKind::FnPtr(..)
                | TyKind::Dynamic(..)
                | TyKind::Closure(..)
                | TyKind::CoroutineClosure(..)
                | TyKind::Coroutine(..)
                | TyKind::CoroutineWitness(..)
                | TyKind::Tuple(_)
                | TyKind::Record(..)
                | TyKind::Union(_)
                | TyKind::NotAType,
                TyKind::Bool
                | TyKind::Char
                | TyKind::Int(_)
                | TyKind::Uint(_)
                | TyKind::Float(_)
                | TyKind::SubByteInt(_)
                | TyKind::SmallFloat(_)
                | TyKind::Str
                | TyKind::Never
                | TyKind::Adt(..)
                | TyKind::Foreign(_)
                | TyKind::Array(..)
                | TyKind::Slice(_)
                | TyKind::Pat(..)
                | TyKind::RawPtr(..)
                | TyKind::Ref(..)
                | TyKind::OutRef(..)
                | TyKind::FnDef(..)
                | TyKind::FnPtr(..)
                | TyKind::Dynamic(..)
                | TyKind::Closure(..)
                | TyKind::CoroutineClosure(..)
                | TyKind::Coroutine(..)
                | TyKind::CoroutineWitness(..)
                | TyKind::Tuple(_)
                | TyKind::Record(..)
                | TyKind::Union(_)
                | TyKind::NotAType,
            ) => return Ok(false),
        }
    }

    Ok(true)
}

/// Canonical, order-independent, lifetime-erased union type (`A | B | C`).
#[derive(Debug)]
pub struct UnionTy<'a> {
    /// Sorted strictly ascending by `member.key` (each entry's index is its local tag).
    members: cap::Vec<UnionMember>,
    /// Sorted, deduplicated `T != U` disjointness bounds in scope for this union.
    disjoint_bounds: cap::Vec<DisjointBound>,
    alloc: Alloc<'a>,
}

impl Drop for UnionTy<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _disjoint_bounds = crate::GuardedVec::take_from(&mut self.disjoint_bounds, alloc);
        let _members = crate::GuardedVec::take_from(&mut self.members, alloc);
    }
}

impl<'a> UnionTy<'a> {
    /// Constructs an empty (uninhabited, `!`) union.
    pub fn empty(alloc: Alloc<'a>) -> Self {
        Self {
            members: cap::Vec::new(),
            disjoint_bounds: cap::Vec::new(),
            alloc,
        }
    }

    /// Flattens nested value unions in fields, locals, or returns, collapsing identical
    /// lifetime-erased keys (`&'a str | &'b str` becomes one member) and verifying that no pair
    /// of distinct members can overlap without a `T != U` bound.
    pub fn from_members(
        cx: &mut TyCx<'_>,
        raw_members: &[Ty],
        alloc: Alloc<'a>,
    ) -> Result<Self, UnionError> {
        Self::from_members_with_policy(
            cx,
            raw_members,
            &[],
            DuplicatePolicy::CollapseIdentical,
            alloc,
        )
    }

    /// Canonicalizes member types with explicit `T != U` [`DisjointBound`]s and a chosen
    /// [`DuplicatePolicy`].
    pub fn from_members_with_policy(
        cx: &mut TyCx<'_>,
        raw_members: &[Ty],
        raw_bounds: &[DisjointBound],
        policy: DuplicatePolicy,
        alloc: Alloc<'a>,
    ) -> Result<Self, UnionError> {
        let mut union = Self::empty(alloc);
        let disjoint_bounds = &mut union.disjoint_bounds;
        with alloc = alloc { disjoint_bounds.try_reserve(raw_bounds.len()) }?;
        for &b in raw_bounds {
            with alloc = alloc { disjoint_bounds.try_push(DisjointBound::new(cx, b.lhs, b.rhs, alloc)) }?;
        }
        disjoint_bounds.sort_unstable();
        disjoint_bounds.dedup();

        let members = &mut union.members;
        with alloc = alloc { members.try_reserve(raw_members.len()) }?;
        visit_union_members(cx, raw_members, policy, alloc, |cx, ty| {
            let key = erase_regions(cx, ty, alloc);
            with alloc = alloc { members.try_push(UnionMember { key, ty }) }?;
            Ok(())
        })?;
        // Use a deterministic representative when two members differ only by lifetime.
        members.sort_unstable_by_key(|m| (m.key, m.ty));

        match policy {
            DuplicatePolicy::CollapseIdentical => {
                let mut previous = None;
                members.retain_mut(|m| previous.replace(m.key) != Some(m.key));
            }
            DuplicatePolicy::RejectDuplicate => {
                for w in members.windows(2) {
                    if w[0].key == w[1].key {
                        return Err(UnionError::DuplicateMember { key: w[0].key });
                    }
                }
            }
        }

        if members.len() > usize::from(u16::MAX) + 1 {
            return Err(UnionError::TooManyMembers { count: members.len() });
        }
        union.check_disjointness(&cx.tys)?;
        Ok(union)
    }

    fn check_disjointness(&self, tys: &Tys<'_>) -> Result<(), UnionError> {
        let members = &self.members;
        let alloc = self.alloc;
        // Distinct concrete keys cannot overlap. Only polymorphic members need a scan,
        // even if a single generic appears in a large otherwise concrete union.
        let mut stack = guard(cap::Vec::new(), alloc);
        for ma in members.iter().filter(|m| may_be_polymorphic(tys, m.key)) {
            for mb in members.iter() {
                if ma.key == mb.key || (mb.key < ma.key && may_be_polymorphic(tys, mb.key)) {
                    continue;
                }
                let lhs = ma.key.min(mb.key);
                let rhs = ma.key.max(mb.key);
                let overlap = with alloc = alloc {
                    may_overlap_with_stack(tys, lhs, rhs, &self.disjoint_bounds, &mut stack.0)
                }?;
                if overlap {
                    return Err(UnionError::ParamOverlap { lhs, rhs });
                }
            }
        }

        Ok(())
    }

    /// Canonical sorted member slice; each member's slice index is its local tag.
    #[inline]
    pub fn members(&self) -> &[UnionMember] {
        &self.members
    }

    /// Canonical sorted `T != U` bounds recorded for this union.
    #[inline]
    pub fn disjoint_bounds(&self) -> &[DisjointBound] {
        &self.disjoint_bounds
    }

    /// Number of distinct members in this union.
    #[inline]
    pub fn len(&self) -> usize {
        self.members.len()
    }

    /// Returns `true` iff this union is uninhabited (0 members).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    /// Local discriminant size in bytes before niche optimization:
    /// `0` for `<= 1` member, `1` (`u8`) for `2..=256` members, `2` (`u16`) for `257..=65536`.
    #[inline]
    pub const fn local_tag_bytes_for_count(count: usize) -> u32 {
        if count <= 1 {
            0
        } else if count <= 256 {
            1
        } else if count <= 65_536 {
            2
        } else {
            4
        }
    }

    /// Local tag size in bytes for this union (before niche elision).
    #[inline]
    pub fn local_tag_bytes(&self) -> u32 {
        Self::local_tag_bytes_for_count(self.members.len())
    }

    /// Returns `true` iff `self` and `other` represent the exact same canonical union (same
    /// lifetime-erased member keys, independent of declaration order).
    pub fn eq_canonical(&self, other: &UnionTy<'_>) -> bool {
        self.members.len() == other.members.len()
            && self
                .members
                .iter()
                .zip(other.members.iter())
                .all(|(a, b)| a.key == b.key)
    }

    fn member_index(&self, key: Ty) -> Result<usize, UnionError> {
        match self.members.binary_search_by_key(&key, |m| m.key) {
            Ok(index) => Ok(index),
            Err(_) => Err(UnionError::UnknownMember { key }),
        }
    }

    /// O(log N) lookup of a member's local tag index by its lifetime-erased key.
    #[inline]
    pub fn tag_of_key(&self, erased_key: Ty) -> Option<u16> {
        let Ok(idx) = self.member_index(erased_key) else { return None };
        let Ok(tag) = u16::try_from(idx) else { return None };
        Some(tag)
    }

    /// O(log N) lookup of a member's local tag index by [`Ty`] (erasing lifetimes automatically).
    pub fn tag_of(&self, cx: &mut TyCx<'_>, ty: Ty, scratch: Alloc<'_>) -> Option<u16> {
        let key = erase_regions(cx, ty, scratch);
        self.tag_of_key(key)
    }

    /// Tests membership of one alternative, ignoring lifetimes.
    pub fn contains_ty(&self, cx: &mut TyCx<'_>, ty: Ty, scratch: Alloc<'_>) -> bool {
        self.tag_of(cx, ty, scratch).is_some()
    }

    /// Tests inclusion of every alternative, independent of local tag numbers.
    pub fn is_subset_of(&self, target: &UnionTy<'_>) -> bool {
        self.can_widen(target).is_ok()
    }

    /// Checks whether `self` can widen by value into `target` (`self ⊆ target`) in O(N + M) time.
    pub fn can_widen(&self, target: &UnionTy<'_>) -> Result<(), UnionError> {
        self.remap(target, |_| Ok(()))
    }

    fn remap(
        &self,
        target: &UnionTy<'_>,
        mut emit: impl FnMut(u16) -> Result<(), UnionError>,
    ) -> Result<(), UnionError> {
        let (mut i, mut j) = (0, 0);
        while let (Some(sm), Some(tm)) = (self.members.get(i), target.members.get(j)) {
            let s = sm.key;
            let t = tm.key;
            if s == t {
                let Ok(tag) = u16::try_from(j) else {
                    return Err(UnionError::TooManyMembers { count: target.len() });
                };
                emit(tag)?;
                i += 1;
                j += 1;
            } else if s < t {
                return Err(UnionError::NotSubset { missing_member: s });
            } else {
                j += 1;
            }
        }
        if let Some(sm) = self.members.get(i) {
            return Err(UnionError::NotSubset {
                missing_member: sm.key,
            });
        }
        Ok(())
    }

    /// Checks whether `self` can widen into `target` under the given [`WidenMode`].
    ///
    /// - [`WidenMode::ByValue`]: succeeds iff `self ⊆ target`.
    /// - [`WidenMode::ByRef`]: only succeeds when `self` and `target` are canonically identical
    ///   (e.g., `&(A | B)` and `&(B | A)`). Any strict widening (`&(A | B)` -> `&(A | B | C)`)
    ///   fails with [`UnionError::RefCannotWiden`].
    pub fn can_widen_in_mode(
        &self,
        target: &UnionTy<'_>,
        mode: WidenMode,
    ) -> Result<(), UnionError> {
        self.can_widen(target)?;
        match mode {
            WidenMode::ByValue => Ok(()),
            WidenMode::ByRef(_) => {
                if self.eq_canonical(target) {
                    Ok(())
                } else {
                    Err(UnionError::RefCannotWiden)
                }
            }
        }
    }

    /// Computes the compile-time by-value re-tag mapping `map[source_tag] = target_tag` from
    /// subset `self` to superset `target` in O(N + M) sorted merge.
    pub fn widen_tag_map<A: Allocator>(
        &self,
        target: &UnionTy<'_>,
        alloc: A,
    ) -> Result<Vec<u16, A>, UnionError> {
        let mut map = Vec::try_with_capacity_in(self.len(), alloc)?;
        self.remap(target, |tag| map.try_push(tag).map_err(UnionError::from))?;
        Ok(map)
    }

    /// Computes the re-tag mapping only when allowed by [`WidenMode`], explicitly rejecting
    /// reference widening with [`UnionError::RefCannotWiden`].
    pub fn widen_tag_map_in_mode(
        &self,
        target: &UnionTy<'_>,
        mode: WidenMode,
        alloc: Alloc<'a>,
    ) -> Result<Vec<u16, Alloc<'a>>, UnionError> {
        self.can_widen_in_mode(target, mode)?;
        self.widen_tag_map(target, alloc)
    }

    /// Narrows `self` by removing a matched member `erased_key`, returning `U \ {erased_key}` as
    /// [`NarrowResult::Empty`], [`NarrowResult::Single`], or [`NarrowResult::Union`].
    pub fn narrow_remove_key(
        &self,
        erased_key: Ty,
        alloc: Alloc<'a>,
    ) -> Result<NarrowResult<'a>, UnionError> {
        let pos = self.member_index(erased_key)?;

        let rem_len = self.members.len() - 1;
        match rem_len {
            0 => Ok(NarrowResult::Empty),
            1 => {
                let sole = if pos == 0 { self.members[1] } else { self.members[0] };
                Ok(NarrowResult::Single(sole.ty))
            }
            _ => {
                let head = self.members.get(..pos).ok_or(UnionError::UnknownMember { key: erased_key })?;
                let rest = self.members.get(pos + 1..).ok_or(UnionError::UnknownMember { key: erased_key })?;
                let mut residual = Self::empty(alloc);
                with alloc = alloc {
                    residual.members.try_reserve(rem_len)?;
                    residual.members.try_extend_from_slice(head)?;
                    residual.members.try_extend_from_slice(rest)?;
                    residual.disjoint_bounds.try_extend_from_slice(&self.disjoint_bounds)?;
                }
                Ok(NarrowResult::Union(residual))
            }
        }
    }

    /// Narrows `self` by removing a matched member `ty` (erasing lifetimes automatically).
    pub fn narrow_remove(
        &self,
        cx: &mut TyCx<'_>,
        ty: Ty,
        alloc: Alloc<'a>,
    ) -> Result<NarrowResult<'a>, UnionError> {
        self.narrow_without_member(cx, ty, alloc)
    }

    /// The value type remaining after a match covers `ty`. An empty result denotes `!`.
    pub fn narrow_without_member(
        &self,
        cx: &mut TyCx<'_>,
        ty: Ty,
        alloc: Alloc<'a>,
    ) -> Result<NarrowResult<'a>, UnionError> {
        let key = erase_regions(cx, ty, alloc);
        self.narrow_remove_key(key, alloc)
    }

    /// Narrows `self` by removing a sequence of matched member arms (`U \ {M1, M2, ...}`),
    /// returning the exact residual type for a catch-all / propagation arm (`Err(other) => return Err(other)`).
    ///
    /// Rejects arms not present in `self` with [`UnionError::UnknownMember`] and duplicate arms
    /// with [`UnionError::RedundantArm`].
    pub fn narrow_remove_many(
        &self,
        cx: &mut TyCx<'_>,
        matched: &[Ty],
        alloc: Alloc<'a>,
    ) -> Result<NarrowResult<'a>, UnionError> {
        let mut keep = guard(cap::Vec::new(), alloc);
        with alloc = alloc { keep.0.try_resize(self.members.len(), true) }?;

        for &ty in matched {
            let key = erase_regions(cx, ty, alloc);
            let pos = self.member_index(key)?;
            let slot = keep.0.get_mut_at(pos).ok_or(UnionError::UnknownMember { key })?;
            if !*slot {
                return Err(UnionError::RedundantArm { key });
            }
            *slot = false;
        }
        self.retain_members(&keep.0, alloc).map_err(UnionError::AllocationRefused)
    }

    /// Computes the optimal local-tag layout for this union given `(size, align, niche)` for each
    /// member key.
    ///
    /// Automatically detects niche-reuse opportunities (when one member carries a `Bool`,
    /// `NonZero`, or `Range` niche with enough unused bit patterns to encode all remaining
    /// zero-sized members with `tag_bytes == 0`).
    ///
    /// Rejects non-power-of-two alignments and layouts that cannot fit in u32.
    pub fn compute_layout_with(
        &self,
        mut layout_of: impl FnMut(Ty) -> (u32, u32, NicheKind),
    ) -> Result<UnionLayout, UnionLayoutError> {
        self.layout_from(|key| Ok(layout_of(key)))
    }

    fn layout_from(
        &self,
        mut layout_of: impl FnMut(Ty) -> Result<(u32, u32, NicheKind), UnionLayoutError>,
    ) -> Result<UnionLayout, UnionLayoutError> {
        let count = self.members.len();
        if count == 0 {
            return Ok(UnionLayout {
                tag_bytes: 0,
                payload_offset: 0,
                payload_size: 0,
                size: 0,
                align: 1,
                niche_reused: false,
                niche_member: None,
            });
        }

        let mut max_payload_size = 0u32;
        let mut max_payload_align = 1u32;
        let mut non_zst_count = 0usize;
        let mut sole_non_zst = None;

        for (idx, m) in self.members.iter().enumerate() {
            let (sz, al, niche) = layout_of(m.key)?;
            if !al.is_power_of_two() {
                return Err(UnionLayoutError::InvalidAlignment { key: m.key, align: al });
            }
            max_payload_size = max_payload_size.max(sz);
            max_payload_align = max_payload_align.max(al);
            if sz > 0 {
                non_zst_count += 1;
                sole_non_zst = Some((idx, niche));
            }
        }

        if count == 1 {
            let size = align_up(max_payload_size, max_payload_align)?;
            return Ok(UnionLayout {
                tag_bytes: 0,
                payload_offset: 0,
                payload_size: max_payload_size,
                size,
                align: max_payload_align,
                niche_reused: false,
                niche_member: None,
            });
        }

        // Niche reuse: if at most one member is non-ZST and it has enough niche states to encode
        // every other (zero-sized) member, the tag is absorbed into the niche with 0 tag bytes.
        let other_variants = u32::try_from(count - 1).map_err(|_| UnionLayoutError::Overflow)?;
        if non_zst_count == 1 {
            if let Some((idx, niche)) = sole_non_zst {
                // The niche and at least one valid encoding must fit after its offset.
                let fits = match niche {
                    NicheKind::None | NicheKind::Bool | NicheKind::NonZero => true,
                    NicheKind::Range { offset, invalid_values } => {
                        let bytes = (u32::BITS - invalid_values.leading_zeros() + 7) / 8;
                        offset < max_payload_size && bytes <= max_payload_size - offset
                    }
                };
                if fits && niche.capacity() >= other_variants {
                    return Ok(UnionLayout {
                        tag_bytes: 0,
                        payload_offset: 0,
                        payload_size: max_payload_size,
                        size: align_up(max_payload_size, max_payload_align)?,
                        align: max_payload_align,
                        niche_reused: true,
                        niche_member: Some(u32::try_from(idx).map_err(|_| UnionLayoutError::Overflow)?),
                    });
                }
            }
        }

        let tag_bytes = self.local_tag_bytes();
        let tag_align = tag_bytes.max(1);
        let align = tag_align.max(max_payload_align);

        let payload_offset = align_up(tag_bytes, max_payload_align)?;
        let end = payload_offset.checked_add(max_payload_size).ok_or(UnionLayoutError::Overflow)?;
        let size = align_up(end, align)?;
        Ok(UnionLayout {
            tag_bytes,
            payload_offset,
            payload_size: max_payload_size,
            size,
            align,
            niche_reused: false,
            niche_member: None,
        })
    }

    /// Computes the optimal local-tag layout from a slice of [`MemberLayout`] descriptors (order
    /// independent). Rejects missing or conflicting descriptors and invalid layout arithmetic.
    pub fn compute_layout(&self, layouts: &[MemberLayout]) -> Result<UnionLayout, UnionLayoutError> {
        let copy = with alloc = self.alloc { cap::Vec::try_from_slice(layouts) }
            .map_err(UnionLayoutError::AllocationRefused)?;
        let mut ordered = guard(copy, self.alloc);
        ordered.0.sort_unstable_by_key(|l| l.key);
        for (a, b) in ordered.0.iter().zip(ordered.0.iter().skip(1)) {
            if a.key == b.key && a != b {
                return Err(UnionLayoutError::ConflictingMember { key: a.key });
            }
        }
        let mut descriptors = ordered.0.iter();
        self.layout_from(|key| {
            let l = descriptors.find(|l| l.key == key).ok_or(UnionLayoutError::MissingMember { key })?;
            Ok((l.size, l.align, l.niche))
        })
    }

    /// Returns `true` iff every member of this union implements the allowlisted [`AutoTrait`].
    pub fn supports_auto_trait(
        &self,
        trait_kind: AutoTrait,
        mut member_impls: impl FnMut(Ty, AutoTrait) -> bool,
    ) -> bool {
        self.members.iter().all(|m| member_impls(m.ty, trait_kind))
    }

    /// Checks whether a trait named `trait_name` is automatically lifted for this union.
    /// Returns `false` for any trait outside [`AUTO_TRAITS`], even if every member implements it.
    pub fn supports_trait_by_name(
        &self,
        trait_name: &str,
        member_impls: impl FnMut(Ty, AutoTrait) -> bool,
    ) -> bool {
        let Some(auto_trait) = AutoTrait::from_name(trait_name) else {
            return false;
        };
        self.supports_auto_trait(auto_trait, member_impls)
    }

    /// Forbids user-written `impl` blocks on any union type ([`UnionError::ImplForbidden`]).
    #[inline]
    pub const fn check_impl_allowed(&self) -> Result<(), UnionError> {
        check_impl_allowed()
    }

    /// Interns this canonical union as a [`TyKind::Union`] in `cx.tys`, preserving canonical
    /// sorted tag order.
    pub fn to_ty(&self, cx: &mut TyCx<'_>) -> Ty {
        let scratch = cx.tys.allocator();
        let mut tys = guard(with alloc = scratch { cap::Vec::with_capacity(self.members.len()) }, scratch);
        for m in self.members.iter() {
            with alloc = scratch { tys.0.push(m.ty); }
        }
        let list = cx.tys.mk_ty_list(&tys.0);
        cx.tys.union(list)
    }

    /// Narrows `self` by retaining only the members whose corresponding slot in `keep` is `true`,
    /// preserving canonical sorted order and disjointness bounds in O(N) without re-sorting.
    pub fn try_narrow_keep_mask<'b>(
        &self,
        keep: &[bool],
        alloc: Alloc<'b>,
    ) -> Result<NarrowResult<'b>, UnionMaskError> {
        if keep.len() != self.len() {
            return Err(UnionMaskError::Length { expected: self.len(), actual: keep.len() });
        }
        self.retain_members(keep, alloc).map_err(UnionMaskError::AllocationRefused)
    }

    /// The type checker's test snapshots require a complete mask and successful allocation.
    /// Panics if either condition fails. Use [`Self::try_narrow_keep_mask`] for fallible narrowing.
    pub fn narrow_keep_mask<'b>(&self, keep: &[bool], alloc: Alloc<'b>) -> NarrowResult<'b> {
        match self.try_narrow_keep_mask(keep, alloc) {
            Ok(result) => result,
            Err(error) => panic!("union narrowing failed: {error:?}"),
        }
    }

    // Called only with a checked mask or one constructed at exactly self.len().
    fn retain_members<'b>(
        &self,
        keep: &[bool],
        alloc: Alloc<'b>,
    ) -> Result<NarrowResult<'b>, blaze_own::AllocFailure> {
        let mut retained = self.members.iter().zip(keep).filter_map(|(member, &yes)| yes.then_some(*member));
        let Some(first) = retained.next() else {
            return Ok(NarrowResult::Empty);
        };
        let Some(second) = retained.next() else {
            return Ok(NarrowResult::Single(first.ty));
        };
        let mut residual = UnionTy::empty(alloc);
        with alloc = alloc {
            residual.members.try_reserve(2 + retained.clone().count())?;
            residual.members.try_extend_from_slice(&[first, second])?;
            residual.members.try_extend_from_iter(retained)?;
            residual.disjoint_bounds.try_extend_from_slice(&self.disjoint_bounds)?;
        }
        Ok(NarrowResult::Union(residual))
    }
}

// -------------------------------------------------------------------------------------------------
// First-class `?` widening plans (`TryWidenPlan`) & exhaustive `match` narrowing
// -------------------------------------------------------------------------------------------------

/// Compile-time coercion / re-tagging plan for `?` error propagation from an incoming error
/// `src_err` into a target structural error union `dst_union`.
#[derive(Debug)]
pub enum TryWidenPlan<A: Allocator> {
    /// Source error is already canonically identical to `dst_union` (or `!`): zero runtime work.
    Identity,
    /// Single concrete error member `A` is injected into `dst_union` at local tag `target_tag`.
    InjectMember { target_tag: u16 },
    /// Subset union `A | B` widens by value into `A | B | C` using `map[src_tag] = dst_tag`.
    RemapTags(Vec<u16, A>),
}

impl<A: Allocator> PartialEq for TryWidenPlan<A> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Identity, Self::Identity) => true,
            (
                Self::InjectMember { target_tag: a },
                Self::InjectMember { target_tag: b },
            ) => a == b,
            (Self::RemapTags(a), Self::RemapTags(b)) => a.as_slice() == b.as_slice(),
            (Self::Identity, Self::InjectMember { .. } | Self::RemapTags(_))
            | (Self::InjectMember { .. }, Self::Identity | Self::RemapTags(_))
            | (Self::RemapTags(_), Self::Identity | Self::InjectMember { .. }) => false,
        }
    }
}

impl<A: Allocator> Eq for TryWidenPlan<A> {}

/// Computes the compile-time `?` widening plan from a canonical source union `src_union` into
/// `dst_union` under `mode` in O(N + M) sorted merge.
///
/// - Refuses non-subsets with [`UnionError::NotSubset`].
/// - Refuses strict reference widening (`&(A | B) -> &(A | B | C)`) with
///   [`UnionError::RefCannotWiden`].
pub fn plan_try_widen_union<A: Allocator>(
    src_union: &UnionTy<'_>,
    dst_union: &UnionTy<'_>,
    mode: WidenMode,
    alloc: A,
) -> Result<TryWidenPlan<A>, UnionError> {
    src_union.can_widen_in_mode(dst_union, mode)?;
    if src_union.is_empty() || src_union.eq_canonical(dst_union) {
        return Ok(TryWidenPlan::Identity);
    }
    if let [sole] = src_union.members.as_slice() {
        let Some(target_tag) = dst_union.tag_of_key(sole.key) else {
            return Err(UnionError::NotSubset { missing_member: sole.key });
        };
        return Ok(TryWidenPlan::InjectMember { target_tag });
    }

    src_union.widen_tag_map(dst_union, alloc).map(TryWidenPlan::RemapTags)
}

/// Expand only direct union edges. A reference or aggregate remains a single alternative.
fn visit_union_members<'cx>(
    cx: &mut TyCx<'cx>,
    raw: &[Ty],
    policy: DuplicatePolicy,
    alloc: Alloc<'_>,
    mut visit: impl FnMut(&mut TyCx<'cx>, Ty) -> Result<(), UnionError>,
) -> Result<(), UnionError> {
    let mut pending = crate::GuardedVec::new_in(alloc);
    let mut seen = guard(cap::BTreeSet::new(), alloc);
    let mut roots = raw.iter().copied();
    while let Some(ty) = pending.pop().or_else(|| roots.next()) {
        if let TyKind::Union(list) = cx.tys.ty_kind(ty) {
            // Shared subgraphs need one visit for deduplication or two to witness
            // duplicates. Further expansion can cost exponentially many visits.
            let first = with alloc = alloc { seen.0.try_insert((ty, false)) }?;
            let repeat = !first && policy == DuplicatePolicy::RejectDuplicate
                && (with alloc = alloc { seen.0.try_insert((ty, true)) })?;
            if first || repeat {
                for &arg in cx.tys.list(list) {
                    pending.try_push(arg.ty().ok_or(UnionError::UnknownMember { key: ty })?)?;
                }
            }
        } else if ty != Ty::NEVER {
            visit(cx, ty)?;
        }
    }
    Ok(())
}

/// Computes the compile-time `?` widening plan for propagating `src_err` (`Result<T, src_err>?`)
/// into an enclosing function's structural error union `dst_union` (`Result<U, dst_union>`).
///
/// Handles:
/// - `!` (never) or canonically identical error types -> [`TryWidenPlan::Identity`].
/// - Single concrete error injection `A -> A | B | C` -> [`TryWidenPlan::InjectMember`].
/// - Subset union widening `A | B -> A | B | C` in O(N + M) -> [`TryWidenPlan::RemapTags`].
/// - A reference can be injected as a member, but the referent cannot be retagged.
///   The caller must still prove lifetime compatibility through `FromResidual`.
/// - Refuses non-subset errors with [`UnionError::NotSubset`].
pub fn plan_try_widen<A: Allocator>(
    cx: &mut TyCx<'_>,
    src_err: Ty,
    dst_union: &UnionTy<'_>,
    alloc: A,
) -> Result<TryWidenPlan<A>, UnionError> {
    if src_err == Ty::NEVER {
        return Ok(TryWidenPlan::Identity);
    }

    let scratch = cx.tys.allocator();
    if let TyKind::Union(_) = cx.tys.ty_kind(src_err) {
        let src_union = UnionTy::from_members_with_policy(
            cx,
            &[src_err],
            dst_union.disjoint_bounds(),
            DuplicatePolicy::CollapseIdentical,
            scratch,
        )?;
        return plan_try_widen_union(&src_union, dst_union, WidenMode::ByValue, alloc);
    }

    let key = erase_regions(cx, src_err, scratch);
    if let Some(target_tag) = dst_union.tag_of_key(key) {
        return if dst_union.members.len() == 1 {
            Ok(TryWidenPlan::Identity)
        } else {
            Ok(TryWidenPlan::InjectMember { target_tag })
        };
    }

    // Both reference keys already have regions erased. Their referents' member sets
    // can diagnose a strict subset, but cannot authorize a widening.
    if let TyKind::Ref(_, src, mutability) = cx.tys.ty_kind(key) {
        let referent_keys = |cx: &mut TyCx<'_>, ty| {
            let mut keys = crate::GuardedVec::new_in(scratch);
            visit_union_members(cx, &[ty], DuplicatePolicy::CollapseIdentical, scratch, |_, key| {
                keys.try_push(key)?;
                Ok(())
            })?;
            keys.sort_unstable();
            keys.dedup_by(|a, b| *a == *b);
            Ok::<_, UnionError>(keys)
        };
        let mut source = None;
        for member in dst_union.members.iter() {
            let TyKind::Ref(_, dst, dst_mutability) = cx.tys.ty_kind(member.key) else {
                continue;
            };
            if mutability != dst_mutability || !matches!(cx.tys.ty_kind(dst), TyKind::Union(_)) {
                continue;
            }
            let src_keys = match &source {
                Some(keys) => keys,
                None => source.insert(referent_keys(cx, src)?),
            };
            let target = referent_keys(cx, dst)?;
            let mut remaining = target.iter();
            if src_keys.len() < target.len() && src_keys.iter().all(|s| remaining.any(|t| t == s)) {
                return Err(UnionError::RefCannotWiden);
            }
        }
    }
    Err(UnionError::NotSubset { missing_member: key })
}

/// Pattern kind of one arm in a `match` expression over a structural [`UnionTy`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MatchArmKind {
    /// Matches a single concrete union member type (`e: IoErr => ...`).
    Member(Ty),
    /// Catch-all wildcard or residual binding (`_ => ...` / `rest => ...`), covering every
    /// currently uncovered member of the union.
    CatchAll,
}

/// One arm of a `match` expression over a [`UnionTy`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MatchArm {
    /// Pattern kind matched by this arm.
    pub kind: MatchArmKind,
    /// `true` iff this arm has an `if guard` and therefore cannot eliminate members for later arms.
    pub guarded: bool,
}

impl MatchArm {
    /// Unguarded arm matching a concrete union member type `ty`.
    #[inline]
    pub const fn member(ty: Ty) -> Self {
        Self { kind: MatchArmKind::Member(ty), guarded: false }
    }

    /// Guarded arm matching a concrete union member type `ty` (`e: T if cond => ...`).
    #[inline]
    pub const fn guarded_member(ty: Ty) -> Self {
        Self { kind: MatchArmKind::Member(ty), guarded: true }
    }

    /// Unguarded catch-all or residual binding arm (`_ => ...` / `other => ...`).
    #[inline]
    pub const fn catch_all() -> Self {
        Self { kind: MatchArmKind::CatchAll, guarded: false }
    }

    /// Guarded catch-all arm (`_ if cond => ...`).
    #[inline]
    pub const fn guarded_catch_all() -> Self {
        Self { kind: MatchArmKind::CatchAll, guarded: true }
    }
}

/// Exhaustiveness and reachability verdict for matching/narrowing a [`UnionTy`].
#[derive(Debug)]
pub enum MatchExhaustiveness<A: Allocator> {
    /// Every union member is covered and every arm is reachable.
    Exhaustive,
    /// One or more union members are not covered; holds exact missing member witnesses in
    /// canonical sorted order.
    MissingMembers(Vec<Ty, A>),
    /// All union members are covered, and one or more arms are unreachable because earlier
    /// unguarded arms already covered their matched members; holds 0-based dead arm indices.
    DeadArm(Vec<usize, A>),
}

impl<A: Allocator> PartialEq for MatchExhaustiveness<A> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Exhaustive, Self::Exhaustive) => true,
            (Self::MissingMembers(a), Self::MissingMembers(b)) => a.as_slice() == b.as_slice(),
            (Self::DeadArm(a), Self::DeadArm(b)) => a.as_slice() == b.as_slice(),
            (Self::Exhaustive, Self::MissingMembers(_) | Self::DeadArm(_))
            | (Self::MissingMembers(_), Self::Exhaustive | Self::DeadArm(_))
            | (Self::DeadArm(_), Self::Exhaustive | Self::MissingMembers(_)) => false,
        }
    }
}

impl<A: Allocator> Eq for MatchExhaustiveness<A> {}

/// Checks exhaustiveness and arm reachability for a `match` expression over `union_ty`.
///
/// - Rejects any arm matching a type not present in `union_ty` with [`UnionError::UnknownMember`].
/// - Returns [`MatchExhaustiveness::MissingMembers`] with the exact uncovered member witnesses
///   when any member remains uncovered after all arms.
/// - Returns [`MatchExhaustiveness::DeadArm`] with the 0-based indices of unreachable arms when
///   every member is covered but one or more arms were subsumed by earlier unguarded arms.
/// - Returns [`MatchExhaustiveness::Exhaustive`] when every member is covered and no arm is dead.
pub fn check_match_exhaustiveness<A: Allocator>(
    cx: &mut TyCx<'_>,
    union_ty: &UnionTy<'_>,
    arms: &[MatchArm],
    alloc: A,
) -> Result<MatchExhaustiveness<A>, UnionError> {
    let scratch = cx.tys.allocator();
    let member_count = union_ty.members.len();
    let mut coverage = guard(cap::Vec::new(), scratch);
    let covered = &mut coverage.0;
    with alloc = scratch { covered.try_resize(member_count, false) }?;
    let mut remaining = member_count;
    let mut dead_arms = guard(cap::Vec::new(), scratch);
    let dead_scratch = &mut dead_arms.0;

    for (arm_idx, &arm) in arms.iter().enumerate() {
        match arm.kind {
            MatchArmKind::Member(ty) => {
                let key = erase_regions(cx, ty, scratch);
                let pos = union_ty.member_index(key)?;
                let slot = covered.get_mut_at(pos).ok_or(UnionError::UnknownMember { key })?;
                if *slot {
                    with alloc = scratch { dead_scratch.try_push(arm_idx) }?;
                } else if !arm.guarded {
                    *slot = true;
                    remaining -= 1;
                }
            }
            MatchArmKind::CatchAll => {
                if remaining == 0 {
                    with alloc = scratch { dead_scratch.try_push(arm_idx) }?;
                } else if !arm.guarded {
                    for slot in covered.iter_mut() {
                        *slot = true;
                    }
                    remaining = 0;
                }
            }
        }
    }

    if remaining > 0 {
        let mut missing = Vec::try_with_capacity_in(remaining, alloc)?;
        for (m, &is_cov) in union_ty.members.iter().zip(covered.iter()) {
            if !is_cov {
                missing.try_push(m.ty)?;
            }
        }
        return Ok(MatchExhaustiveness::MissingMembers(missing));
    }

    if !dead_scratch.is_empty() {
        let mut dead = Vec::try_with_capacity_in(dead_scratch.len(), alloc)?;
        dead.try_extend_from_slice(dead_scratch)?;
        return Ok(MatchExhaustiveness::DeadArm(dead));
    }

    Ok(MatchExhaustiveness::Exhaustive)
}

// -------------------------------------------------------------------------------------------------
// Monomorphization-time generic unions (`E | Timeout`) & inferred private error sets (`Result<T, _>`)
// -------------------------------------------------------------------------------------------------

/// Substituted form of one member during [`ParametricUnionTy::instantiate`].
#[derive(Clone, Copy, Debug)]
pub enum InstMember<'s> {
    /// Substitutes to one interned type. Union handles flatten and `!` drops out.
    Single(Ty),
    /// Substitutes to a nested union whose concrete members flatten into the enclosing union.
    Flatten(&'s [Ty]),
}

/// An unnormalized parametric union (`E | Timeout`, `A | B`) that may contain unconstrained type
/// parameters and normalizes, flattens, and deduplicates at monomorphization time.
#[derive(Debug)]
pub struct ParametricUnionTy<'a> {
    members: cap::Vec<Ty>,
    alloc: Alloc<'a>,
}

impl Drop for ParametricUnionTy<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.members.clear_and_free(); }
    }
}

impl<'a> ParametricUnionTy<'a> {
    /// Constructs a parametric union from raw member types (preserving type parameters without
    /// requiring `T != U` bounds up front; `!` is dropped immediately).
    pub fn from_members(raw: &[Ty], alloc: Alloc<'a>) -> Self {
        let mut members = with alloc = alloc { cap::Vec::from_slice(raw) };
        members.retain_mut(|ty| *ty != Ty::NEVER);
        Self { members, alloc }
    }

    /// Raw parametric members before instantiation.
    #[inline]
    pub fn members(&self) -> &[Ty] {
        &self.members
    }

    /// Instantiates this parametric union at monomorphization time: substitutes every member,
    /// flattens nested unions, drops `!`, deduplicates identical lifetime-erased keys, and
    /// collapses 0 -> [`NarrowResult::Empty`], 1 -> [`NarrowResult::Single`], or 2+ -> [`NarrowResult::Union`].
    pub fn instantiate<'b, 's>(
        &self,
        cx: &mut TyCx<'_>,
        mut subst: impl FnMut(Ty) -> InstMember<'s>,
        alloc: Alloc<'b>,
    ) -> Result<NarrowResult<'b>, UnionError> {
        let mut raw = crate::GuardedVec::try_with_capacity_in(self.members.len(), alloc)?;
        for &m in self.members.iter() {
            match subst(m) {
                InstMember::Single(ty) => raw.try_push(ty)?,
                InstMember::Flatten(nested) => {
                    for &ty in nested {
                        raw.try_push(ty)?;
                    }
                }
            }
        }
        let u = UnionTy::from_members(cx, raw.as_slice(), alloc)?;
        match u.members.as_slice() {
            [] => Ok(NarrowResult::Empty),
            [sole] => Ok(NarrowResult::Single(sole.ty)),
            [_, _, ..] => Ok(NarrowResult::Union(u)),
        }
    }
}

/// Accumulates error types returned by `?` / `Err(...)` / `return` sites in a private function
/// whose signature writes `Result<T, _>` ("infer inside, declare at the border").
#[derive(Debug)]
pub struct ErrorSetInfer<'a> {
    collected: cap::Vec<Ty>,
    alloc: Alloc<'a>,
}

impl Drop for ErrorSetInfer<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.collected.clear_and_free(); }
    }
}

impl<'a> ErrorSetInfer<'a> {
    /// Creates an empty error-set inference accumulator.
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self { collected: cap::Vec::new(), alloc }
    }

    /// Records a single error type produced by an expression (`?`, `Err(e)`).
    pub fn record_member(&mut self, ty: Ty) {
        if ty != Ty::NEVER {
            with alloc = self.alloc { self.collected.push(ty); }
        }
    }

    /// Records every member of a nested union error returned from a callee (`?` on a union).
    pub fn record_union(&mut self, u: &UnionTy<'_>) {
        for m in u.members() {
            self.record_member(m.ty);
        }
    }

    /// Finalizes the inferred error set into `!` (`Empty`), a single error type (`Single`), or
    /// the minimal canonical [`UnionTy`].
    pub fn finish<'b>(
        &self,
        cx: &mut TyCx<'_>,
        alloc: Alloc<'b>,
    ) -> Result<NarrowResult<'b>, UnionError> {
        let u = UnionTy::from_members(cx, &self.collected, alloc)?;
        match u.members.as_slice() {
            [] => Ok(NarrowResult::Empty),
            [sole] => Ok(NarrowResult::Single(sole.ty)),
            [_, _, ..] => Ok(NarrowResult::Union(u)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AUTO_TRAITS, AutoTrait, BranchCheck, DisjointBound, DuplicatePolicy, ErrorSetInfer, InstMember,
        MatchArm, MatchExhaustiveness, MemberLayout, NarrowResult, NicheKind,
        ParametricUnionTy, TryWidenPlan, Ty, TyCx, UnionError, UnionLayout, UnionLayoutError,
        UnionMaskError, UnionTy, WidenMode, cap,
        check_branch_against_expected, check_impl_allowed, check_match_exhaustiveness, erase_regions,
        guard, infer_branch_union, may_overlap, niche_for_ty, plan_try_widen, plan_try_widen_union,
    };
    use crate::ids::{Def, IntTy, List, Mutability, Region, UintTy};

    #[test]
    fn construction_and_remapping_preserve_allocator_refusals() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let fail = blaze_own::testing::FailAt::at(alloc, 0);
        let owner = blaze_own::Erased::new(&fail);
        let members = [Ty::BOOL, Ty::CHAR];
        assert!(matches!(
            UnionTy::from_members(&mut cx, &members, owner.handle()),
            Err(UnionError::AllocationRefused(blaze_own::AllocFailure::Refused { .. }))
        ));
        let param = cx.tys.param(0);
        fail.fail_at(fail.seen());
        assert!(matches!(
            may_overlap(&cx.tys, param, Ty::BOOL, &[], owner.handle()),
            Err(UnionError::AllocationRefused(blaze_own::AllocFailure::Refused { .. }))
        ));

        let src = UnionTy::from_members(&mut cx, &members, alloc)?;
        let dst = UnionTy::from_members(&mut cx, &[Ty::UNIT, Ty::BOOL, Ty::CHAR], alloc)?;
        fail.fail_at(fail.seen());
        assert!(matches!(
            plan_try_widen_union(&src, &dst, WidenMode::ByValue, owner.handle()),
            Err(UnionError::AllocationRefused(blaze_own::AllocFailure::Refused { .. }))
        ));
        Ok(())
    }

    #[test]
    fn narrowing_and_match_storage_propagate_refusals() -> Result<(), UnionError> {
        let fail = blaze_own::testing::FailAt::never(blaze_own::testing::heap().alloc());
        let owner = blaze_own::Erased::new(&fail);
        let alloc = owner.handle();
        let mut cx = TyCx::new_in(alloc);
        let u = UnionTy::from_members(&mut cx, &[Ty::BOOL, Ty::CHAR, Ty::UNIT], alloc)?;

        // The keep mask, then the retained members.
        for offset in 0..2 {
            fail.fail_at(fail.seen() + offset);
            assert!(matches!(
                u.narrow_remove_many(&mut cx, &[Ty::UNIT], alloc),
                Err(UnionError::AllocationRefused(blaze_own::AllocFailure::Refused { .. }))
            ));
        }
        // Coverage, scratch dead arms, then the owned dead-arm list.
        let arms = [MatchArm::catch_all(), MatchArm::catch_all()];
        for offset in 0..3 {
            fail.fail_at(fail.seen() + offset);
            assert!(matches!(
                check_match_exhaustiveness(&mut cx, &u, &arms, alloc),
                Err(UnionError::AllocationRefused(blaze_own::AllocFailure::Refused { .. }))
            ));
        }
        // Coverage succeeds, but allocation of missing-member witnesses fails.
        fail.fail_at(fail.seen() + 1);
        assert!(matches!(
            check_match_exhaustiveness(&mut cx, &u, &[], alloc),
            Err(UnionError::AllocationRefused(blaze_own::AllocFailure::Refused { .. }))
        ));
        fail.fail_at(fail.seen());
        assert!(matches!(
            u.try_narrow_keep_mask(&[true, true, true], alloc),
            Err(UnionMaskError::AllocationRefused(blaze_own::AllocFailure::Refused { .. }))
        ));
        fail.fail_at(fail.seen());
        let layout = MemberLayout { key: Ty::BOOL, size: 1, align: 1, niche: NicheKind::Bool };
        assert!(matches!(
            u.compute_layout(&[layout]),
            Err(UnionLayoutError::AllocationRefused(blaze_own::AllocFailure::Refused { .. }))
        ));
        Ok(())
    }

    #[test]
    fn tags_use_every_u16_value_once_after_deduplication() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let mut storage = guard(with alloc = alloc { cap::Vec::try_with_capacity(65_538) }?, alloc);
        let raw = &mut storage.0;
        for id in 0..65_536u32 {
            with alloc = alloc { raw.try_push(cx.tys.adt(Def(id), List::EMPTY)) }?;
        }
        let last = raw[65_535];
        with alloc = alloc { raw.try_push(last) }?;
        let full = UnionTy::from_members(&mut cx, raw, alloc)?;
        assert_eq!(full.tag_of_key(last), Some(u16::MAX));
        with alloc = alloc { raw.try_push(cx.tys.adt(Def(65_536), List::EMPTY)) }?;
        assert_eq!(
            UnionTy::from_members(&mut cx, raw, alloc).unwrap_err(),
            UnionError::TooManyMembers { count: 65_537 }
        );
        Ok(())
    }

    #[test]
    fn niche_must_fit_and_zero_sized_members_still_require_alignment() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let u = UnionTy::from_members(&mut cx, &[Ty::BOOL, Ty::UNIT], alloc)?;
        let zsts = u.compute_layout_with(|_| (0, 8, NicheKind::Bool));
        assert_eq!(zsts.map(|l| (l.tag_bytes, l.payload_offset, l.size)), Ok((1, 8, 8)));
        for niche in [
            NicheKind::Range { offset: 1, invalid_values: 1 },
            NicheKind::Range { offset: 0, invalid_values: 256 },
        ] {
            let layout = u.compute_layout_with(|key| {
                if key == Ty::BOOL { (1, 1, niche) } else { (0, 1, NicheKind::None) }
            });
            assert_eq!(layout.map(|l| l.tag_bytes), Ok(1));
        }
        let layout = u.compute_layout_with(|key| {
            if key == Ty::BOOL { (1, 1, NicheKind::Bool) } else { (0, 8, NicheKind::None) }
        });
        assert_eq!(layout.map(|l| (l.tag_bytes, l.align, l.size)), Ok((0, 8, 8)));
        Ok(())
    }

    #[test]
    fn invalid_union_layouts_preserve_the_cause() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let u = UnionTy::from_members(&mut cx, &[Ty::BOOL], alloc)?;
        for align in [0, 3] {
            assert_eq!(
                u.compute_layout_with(|_| (1, align, NicheKind::None)),
                Err(UnionLayoutError::InvalidAlignment { key: Ty::BOOL, align })
            );
        }
        assert_eq!(
            u.compute_layout_with(|_| (u32::MAX, 2, NicheKind::None)),
            Err(UnionLayoutError::Overflow)
        );
        let tagged = UnionTy::from_members(&mut cx, &[Ty::BOOL, Ty::UNIT], alloc)?;
        assert_eq!(
            tagged.compute_layout_with(|_| (u32::MAX, 1, NicheKind::None)),
            Err(UnionLayoutError::Overflow)
        );
        assert_eq!(u.compute_layout(&[]), Err(UnionLayoutError::MissingMember { key: Ty::BOOL }));
        let l = MemberLayout { key: Ty::BOOL, size: 1, align: 1, niche: NicheKind::Bool };
        assert_eq!(
            u.compute_layout(&[l, MemberLayout { size: 2, ..l }]),
            Err(UnionLayoutError::ConflictingMember { key: Ty::BOOL })
        );
        assert_eq!(u.compute_layout(&[l, l]), u.compute_layout_with(|_| (1, 1, NicheKind::Bool)));
        Ok(())
    }

    #[test]
    fn mask_length_must_match_the_union() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let u = UnionTy::from_members(&mut cx, &[Ty::BOOL], alloc)?;
        for mask in [&[][..], &[true, false][..]] {
            assert_eq!(
                u.try_narrow_keep_mask(mask, alloc).err(),
                Some(UnionMaskError::Length { expected: 1, actual: mask.len() })
            );
        }
        assert!(matches!(u.try_narrow_keep_mask(&[false], alloc), Ok(NarrowResult::Empty)));
        assert!(matches!(u.try_narrow_keep_mask(&[true], alloc), Ok(NarrowResult::Single(ty)) if ty == Ty::BOOL));
        Ok(())
    }

    #[test]
    fn reference_injection_distinguishes_exact_widening_and_unrelated_members() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let ab = UnionTy::from_members(&mut cx, &[Ty::BOOL, Ty::uint(UintTy::U8)], alloc)?;
        let ab_ty = ab.to_ty(&mut cx);
        let ref_ab = cx.tys.reference(Region::STATIC, ab_ty, Mutability::Not);
        let ref_a = cx.tys.reference(Region::STATIC, Ty::BOOL, Mutability::Not);
        let ref_char = cx.tys.reference(Region::STATIC, Ty::CHAR, Mutability::Not);
        let mut_ref_a = cx.tys.reference(Region::STATIC, Ty::BOOL, Mutability::Mut);
        let dst = UnionTy::from_members(&mut cx, &[ref_ab, Ty::int(IntTy::I32)], alloc)?;
        let target_tag = dst.tag_of(&mut cx, ref_ab, alloc).ok_or(UnionError::UnknownMember { key: ref_ab })?;
        assert_eq!(
            plan_try_widen(&mut cx, ref_ab, &dst, alloc),
            Ok(TryWidenPlan::InjectMember { target_tag })
        );
        assert_eq!(plan_try_widen(&mut cx, ref_a, &dst, alloc), Err(UnionError::RefCannotWiden));
        for src in [ref_char, mut_ref_a] {
            let missing_member = erase_regions(&mut cx, src, alloc);
            assert_eq!(plan_try_widen(&mut cx, src, &dst, alloc), Err(UnionError::NotSubset { missing_member }));
        }
        Ok(())
    }

    #[test]
    fn widening_rejects_absent_references_and_non_type_arguments() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let u = UnionTy::from_members(&mut cx, &[Ty::BOOL, Ty::UNIT], alloc)?;
        let ty = u.to_ty(&mut cx);
        let out = cx.tys.out_ref(Region::STATIC, ty);
        let mut deep = ty;
        for _ in 0..33 {
            deep = cx.tys.reference(Region::STATIC, deep, Mutability::Not);
        }
        for src in [deep, out] {
            let missing_member = erase_regions(&mut cx, src, alloc);
            assert_eq!(plan_try_widen(&mut cx, src, &u, alloc), Err(UnionError::NotSubset { missing_member }));
        }
        let list = cx.tys.mk_list(&[Region::STATIC.arg()]);
        let bad = cx.tys.union(list);
        assert_eq!(plan_try_widen(&mut cx, bad, &u, alloc), Err(UnionError::UnknownMember { key: bad }));
        Ok(())
    }

    #[test]
    fn wide_tuple_exhausts_overlap_budget_before_stack_growth() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let param = cx.tys.param(0);
        let generic = cx.tys.tuple_of(&[param; super::MAX_OVERLAP_STEPS]);
        let rigid = cx.tys.tuple_of(&[Ty::BOOL; super::MAX_OVERLAP_STEPS]);

        // The root spends one step. Permit its allocation and refuse the first growth.
        let fail = blaze_own::testing::FailAt::at(alloc, 1);
        let owner = blaze_own::Erased::new(&fail);
        assert_eq!(
            may_overlap(&cx.tys, generic, rigid, &[], owner.handle()),
            Err(UnionError::StepLimitExceeded)
        );
        assert_eq!(fail.seen(), 1);
    }

    #[test]
    fn overlap_budget_exhaustion_is_not_param_overlap() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let mark = cx.tys.list_mark();
        for index in (0u32..).take(super::MAX_OVERLAP_STEPS) {
            let param = cx.tys.param(index);
            cx.tys.list_push(param.arg());
        }
        let params = cx.tys.list_finish(mark);
        // The root comparison spends one step, leaving the final member unvisited.
        let poly = cx.tys.union(params);
        assert_eq!(may_overlap(&cx.tys, poly, Ty::BOOL, &[], alloc), Err(UnionError::StepLimitExceeded));
        let generic = cx.tys.tuple(params);
        let rigid = cx.tys.tuple_of(&[Ty::BOOL; super::MAX_OVERLAP_STEPS]);
        assert!(matches!(
            UnionTy::from_members(&mut cx, &[generic, rigid], alloc),
            Err(UnionError::StepLimitExceeded)
        ));
    }

    #[test]
    fn overlap_survives_reordering_and_const_substitution() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let t = cx.tys.param(0);
        let a = cx.tys.mk_ty_list(&[Ty::CHAR, t]);
        let b = cx.tys.mk_ty_list(&[Ty::BOOL, Ty::CHAR]);
        let poly = cx.tys.union(a);
        let concrete = cx.tys.union(b);
        assert_eq!(may_overlap(&cx.tys, poly, concrete, &[], alloc), Ok(true));
        assert_eq!(may_overlap(&cx.tys, poly, Ty::CHAR, &[], alloc), Ok(true));
        assert_eq!(may_overlap(&cx.tys, Ty::CHAR, poly, &[], alloc), Ok(true));
        assert_eq!(may_overlap(&cx.tys, Ty::BOOL, poly, &[], alloc), Ok(false));
        let n = cx.tys.const_value(t, 1);
        let m = cx.tys.const_value(Ty::uint(UintTy::Usize), 1);
        let a = cx.tys.array(Ty::BOOL, n);
        let b = cx.tys.array(Ty::BOOL, m);
        assert_eq!(may_overlap(&cx.tys, a, b, &[], alloc), Ok(true));
        let n = cx.tys.const_bound(0, 0);
        let r1 = cx.tys.mk_list(&[n.arg(), n.arg()]);
        let r2 = cx.tys.mk_list(&[m.arg(), m.arg()]);
        let a = cx.tys.pat(Ty::uint(UintTy::Usize), r1);
        let b = cx.tys.pat(Ty::uint(UintTy::Usize), r2);
        assert_eq!(may_overlap(&cx.tys, a, b, &[], alloc), Ok(true));
    }

    #[test]
    fn identity_order_independence_and_lifetime_erasure_dedup() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let a = cx.tys.adt(Def(1), List::EMPTY);
        let b = cx.tys.adt(Def(2), List::EMPTY);
        let c = cx.tys.adt(Def(3), List::EMPTY);

        // 1. Order independence: A | B | C == C | A | B == B | C | A.
        let u1 = UnionTy::from_members(&mut cx, &[a, b, c], alloc)?;
        let u2 = UnionTy::from_members(&mut cx, &[c, a, b], alloc)?;
        let u3 = UnionTy::from_members(&mut cx, &[b, c, a], alloc)?;
        assert!(u1.eq_canonical(&u2));
        assert!(u2.eq_canonical(&u3));
        assert_eq!(u1.len(), 3);

        // 2. Lifetime erasure deduplication: &'a str | &'b str collapses into ONE member.
        let re_a = cx.tys.re_early_param(0);
        let re_b = cx.tys.re_early_param(1);
        let ref_a_str = cx.tys.reference(re_a, Ty::STR, Mutability::Not);
        let ref_b_str = cx.tys.reference(re_b, Ty::STR, Mutability::Not);
        let collapsed = UnionTy::from_members(&mut cx, &[ref_a_str, ref_b_str], alloc)?;
        assert_eq!(collapsed.len(), 1);
        let erased_str_ref = erase_regions(&mut cx, ref_a_str, alloc);
        assert_eq!(collapsed.members()[0].key, erased_str_ref);
        let reversed = UnionTy::from_members(&mut cx, &[ref_b_str, ref_a_str], alloc)?;
        assert_eq!(collapsed.members(), reversed.members());

        // 3. RejectDuplicate policy explicitly rejects identical erased keys (&'a str | &'b str).
        assert_eq!(
            UnionTy::from_members_with_policy(
                &mut cx,
                &[ref_a_str, ref_b_str],
                &[],
                DuplicatePolicy::RejectDuplicate,
                alloc,
            )
            .unwrap_err(),
            UnionError::DuplicateMember { key: erased_str_ref }
        );

        // 4. `!` is the identity element of union: A | ! == A.
        let with_never = UnionTy::from_members(&mut cx, &[a, Ty::NEVER], alloc)?;
        let just_a = UnionTy::from_members(&mut cx, &[a], alloc)?;
        assert!(with_never.eq_canonical(&just_a));
        Ok(())
    }

    #[test]
    fn generic_param_disjoint_bounds_enforce_t_ne_u() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let t = cx.tys.param(0);
        let u = cx.tys.param(1);
        let u32_ty = Ty::uint(UintTy::U32);

        // Without `T != U`, `T | U` is rejected as potentially identical.
        assert_eq!(
            UnionTy::from_members(&mut cx, &[t, u], alloc).unwrap_err(),
            UnionError::ParamOverlap { lhs: t, rhs: u }
        );

        // Without `T != u32`, `T | u32` is also rejected.
        assert_eq!(
            UnionTy::from_members(&mut cx, &[t, u32_ty], alloc).unwrap_err(),
            UnionError::ParamOverlap { lhs: u32_ty, rhs: t }
        );

        // With `T != U` bound (symmetric: `U != T` works too), `T | U` is accepted.
        let t_ne_u = DisjointBound::new(&mut cx, u, t, alloc);
        let valid_tu = UnionTy::from_members_with_policy(
            &mut cx,
            &[t, u],
            &[t_ne_u],
            DuplicatePolicy::CollapseIdentical,
            alloc,
        )?;
        assert_eq!(valid_tu.len(), 2);

        // Generic ADTs with same head (`Box<T> | Box<U>`) require `T != U`.
        let list_t = cx.tys.mk_ty_list(&[t]);
        let list_u = cx.tys.mk_ty_list(&[u]);
        let box_t = cx.tys.adt(Def(10), list_t);
        let box_u = cx.tys.adt(Def(10), list_u);
        assert_eq!(
            UnionTy::from_members(&mut cx, &[box_t, box_u], alloc).unwrap_err(),
            UnionError::ParamOverlap { lhs: box_t, rhs: box_u }
        );
        let valid_boxes = UnionTy::from_members_with_policy(
            &mut cx,
            &[box_t, box_u],
            &[t_ne_u],
            DuplicatePolicy::CollapseIdentical,
            alloc,
        )?;
        assert_eq!(valid_boxes.len(), 2);

        // Generic ADTs with DIFFERENT heads (`Vec<T> | Option<U>`) are provably disjoint without bounds!
        let vec_t = cx.tys.adt(Def(11), list_t);
        let opt_u = cx.tys.adt(Def(12), list_u);
        let disjoint_adts = UnionTy::from_members(&mut cx, &[vec_t, opt_u], alloc)?;
        assert_eq!(disjoint_adts.len(), 2);
        Ok(())
    }

    #[test]
    fn local_tag_layout_u8_u16_and_niche_reuse() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let u8_ty = Ty::uint(UintTy::U8);
        let u32_ty = Ty::uint(UintTy::U32);
        let i64_ty = Ty::int(IntTy::I64);
        let ref_str = cx.tys.reference(Region::STATIC, Ty::STR, Mutability::Not);
        let ref_erased = erase_regions(&mut cx, ref_str, alloc);

        // 1. Standard 3-member union: u8 tag (1 byte), align 8, payload_offset 8, total size 16.
        let u = UnionTy::from_members(&mut cx, &[u8_ty, u32_ty, i64_ty], alloc)?;
        let lay = u.compute_layout(&[
            MemberLayout { key: u8_ty, size: 1, align: 1, niche: NicheKind::None },
            MemberLayout { key: u32_ty, size: 4, align: 4, niche: NicheKind::None },
            MemberLayout { key: i64_ty, size: 8, align: 8, niche: NicheKind::None },
        ]);
        assert_eq!(lay, Ok(UnionLayout {
            tag_bytes: 1,
            payload_offset: 8,
            payload_size: 8,
            align: 8,
            size: 16,
            niche_reused: false,
            niche_member: None,
        }));

        // 2. Niche reuse with `bool | () | UnitB`: 254 niche values absorb 2 ZST variants -> 1 byte total!
        let unit_b = cx.tys.adt(Def(99), List::EMPTY);
        let bool_union = UnionTy::from_members(&mut cx, &[Ty::BOOL, Ty::UNIT, unit_b], alloc)?;
        let bool_lay = bool_union.compute_layout(&[
            MemberLayout { key: Ty::BOOL, size: 1, align: 1, niche: niche_for_ty(&cx.tys, Ty::BOOL) },
            MemberLayout { key: Ty::UNIT, size: 0, align: 1, niche: NicheKind::None },
            MemberLayout { key: unit_b, size: 0, align: 1, niche: NicheKind::None },
        ]);
        assert_eq!(
            bool_lay.map(|l| (l.niche_reused, l.tag_bytes, l.payload_offset, l.size, l.align)),
            Ok((true, 0, 0, 1, 1))
        );

        // 3. Niche reuse with `&str | ()` (NonZero niche): 16 bytes instead of 24!
        let opt_str = UnionTy::from_members(&mut cx, &[ref_str, Ty::UNIT], alloc)?;
        let opt_lay = opt_str.compute_layout(&[
            MemberLayout { key: ref_erased, size: 16, align: 8, niche: niche_for_ty(&cx.tys, ref_erased) },
            MemberLayout { key: Ty::UNIT, size: 0, align: 1, niche: NicheKind::None },
        ]);
        assert_eq!(
            opt_lay.map(|l| (l.niche_reused, l.tag_bytes, l.size, l.align)),
            Ok((true, 0, 16, 8))
        );

        // 4. Tag width threshold: <= 256 members => u8 (1 byte), 257 members => u16 (2 bytes).
        assert_eq!(UnionTy::local_tag_bytes_for_count(1), 0);
        assert_eq!(UnionTy::local_tag_bytes_for_count(2), 1);
        assert_eq!(UnionTy::local_tag_bytes_for_count(256), 1);
        assert_eq!(UnionTy::local_tag_bytes_for_count(257), 2);

        let mut many = [Ty::NEVER; 257];
        for (slot, id) in many.iter_mut().zip(1000..1257u32) {
            *slot = cx.tys.adt(Def(id), List::EMPTY);
        }
        let big = UnionTy::from_members(&mut cx, &many, alloc)?;
        assert_eq!(big.len(), 257);
        assert_eq!(big.local_tag_bytes(), 2);
        let big_lay = big.compute_layout_with(|_| (4, 4, NicheKind::None));
        assert_eq!(big_lay.map(|l| (l.tag_bytes, l.payload_offset, l.size)), Ok((2, 4, 8)));
        Ok(())
    }

    #[test]
    fn widening_retag_map_and_ref_widening_rejection() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let a = cx.tys.adt(Def(1), List::EMPTY);
        let b = cx.tys.adt(Def(2), List::EMPTY);
        let c = cx.tys.adt(Def(3), List::EMPTY);
        let d = cx.tys.adt(Def(4), List::EMPTY);

        let ac = UnionTy::from_members(&mut cx, &[a, c], alloc)?;
        let abc = UnionTy::from_members(&mut cx, &[c, b, a], alloc)?;
        let ca = UnionTy::from_members(&mut cx, &[c, a], alloc)?;
        let ad = UnionTy::from_members(&mut cx, &[a, d], alloc)?;

        // By-value widening `A | C` -> `A | B | C`: tag 0 (A) -> 0, tag 1 (C) -> 2.
        assert_eq!(ac.can_widen(&abc), Ok(()));
        let map = ac.widen_tag_map(&abc, alloc)?;
        assert_eq!(map.as_slice(), &[0, 2]);
        assert_eq!(abc.members()[usize::from(map[0])].key, ac.members()[0].key);
        assert_eq!(abc.members()[usize::from(map[1])].key, ac.members()[1].key);

        // Reference widening `&(A | C)` -> `&(A | B | C)` is FORBIDDEN.
        assert_eq!(
            ac.can_widen_in_mode(&abc, WidenMode::ByRef(Mutability::Not)),
            Err(UnionError::RefCannotWiden)
        );
        assert_eq!(
            ac.widen_tag_map_in_mode(&abc, WidenMode::ByRef(Mutability::Mut), alloc)
                .unwrap_err(),
            UnionError::RefCannotWiden
        );

        // Same canonical union behind a reference (`&(A | C)` == `&(C | A)`) is identity (allowed).
        assert_eq!(
            ac.can_widen_in_mode(&ca, WidenMode::ByRef(Mutability::Not)),
            Ok(())
        );

        // Non-subset widening (`A | D` -> `A | B | C`) fails with `NotSubset { missing_member: D }`.
        assert_eq!(
            ad.can_widen(&abc),
            Err(UnionError::NotSubset { missing_member: d })
        );
        assert_eq!(
            ad.widen_tag_map(&abc, alloc).unwrap_err(),
            UnionError::NotSubset { missing_member: d }
        );
        Ok(())
    }

    #[test]
    fn nested_value_union_deduplicates_and_narrows_by_member() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let (a, b, c) = (Ty::BOOL, Ty::CHAR, Ty::uint(UintTy::U32));
        let ab = UnionTy::from_members(&mut cx, &[b, a], alloc)?.to_ty(&mut cx);
        let nested = cx.tys.mk_ty_list(&[ab, Ty::NEVER, c]);
        let nested = cx.tys.union(nested);
        let abc = UnionTy::from_members(&mut cx, &[nested, a, ab], alloc)?;
        assert!(abc.eq_canonical(&UnionTy::from_members(&mut cx, &[a, b, c], alloc)?));
        assert!(abc.contains_ty(&mut cx, a, alloc));
        assert!(!abc.contains_ty(&mut cx, ab, alloc));
        assert!(matches!(
            UnionTy::from_members_with_policy(
                &mut cx, &[ab, ab], &[], DuplicatePolicy::RejectDuplicate, alloc,
            ),
            Err(UnionError::DuplicateMember { .. })
        ));

        let NarrowResult::Union(bc) = abc.narrow_without_member(&mut cx, a, alloc)? else {
            panic!("expected B | C");
        };
        assert!(bc.eq_canonical(&UnionTy::from_members(&mut cx, &[b, c], alloc)?));
        assert!(bc.is_subset_of(&abc));
        assert!(!abc.is_subset_of(&bc));
        assert!(matches!(
            bc.narrow_without_member(&mut cx, b, alloc)?,
            NarrowResult::Single(remaining) if remaining == c
        ));

        let e = cx.tys.param(0);
        let poly = ParametricUnionTy::from_members(&[e, c], alloc);
        for (argument, expected) in [(b, &bc), (ab, &abc)] {
            let result = poly.instantiate(
                &mut cx,
                |ty| InstMember::Single(if ty == e { argument } else { ty }),
                alloc,
            )?;
            assert!(matches!(result, NarrowResult::Union(u) if u.eq_canonical(expected)));
        }
        Ok(())
    }

    #[test]
    fn narrowing_collapses_union_to_union_single_and_empty() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let io_err = cx.tys.adt(Def(1), List::EMPTY);
        let parse_err = cx.tys.adt(Def(2), List::EMPTY);
        let timeout_err = cx.tys.adt(Def(3), List::EMPTY);
        let other_err = cx.tys.adt(Def(4), List::EMPTY);

        let u3 = UnionTy::from_members(&mut cx, &[io_err, parse_err, timeout_err], alloc)?;

        // Removing an absent member returns `UnknownMember`.
        assert_eq!(
            u3.narrow_remove(&mut cx, other_err, alloc).unwrap_err(),
            UnionError::UnknownMember { key: other_err }
        );

        // 3 -> 2: `Io | Parse | Timeout` \ {Io} => `Parse | Timeout`.
        let NarrowResult::Union(u2) = u3.narrow_remove(&mut cx, io_err, alloc)? else {
            panic!("expected narrowed 2-member union");
        };
        let expected_u2 = UnionTy::from_members(&mut cx, &[parse_err, timeout_err], alloc)?;
        assert!(u2.eq_canonical(&expected_u2));

        // 2 -> 1: `Parse | Timeout` \ {Parse} => `Single(Timeout)`.
        let NarrowResult::Single(sole) = u2.narrow_remove(&mut cx, parse_err, alloc)? else {
            panic!("expected Single(timeout_err)");
        };
        assert_eq!(sole, timeout_err);

        // 1 -> 0: `Timeout` \ {Timeout} => `Empty`.
        let u1 = UnionTy::from_members(&mut cx, &[timeout_err], alloc)?;
        assert!(matches!(
            u1.narrow_remove(&mut cx, timeout_err, alloc)?,
            NarrowResult::Empty
        ));
        Ok(())
    }

    #[test]
    fn fixed_auto_traits_impl_forbidden_and_no_implicit_inference() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let a = cx.tys.adt(Def(1), List::EMPTY);
        let b = cx.tys.adt(Def(2), List::EMPTY);
        let u = UnionTy::from_members(&mut cx, &[a, b], alloc)?;

        // 1. Exact fixed allowlist of 11 traits.
        assert_eq!(AUTO_TRAITS.len(), 11);
        for name in [
            "Debug", "Display", "Error", "Clone", "Copy", "PartialEq", "Eq", "Hash", "Send",
            "Sync", "Unpin",
        ] {
            assert!(AutoTrait::is_allowed_name(name));
            assert!(u.supports_trait_by_name(name, |_, _| true));
        }

        // Non-allowlisted traits are NEVER lifted onto unions, even if every member implements them.
        for forbidden in ["Default", "Ord", "PartialOrd", "Serialize", "Deserialize", "Iterator"] {
            assert!(!AutoTrait::is_allowed_name(forbidden));
            assert!(!u.supports_trait_by_name(forbidden, |_, _| true));
        }

        // If one member lacks a trait (e.g. `b` is not `Copy`), the union does NOT implement it.
        assert!(!u.supports_auto_trait(AutoTrait::Copy, |ty, tr| !(ty == b && tr == AutoTrait::Copy)));
        assert!(u.supports_auto_trait(AutoTrait::Debug, |ty, tr| !(ty == b && tr == AutoTrait::Copy)));

        // 2. User-written `impl` blocks on unions are strictly forbidden.
        assert_eq!(check_impl_allowed(), Err(UnionError::ImplForbidden));
        assert_eq!(u.check_impl_allowed(), Err(UnionError::ImplForbidden));

        // 3. No implicit union inference for unannotated heterogeneous branches.
        let u8_ty = Ty::uint(UintTy::U8);
        let str_ref = cx.tys.reference(Region::STATIC, Ty::STR, Mutability::Not);
        assert_eq!(
            infer_branch_union(u8_ty, str_ref),
            Err(UnionError::NoImplicitUnion { lhs: u8_ty, rhs: str_ref })
        );
        assert_eq!(
            check_branch_against_expected(&mut cx, u8_ty, str_ref, None, alloc),
            Err(UnionError::NoImplicitUnion { lhs: u8_ty, rhs: str_ref })
        );

        // Homogeneous or diverging branches still typecheck without a union.
        assert_eq!(infer_branch_union(u8_ty, u8_ty), Ok(u8_ty));
        assert_eq!(infer_branch_union(u8_ty, Ty::NEVER), Ok(u8_ty));
        assert_eq!(infer_branch_union(Ty::NEVER, str_ref), Ok(str_ref));

        // Explicitly annotated union type accepts both branches and maps them to local tags.
        let annotated = UnionTy::from_members(&mut cx, &[u8_ty, str_ref], alloc)?;
        let checked = check_branch_against_expected(&mut cx, u8_ty, str_ref, Some(&annotated), alloc)?;
        assert_eq!(
            checked,
            BranchCheck::AnnotatedUnion {
                lhs_tag: annotated.tag_of(&mut cx, u8_ty, alloc),
                rhs_tag: annotated.tag_of(&mut cx, str_ref, alloc),
            }
        );
        Ok(())
    }

    #[test]
    fn residual_narrowing_parametric_monomorphization_inferred_set_and_20_members() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let io_err = cx.tys.adt(Def(10), List::EMPTY);
        let parse_err = cx.tys.adt(Def(11), List::EMPTY);
        let timeout_err = cx.tys.adt(Def(12), List::EMPTY);
        let stopped_err = cx.tys.adt(Def(13), List::EMPTY);
        let param_e = cx.tys.param(0);

        // 1. Multi-member residual narrowing: handle Io + Parse, forward remaining `Timeout | Stopped`.
        let u4 = UnionTy::from_members(&mut cx, &[io_err, parse_err, timeout_err, stopped_err], alloc)?;
        let NarrowResult::Union(residual) =
            u4.narrow_remove_many(&mut cx, &[io_err, parse_err], alloc)?
        else {
            panic!("expected 2-member residual union");
        };
        let caller_ret = UnionTy::from_members(&mut cx, &[timeout_err, stopped_err], alloc)?;
        assert!(residual.eq_canonical(&caller_ret));
        assert!(residual.can_widen(&caller_ret).is_ok());

        // Redundant arm is rejected.
        assert_eq!(
            u4.narrow_remove_many(&mut cx, &[io_err, io_err], alloc).unwrap_err(),
            UnionError::RedundantArm { key: io_err }
        );

        // 2. Parametric union `E | Timeout` instantiated at monomorphization time:
        let poly = ParametricUnionTy::from_members(&[param_e, timeout_err], alloc);
        // 2a. E = Timeout -> collapses to Single(Timeout)!
        let NarrowResult::Single(collapsed) = poly
            .instantiate(
                &mut cx,
                |t| if t == param_e { InstMember::Single(timeout_err) } else { InstMember::Single(t) },
                alloc,
            )?
        else {
            panic!("expected Single(Timeout)");
        };
        assert_eq!(collapsed, timeout_err);

        // 2b. E = (Io | Parse) -> flattens into `Io | Parse | Timeout`!
        let inner = [io_err, parse_err];
        let NarrowResult::Union(flattened) = poly
            .instantiate(
                &mut cx,
                |t| if t == param_e { InstMember::Flatten(&inner) } else { InstMember::Single(t) },
                alloc,
            )?
        else {
            panic!("expected 3-member flattened union");
        };
        let expected_flat = UnionTy::from_members(&mut cx, &[io_err, parse_err, timeout_err], alloc)?;
        assert!(flattened.eq_canonical(&expected_flat));

        // 3. Inferred private error set (`Result<T, _>`):
        let mut infer = ErrorSetInfer::new(alloc);
        infer.record_member(io_err);
        infer.record_union(&caller_ret);
        infer.record_member(io_err); // duplicate collapsed
        let NarrowResult::Union(inferred) = infer.finish(&mut cx, alloc)? else {
            panic!("expected 3-member inferred error set");
        };
        let expected_inf = UnionTy::from_members(&mut cx, &[io_err, timeout_err, stopped_err], alloc)?;
        assert!(inferred.eq_canonical(&expected_inf));

        // 4. Arbitrary arity (> 12 members): 20-member union with u8 local tag & widening.
        let mut twenty = [Ty::NEVER; 20];
        for (slot, d) in twenty.iter_mut().zip(100..120u32) {
            *slot = cx.tys.adt(Def(d), List::EMPTY);
        }
        let u20 = UnionTy::from_members(&mut cx, &twenty, alloc)?;
        assert_eq!(u20.len(), 20);
        assert_eq!(u20.local_tag_bytes(), 1);
        let sub = UnionTy::from_members(&mut cx, &[twenty[3], twenty[17]], alloc)?;
        let tag_map = sub.widen_tag_map(&u20, alloc)?;
        assert_eq!(tag_map.as_slice(), &[3, 17]);
        Ok(())
    }

    fn verified_generic_unions<'a>(
        cx: &mut TyCx<'_>,
        alloc: super::Alloc<'a>,
    ) -> Result<(UnionTy<'a>, UnionTy<'a>), UnionError> {
        let t = cx.tys.param(0);
        let u = cx.tys.param(1);
        let word = Ty::uint(UintTy::U32);
        let distinct = DisjointBound::new(cx, t, u, alloc);
        let policy = DuplicatePolicy::CollapseIdentical;
        let pair = UnionTy::from_members_with_policy(cx, &[t, u], &[distinct], policy, alloc)?;
        let bounds = [
            distinct,
            DisjointBound::new(cx, t, word, alloc),
            DisjointBound::new(cx, u, word, alloc),
        ];
        let wider = UnionTy::from_members_with_policy(cx, &[t, u, word], &bounds, policy, alloc)?;
        Ok((pair, wider))
    }

    #[test]
    fn try_widen_rejects_unproven_generic_source_before_subset_check() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let t = cx.tys.param(0);
        let u = cx.tys.param(1);
        let members = cx.tys.mk_list(&[t.arg(), u.arg()]);
        let src = cx.tys.union(members);
        let dst = UnionTy::from_members(&mut cx, &[Ty::BOOL, Ty::CHAR], alloc)?;
        assert_eq!(
            plan_try_widen(&mut cx, src, &dst, alloc),
            Err(UnionError::ParamOverlap { lhs: t, rhs: u })
        );
        Ok(())
    }

    #[test]
    fn try_widen_verified_generic_union_is_identity() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let (pair, _) = verified_generic_unions(&mut cx, alloc)?;
        let src = pair.to_ty(&mut cx);
        assert_eq!(plan_try_widen(&mut cx, src, &pair, alloc), Ok(TryWidenPlan::Identity));
        Ok(())
    }

    #[test]
    fn try_widen_verified_generic_union_remaps_tags() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let (pair, wider) = verified_generic_unions(&mut cx, alloc)?;
        let src = pair.to_ty(&mut cx);
        let plan = plan_try_widen(&mut cx, src, &wider, alloc)?;
        assert!(matches!(plan, TryWidenPlan::RemapTags(tags) if tags.as_slice() == &[1, 2]));
        Ok(())
    }

    #[test]
    fn try_widen_verified_generic_union_rejects_reference_retagging() -> Result<(), UnionError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let (pair, wider) = verified_generic_unions(&mut cx, alloc)?;
        let pair_ty = pair.to_ty(&mut cx);
        let wider_ty = wider.to_ty(&mut cx);
        let src = cx.tys.reference(Region::STATIC, pair_ty, Mutability::Not);
        let target = cx.tys.reference(Region::STATIC, wider_ty, Mutability::Not);
        let dst = UnionTy::from_members(&mut cx, &[target], alloc)?;
        assert_eq!(plan_try_widen(&mut cx, src, &dst, alloc), Err(UnionError::RefCannotWiden));
        Ok(())
    }

    #[test]
    fn plan_try_widen_identity_inject_remap_nonsubset_and_ref_rejection() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let a = cx.tys.adt(Def(201), List::EMPTY);
        let b = cx.tys.adt(Def(202), List::EMPTY);
        let c = cx.tys.adt(Def(203), List::EMPTY);
        let d = cx.tys.adt(Def(204), List::EMPTY);

        let Ok(abc) = UnionTy::from_members(&mut cx, &[a, b, c], alloc) else {
            panic!("failed to construct A | B | C");
        };
        let Ok(ac) = UnionTy::from_members(&mut cx, &[a, c], alloc) else {
            panic!("failed to construct A | C");
        };
        let Ok(ad) = UnionTy::from_members(&mut cx, &[a, d], alloc) else {
            panic!("failed to construct A | D");
        };
        let Ok(solo_a) = UnionTy::from_members(&mut cx, &[a], alloc) else {
            panic!("failed to construct solo A");
        };

        // 1. Identity: `!` (never), identical union, reordered union `C | A | B`, and solo `A -> { A }`.
        assert_eq!(plan_try_widen(&mut cx, Ty::NEVER, &abc, alloc), Ok(TryWidenPlan::Identity));
        let abc_ty = abc.to_ty(&mut cx);
        assert_eq!(plan_try_widen(&mut cx, abc_ty, &abc, alloc), Ok(TryWidenPlan::Identity));
        let cab_list = cx.tys.mk_ty_list(&[c, a, b]);
        let cab_ty = cx.tys.union(cab_list);
        assert_eq!(plan_try_widen(&mut cx, cab_ty, &abc, alloc), Ok(TryWidenPlan::Identity));
        assert_eq!(plan_try_widen(&mut cx, a, &solo_a, alloc), Ok(TryWidenPlan::Identity));

        // 2. Single-member `?` injection: `A -> A | B | C`, `B -> A | B | C`, `C -> A | B | C`.
        assert_eq!(
            plan_try_widen(&mut cx, a, &abc, alloc),
            Ok(TryWidenPlan::InjectMember { target_tag: 0 })
        );
        assert_eq!(
            plan_try_widen(&mut cx, b, &abc, alloc),
            Ok(TryWidenPlan::InjectMember { target_tag: 1 })
        );
        assert_eq!(
            plan_try_widen(&mut cx, c, &abc, alloc),
            Ok(TryWidenPlan::InjectMember { target_tag: 2 })
        );

        // Single non-union reference member `&'a str` injects cleanly into `&'b str | A`.
        let re_a = cx.tys.re_early_param(0);
        let re_b = cx.tys.re_early_param(1);
        let ref_a_str = cx.tys.reference(re_a, Ty::STR, Mutability::Not);
        let ref_b_str = cx.tys.reference(re_b, Ty::STR, Mutability::Not);
        let Ok(str_or_a) = UnionTy::from_members(&mut cx, &[ref_b_str, a], alloc) else {
            panic!("failed to construct &str | A");
        };
        let Some(str_tag) = str_or_a.tag_of(&mut cx, ref_a_str, alloc) else {
            panic!("expected &str member tag");
        };
        assert_eq!(
            plan_try_widen(&mut cx, ref_a_str, &str_or_a, alloc),
            Ok(TryWidenPlan::InjectMember { target_tag: str_tag })
        );

        // 3. Subset `?` widening tag-remap table: `A | C -> A | B | C` => `[0, 2]`.
        let ac_ty = ac.to_ty(&mut cx);
        let Ok(TryWidenPlan::RemapTags(remap)) = plan_try_widen(&mut cx, ac_ty, &abc, alloc) else {
            panic!("expected RemapTags for A | C -> A | B | C");
        };
        assert_eq!(remap.as_slice(), &[0, 2]);

        // Reordered subset `C | A` canonicalizes to `[A, C]` and produces the exact same table.
        let ca_list = cx.tys.mk_ty_list(&[c, a]);
        let ca_ty = cx.tys.union(ca_list);
        let Ok(TryWidenPlan::RemapTags(remap_ca)) = plan_try_widen(&mut cx, ca_ty, &abc, alloc) else {
            panic!("expected RemapTags for C | A -> A | B | C");
        };
        assert_eq!(remap_ca.as_slice(), &[0, 2]);

        // 4. Non-subset rejection for both single error `D` and non-subset union `A | D`.
        assert_eq!(
            plan_try_widen(&mut cx, d, &abc, alloc),
            Err(UnionError::NotSubset { missing_member: d })
        );
        let ad_ty = ad.to_ty(&mut cx);
        assert_eq!(
            plan_try_widen(&mut cx, ad_ty, &abc, alloc),
            Err(UnionError::NotSubset { missing_member: d })
        );

        // 5. Only same-mutability references to a strict superset require retagging.
        let ref_ac = cx.tys.reference(Region::STATIC, ac_ty, Mutability::Not);
        let mut_ref_ac = cx.tys.reference(Region::STATIC, ac_ty, Mutability::Mut);
        let ref_ref_ac = cx.tys.reference(Region::STATIC, ref_ac, Mutability::Not);
        let ref_abc = cx.tys.reference(Region::STATIC, abc_ty, Mutability::Not);
        let mut_ref_abc = cx.tys.reference(Region::STATIC, abc_ty, Mutability::Mut);
        let Ok(refs) = UnionTy::from_members(&mut cx, &[ref_abc, mut_ref_abc], alloc) else {
            panic!("invalid reference union fixture");
        };
        for src in [ref_ac, mut_ref_ac] {
            assert_eq!(plan_try_widen(&mut cx, src, &refs, alloc), Err(UnionError::RefCannotWiden));
        }
        let missing_member = erase_regions(&mut cx, ref_ref_ac, alloc);
        assert_eq!(
            plan_try_widen(&mut cx, ref_ref_ac, &refs, alloc),
            Err(UnionError::NotSubset { missing_member })
        );
        assert_eq!(
            plan_try_widen_union(&ac, &abc, WidenMode::ByRef(Mutability::Not), alloc),
            Err(UnionError::RefCannotWiden)
        );
    }

    #[test]
    fn check_match_exhaustiveness_reports_exhaustive_missing_witnesses_and_dead_arms() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let io_err = cx.tys.adt(Def(301), List::EMPTY);
        let parse_err = cx.tys.adt(Def(302), List::EMPTY);
        let timeout_err = cx.tys.adt(Def(303), List::EMPTY);
        let unknown_err = cx.tys.adt(Def(304), List::EMPTY);

        let Ok(u3) = UnionTy::from_members(&mut cx, &[io_err, parse_err, timeout_err], alloc) else {
            panic!("failed to construct 3-member union");
        };

        // 1. Exhaustive: all three concrete members matched explicitly (any order).
        let arms_all = [
            MatchArm::member(timeout_err),
            MatchArm::member(io_err),
            MatchArm::member(parse_err),
        ];
        assert_eq!(
            check_match_exhaustiveness(&mut cx, &u3, &arms_all, alloc),
            Ok(MatchExhaustiveness::Exhaustive)
        );

        // 2. Exhaustive: one member + unguarded catch-all residual arm.
        let arms_residual = [MatchArm::member(io_err), MatchArm::catch_all()];
        assert_eq!(
            check_match_exhaustiveness(&mut cx, &u3, &arms_residual, alloc),
            Ok(MatchExhaustiveness::Exhaustive)
        );

        // 3. Exhaustive with guarded arm followed by unguarded arm of the same member.
        let arms_guarded_ok = [
            MatchArm::guarded_member(io_err),
            MatchArm::member(io_err),
            MatchArm::member(parse_err),
            MatchArm::member(timeout_err),
        ];
        assert_eq!(
            check_match_exhaustiveness(&mut cx, &u3, &arms_guarded_ok, alloc),
            Ok(MatchExhaustiveness::Exhaustive)
        );

        // 4. Non-exhaustive: missing exact canonical witnesses `[ParseErr, TimeoutErr]`.
        let arms_missing = [MatchArm::member(io_err)];
        let Ok(MatchExhaustiveness::MissingMembers(missing)) =
            check_match_exhaustiveness(&mut cx, &u3, &arms_missing, alloc)
        else {
            panic!("expected MissingMembers");
        };
        assert_eq!(missing.as_slice(), &[parse_err, timeout_err]);

        // Guarded-only arm does NOT cover its member -> still reported in MissingMembers.
        let arms_guarded_only = [
            MatchArm::guarded_member(io_err),
            MatchArm::member(parse_err),
            MatchArm::member(timeout_err),
        ];
        let Ok(MatchExhaustiveness::MissingMembers(missing_g)) =
            check_match_exhaustiveness(&mut cx, &u3, &arms_guarded_only, alloc)
        else {
            panic!("expected MissingMembers for guarded-only IoErr arm");
        };
        assert_eq!(missing_g.as_slice(), &[io_err]);

        // 5. Dead arms: duplicate member arm & arm after catch-all report exact 0-based indices.
        let arms_dup = [
            MatchArm::member(io_err),
            MatchArm::member(parse_err),
            MatchArm::member(io_err),
            MatchArm::member(timeout_err),
        ];
        let Ok(MatchExhaustiveness::DeadArm(dead_dup)) =
            check_match_exhaustiveness(&mut cx, &u3, &arms_dup, alloc)
        else {
            panic!("expected DeadArm for duplicate IoErr arm");
        };
        assert_eq!(dead_dup.as_slice(), &[2]);

        let arms_after_catchall = [
            MatchArm::member(io_err),
            MatchArm::catch_all(),
            MatchArm::member(parse_err),
            MatchArm::catch_all(),
        ];
        let Ok(MatchExhaustiveness::DeadArm(dead_after)) =
            check_match_exhaustiveness(&mut cx, &u3, &arms_after_catchall, alloc)
        else {
            panic!("expected DeadArm for arms after catch-all");
        };
        assert_eq!(dead_after.as_slice(), &[2, 3]);

        // 6. Unknown member arm is rejected with `UnionError::UnknownMember`.
        let arms_unknown = [MatchArm::member(unknown_err)];
        assert_eq!(
            check_match_exhaustiveness(&mut cx, &u3, &arms_unknown, alloc),
            Err(UnionError::UnknownMember { key: unknown_err })
        );

        // 7. Empty union (`!`): 0 arms is exhaustive; a catch-all arm is dead.
        let empty = UnionTy::empty(alloc);
        assert_eq!(
            check_match_exhaustiveness(&mut cx, &empty, &[], alloc),
            Ok(MatchExhaustiveness::Exhaustive)
        );
        let Ok(MatchExhaustiveness::DeadArm(dead_empty)) =
            check_match_exhaustiveness(&mut cx, &empty, &[MatchArm::catch_all()], alloc)
        else {
            panic!("expected DeadArm on empty union catch-all");
        };
        assert_eq!(dead_empty.as_slice(), &[0]);
    }

    #[test]
    fn may_overlap_covers_out_ref_pat_and_fn_def_polymorphic_pairs() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        let param_t = cx.tys.param(0);
        let u32_ty = Ty::uint(UintTy::U32);
        let i32_ty = Ty::int(IntTy::I32);

        // 1. `&out T` and `&out u32` MAY overlap without `T != u32`!
        let out_t = cx.tys.out_ref(Region::STATIC, param_t);
        let out_u32 = cx.tys.out_ref(Region::STATIC, u32_ty);
        let out_i32 = cx.tys.out_ref(Region::STATIC, i32_ty);
        assert_eq!(may_overlap(&cx.tys, out_t, out_u32, &[], alloc), Ok(true));
        assert_eq!(may_overlap(&cx.tys, out_u32, out_i32, &[], alloc), Ok(false));
        assert!(matches!(
            UnionTy::from_members(&mut cx, &[out_t, out_u32], alloc),
            Err(UnionError::ParamOverlap { .. })
        ));
        let bound = DisjointBound::new(&mut cx, param_t, u32_ty, alloc);
        assert!(UnionTy::from_members_with_policy(
            &mut cx,
            &[out_t, out_u32],
            &[bound],
            DuplicatePolicy::CollapseIdentical,
            alloc,
        )
        .is_ok());

        // 2. Pattern types `T is ..` and `u32 is ..` with the same range list MAY overlap!
        let pat_t = cx.tys.pat(param_t, List::EMPTY);
        let pat_u32 = cx.tys.pat(u32_ty, List::EMPTY);
        assert_eq!(may_overlap(&cx.tys, pat_t, pat_u32, &[], alloc), Ok(true));
        assert!(matches!(
            UnionTy::from_members(&mut cx, &[pat_t, pat_u32], alloc),
            Err(UnionError::ParamOverlap { .. })
        ));

        // 3. `FnDef(f, [T])` and `FnDef(f, [u32])` MAY overlap; distinct defs do not.
        let args_t = cx.tys.mk_list(&[param_t.arg()]);
        let args_u32 = cx.tys.mk_list(&[u32_ty.arg()]);
        let fn_t = cx.tys.fn_def(Def(700), args_t);
        let fn_u32 = cx.tys.fn_def(Def(700), args_u32);
        let fn_other = cx.tys.fn_def(Def(701), args_u32);
        assert_eq!(may_overlap(&cx.tys, fn_t, fn_u32, &[], alloc), Ok(true));
        assert_eq!(may_overlap(&cx.tys, fn_t, fn_other, &[], alloc), Ok(false));
    }
}
