//! Comptime structural type resolution (`type UserPatch = Partial(User);`, blanket trait
//! associated types `impl<T: Reflect> HasPartial for T { type Patch = Partial(T); }`) and
//! `comptime for f in T::FIELDS { ... }` impl-block expansion (`blaze-typeck::rules::comptime_types`).
//!
//! Strictly gated on Blaze editions / [`Extensions`]: plain Rust crates (`edition = "2015"`..`"2024"`,
//! [`Extensions::NONE`]) never trigger comptime structural type synthesis or `comptime for`
//! expansion.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators
//! (`CapVec` + `using alloc: Alloc<'_>` + `DropWith<Alloc<'_>>`).

#![blaze::sans_io]

use core::fmt;

use blaze_air::consteval_host::{self, ConstEvalHost};
pub use blaze_air::consteval_host::{ComptimeArgVal as ComptimeTypeArg, ComptimeEvalLimits};
use blaze_air::comptime_type::{
    ComptimeTypeDef, ComptimeTypeKey, ComptimeTypeTable, SynthEnumDef, SynthField, SynthRepr,
    SynthStructDef, SynthTypeError, SynthTypeId, SynthVariant, SynthVariantFields, SynthVisibility,
};
use blaze_ids::{ContentId, Hasher};
use blaze_comptime::{
    AssocItemTemplate, ComptimeType, ComptimeTypeArena, EnumRepr, ExpandedAssocList, ImplForError,
    StructRepr, SynthesizedEnumKey, SynthesizedStructKey, TextSpan, TypeKey, TypeSynthesisError,
    expand_impl_for_into, recompute_expansion_digest, synthesize_archived, synthesize_borrowed,
    synthesize_borrowed_except, synthesize_diff, synthesize_key_of, synthesize_mapped_fields,
    synthesize_omit, synthesize_partial, synthesize_pick, synthesize_required,
    synthesize_soa_columns, validate_lifetime,
};
use blaze_own::cap::{BTreeMap, BTreeSet, Box as CapBox, BrandedVecIdx, Vec as CapVec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, TextHead};
use blaze_zir::{
    ItemIdx, ItemKind, ZirSlab, ZirView, expand_impl_for_to_slab, extract_comptime_for_blocks,
    extract_comptime_for_template_items, extract_comptime_type_alias, extract_explicit_impl_items,
    extract_impl_receiver_name, synthesize_struct_slab,
};
use edition::{Edition as SyntaxEdition, Extensions};

use crate::ids::{ItemKey, Name};
use blaze_ty::{ComptimeArg, LinearConstError, LinearConstExpr, Ty, TyCx};

/// The spelling belongs to the declaration only. Evaluated values are keyed by
/// their complete type and payload, including for user-defined pure types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComptimeParam {
    Type,
    Const(Ty),
    Comptime(Ty),
}

impl ComptimeParam {
    /// Accept only evaluated arguments. The evaluator checks purity before
    /// supplying a value. An unresolved parameter is never a zero-valued const.
    pub fn check(self, edition: edition::PackageEdition, arg: ComptimeArg) -> Option<ComptimeArg> {
        if !edition.unifies_const_comptime_params() {
            return None;
        }
        match (self, arg) {
            (Self::Type, ComptimeArg::Type(_)) => Some(arg),
            (Self::Const(expected) | Self::Comptime(expected), ComptimeArg::Value(value)) => {
                (expected == value.ty).then_some(arg)
            }
            (Self::Type, ComptimeArg::Value(_))
            | (Self::Const(_) | Self::Comptime(_), ComptimeArg::Type(_)) => None,
        }
    }
}

const USIZE: Ty = Ty::uint(blaze_ty::UintTy::Usize);

fn linear_error(err: LinearConstError) -> crate::CheckError {
    match err {
        LinearConstError::Alloc(why) => crate::error::table_alloc(why),
        LinearConstError::Overflow => crate::CheckError::Limit(crate::Limit::Table),
    }
}

/// Read an already type-checked usize sum. Resolve paths by parameter identity
/// in the owner's scope, never by spelling. Only reassociate addition, since
/// cancelling subtraction could hide an intermediate underflow.
pub fn normalize_array_len_expr<'a>(
    body: &crate::BodyView<'_>,
    root: crate::ExprId,
    param: impl Fn(crate::ExprId) -> Option<u32>,
    alloc: Alloc<'a>,
) -> Result<Option<LinearConstExpr<'a>>, crate::CheckError> {
    use crate::{BinOp, CheckError, Expr, Limit, Lit, error::table_alloc};
    if !body.package_edition().unifies_const_comptime_params() {
        return Ok(None);
    }
    let mut pending = blaze_own::Vec::new_in(alloc);
    pending.try_push(root).map_err(|e| table_alloc(e.why))?;
    let mut steps = body.exprs.len().saturating_mul(2);
    let mut sums = blaze_own::Vec::new_in(alloc);
    let mut count = 0usize;
    while let Some(id) = pending.pop() {
        steps = steps.checked_sub(1).ok_or(CheckError::Limit(Limit::Table))?;
        let expr = body.expr(id)?;
        let mut term = if let Expr::Paren(inner) = expr {
            pending.try_push(inner).map_err(|e| table_alloc(e.why))?;
            continue;
        } else if let Expr::Binary { op: BinOp::Add, lhs, rhs } = expr {
            pending.try_push(rhs).map_err(|e| table_alloc(e.why))?;
            pending.try_push(lhs).map_err(|e| table_alloc(e.why))?;
            continue;
        } else if let Expr::Lit(Lit::Int(_)) = expr {
            let Some(bits) = body.call_arg_int(id) else { return Ok(None) };
            let Ok(value) = i128::try_from(bits) else { return Ok(None) };
            LinearConstExpr::constant(value, alloc)
        } else if let Expr::Path(_) = expr {
            let Some(index) = param(id) else { return Ok(None) };
            LinearConstExpr::param(index, alloc).map_err(linear_error)?
        } else {
            return Ok(None);
        };
        // Pair equal-sized runs so long sums merge in O(n log n).
        count = count.checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
        for _ in 0..count.trailing_zeros() {
            let prev = sums.pop().ok_or(CheckError::Limit(Limit::Table))?;
            term = term.add(&prev).map_err(linear_error)?;
        }
        sums.try_push(term).map_err(|e| table_alloc(e.why))?;
    }
    let Some(mut sum) = sums.pop() else { return Ok(None) };
    while let Some(prev) = sums.pop() {
        sum = sum.add(&prev).map_err(linear_error)?;
    }
    Ok(Some(sum))
}

/// Intern a normalized sum using the caller's arithmetic definition. Its
/// operands are the offset followed by (coefficient, parameter) pairs. Supply
/// evaluated arguments by generic index to fold a partial or full substitution.
pub fn instantiate_array_ty(
    cx: &mut TyCx<'_>,
    element: Ty,
    sum_def: blaze_ty::Def,
    length: &LinearConstExpr<'_>,
    target: blaze_ty::TargetLayout,
    argument: impl Fn(u32) -> Option<ComptimeArg>,
) -> Result<Option<Ty>, LinearConstError> {
    let mut offset = length.offset();
    let mut operands = blaze_own::Vec::new_in(cx.tys.allocator());
    if offset < 0 {
        return Ok(None);
    }
    for term in length.terms() {
        if term.coeff <= 0 {
            return Ok(None);
        }
        if let Some(arg) = argument(term.param) {
            let ComptimeArg::Value(value) = arg else { return Ok(None) };
            if value.ty != USIZE {
                return Ok(None);
            }
            let value = i128::try_from(value.bits).map_err(|_| LinearConstError::Overflow)?;
            let add = value.checked_mul(term.coeff).ok_or(LinearConstError::Overflow)?;
            offset = offset.checked_add(add).ok_or(LinearConstError::Overflow)?;
        } else {
            let coeff = u128::try_from(term.coeff).map_err(|_| LinearConstError::Overflow)?;
            if coeff > target.uint_ty_max(blaze_ty::UintTy::Usize) {
                return Err(LinearConstError::Overflow);
            }
            let c = cx.tys.const_value(USIZE, coeff);
            let p = cx.tys.const_param(term.param);
            operands.try_push(c.arg()).map_err(|e| LinearConstError::Alloc(e.why))?;
            operands.try_push(p.arg()).map_err(|e| LinearConstError::Alloc(e.why))?;
        }
    }
    if !target.domain_fits_uint(offset, offset, blaze_ty::UintTy::Usize) {
        return Err(LinearConstError::Overflow);
    }
    let offset = u128::try_from(offset).map_err(|_| LinearConstError::Overflow)?;
    let value = cx.tys.const_value(USIZE, offset);
    if operands.is_empty() {
        return Ok(Some(cx.tys.array(element, value)));
    }
    if let [coeff, param] = operands.as_slice() {
        if offset == 0 && *coeff == cx.tys.const_value(USIZE, 1).arg() {
            let Some(len) = param.konst() else { return Ok(None) };
            return Ok(Some(cx.tys.array(element, len)));
        }
    }
    operands.try_push(value.arg()).map_err(|e| LinearConstError::Alloc(e.why))?;
    operands.as_mut_slice().rotate_right(1);
    let args = cx.tys.mk_list(&operands);
    let len = cx.tys.const_unevaluated(sum_def, args);
    Ok(Some(cx.tys.array(element, len)))
}

/// Maximum nesting depth for recursive comptime type expressions such as
/// `Required<Partial<Omit<User, "password">>>` (Rule 18).
pub const MAX_TYPE_EXPR_DEPTH: usize = 16;

/// Returns `true` iff comptime structural types and `comptime for` in `impl` blocks are enabled
/// for this crate's [`Extensions`]. Plain Rust (`Extensions::NONE`) is always `false`.
#[inline]
pub const fn comptime_types_enabled(ext: Extensions) -> bool {
    ext.bits() == Extensions::ALL_BLAZE.bits()
}

/// Rust syntax editions carry the package's Blaze defaults in the extension set.
/// Individual unrelated syntax extensions do not opt into type synthesis.
pub const fn comptime_types_enabled_for(edition: SyntaxEdition, ext: Extensions) -> bool {
    edition.enables_comptime_type_fns() || comptime_types_enabled(ext)
}

/// Canonical argument encoding for the built-in unary type constructors and
/// their optional ordered string arguments. Each string is length framed.
pub fn comptime_args_digest(target: TypeKey, keys: &[&str]) -> [u8; 32] {
    let mut hash = Hasher::new("blaze.comptime.type_args.v1");
    hash.update(target.as_bytes());
    for key in keys {
        hash.part(key.as_bytes());
    }
    hash.finish().0
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ComptimeEvalFailure {
    Synthesis(TypeSynthesisError),
    Cycle { function: TypeKey, args_digest: [u8; 32] },
    UnknownFunction(TypeKey),
    IntOverflow,
    Alloc,
    FuelExhausted,
    DepthExceeded { max_depth: usize },
    MissingArgument { index: usize },
    ExpectedType { index: usize },
    ExpectedBool { index: usize },
    ExpectedString { index: usize },
    ExpectedInteger { index: usize },
    TypeMismatch { expected: &'static str },
    UnsupportedEnumPayload,
    InvalidDiscriminant { index: usize, value: i128 },
    InvalidNonArgDiscriminant { value: i128 },
}

impl From<TypeSynthesisError> for ComptimeEvalFailure {
    fn from(error: TypeSynthesisError) -> Self {
        Self::Synthesis(error)
    }
}

/// Implement in the evaluator crate, where the lowered body is available.
/// Evaluate against this arena on every call, including cache hits. Never
/// return a handle from a private evaluator arena. Charge the full argument
/// and expression budget in the evaluator.
pub trait ComptimeTypeEvaluatorHook {
    fn eval_type_fn(
        &mut self,
        arena: &mut ComptimeTypeArena,
        function: TypeKey,
        args: &[ComptimeTypeArg<'_>],
        limits: ComptimeEvalLimits,
        alloc: Alloc<'_>,
    ) -> Result<ComptimeType, ComptimeEvalFailure>;
}

/// Executes borrowed AIR bodies directly in the resolver's type arena.
pub struct AirComptimeEvaluatorHook<'h, H: ConstEvalHost> {
    pub host: &'h mut H,
}

impl<H: ConstEvalHost> ComptimeTypeEvaluatorHook for AirComptimeEvaluatorHook<'_, H> {
    fn eval_type_fn(
        &mut self,
        arena: &mut ComptimeTypeArena,
        function: TypeKey,
        args: &[ComptimeTypeArg<'_>],
        limits: ComptimeEvalLimits,
        alloc: Alloc<'_>,
    ) -> Result<ComptimeType, ComptimeEvalFailure> {
        use consteval_host::ComptimeEvalError as Error;
        use ComptimeEvalFailure as Failure;
        // AIR charges expression visits, including arguments of nested calls.
        // Charge the already evaluated outer arguments once at this boundary.
        let limits = ComptimeEvalLimits {
            fuel: limits.fuel.checked_sub(args.len()).ok_or(Failure::FuelExhausted)?,
            max_depth: limits.max_depth.min(blaze_comptime::MAX_CYCLE_DEPTH),
        };
        with alloc = alloc {
            consteval_host::eval_comptime_type_only(self.host, arena, function, args, limits)
        }.map_err(|error| match error {
            Error::Cycle { function, args_digest } => Failure::Cycle { function, args_digest },
            Error::UnknownFunction(key) => Failure::UnknownFunction(key),
            Error::IntOverflow => Failure::IntOverflow,
            Error::Alloc => Failure::Alloc,
            Error::Synthesis(error) => Failure::Synthesis(error),
            Error::FuelExhausted => Failure::FuelExhausted,
            Error::DepthExceeded => Failure::DepthExceeded { max_depth: limits.max_depth },
            Error::ArgOutOfBounds { index, .. } => Failure::MissingArgument { index },
            Error::TypeMismatch { expected, arg_index: Some(index) } => match expected {
                "bool" => Failure::ExpectedBool { index },
                "integer" => Failure::ExpectedInteger { index },
                "string" | "caller-backed string" => Failure::ExpectedString { index },
                "type" => Failure::ExpectedType { index },
                other => Failure::TypeMismatch { expected: other },
            },
            Error::TypeMismatch { expected, arg_index: None } => Failure::TypeMismatch { expected },
            Error::UnsupportedEnumPayload => Failure::UnsupportedEnumPayload,
            Error::InvalidDiscriminant { arg_index: Some(index), value } =>
                Failure::InvalidDiscriminant { index, value },
            Error::InvalidDiscriminant { arg_index: None, value } =>
                Failure::InvalidNonArgDiscriminant { value },
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub enum ComptimeTypeEvalOutcome<'a> {
    Arena(ComptimeType),
    Definition(ComptimeTypeDef<'a>),
}

/// A world publishes the portable alias and the exact AIR invocation together.
/// The read recorder rechecks the edition and table membership on replay.
#[derive(Clone, Copy)]
pub struct ComptimeAlias<'a> {
    pub table: &'a ComptimeTypeTable,
    pub key: ComptimeTypeKey,
    pub edition: SyntaxEdition,
    pub extensions: Extensions,
    pub definition: crate::AliasDef<'a>,
}

impl ComptimeAlias<'_> {
    pub(crate) fn digest(self) -> Option<ContentId> {
        if !comptime_types_enabled_for(self.edition, self.extensions) {
            return None;
        }
        self.table.digest(self.table.lookup(self.key)?)
    }
}

/// Match blaze-consteval's eval_type_fn instance key, including the function
/// prefix. The outer AIR key always names the original function, even when a
/// nested transform produced the returned arena entry.
pub fn comptime_call_key(
    arena: &ComptimeTypeArena,
    function: TypeKey,
    args: &[ComptimeTypeArg<'_>],
) -> Result<ComptimeTypeKey, ComptimeEvalFailure> {
    // Reject stale handles before producing a portable key.
    for (index, &arg) in args.iter().enumerate() {
        if let ComptimeTypeArg::Type(handle) = arg {
            let _key = arena.key_of(handle)
                .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: index, handle })?;
        }
    }
    Ok(consteval_host::comptime_invocation_key(function, arena, args))
}

/// Strategy backing a registered `comptime fn(T: Type) -> Type` struct constructor.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ComptimeStructTransform {
    /// Built-in `Partial(T)` / `Partial<T>`: wraps every field of `T` in `Option<F>`.
    Partial,
    /// Built-in `Required(T)` / `Required<T>`: unwraps `Option<F>` fields back to `F`.
    Required,
    /// Built-in `Diff(T)` / `Diff<T>`: wraps every field of `T` in `Option<F>` under `Diff`'s key.
    Diff,
    /// Built-in `SoaColumns(T)` / `SoaColumns<T>`: wraps every field of `T` in `Vec<F>`.
    SoaColumns,
    /// Built-in `Archived(T)` / `Archived<T>`: rewrites fields to zero-copy wire types (`RelStr`,
    /// `RelSlice`, `RelPtr`, `Le*`) and pins `#[repr(wire)]`.
    Archived,
    /// User-defined `comptime fn` applying generic wrapper `Wrap<f.ty>` with explicit [`StructRepr`].
    WrapGeneric {
        fn_key: TypeKey,
        repr: StructRepr,
        ctor_key: TypeKey,
        ctor_name: TextHead<64>,
    },
}

/// The built-in lowering of a registered field-wise generic wrapper.
struct MappedFields {
    repr: StructRepr,
    ctor_key: TypeKey,
    ctor_name: TextHead<64>,
}

impl MappedFields {
    fn new(repr: StructRepr, ctor_key: TypeKey, ctor_name: TextHead<64>) -> Result<Self, ComptimeTypeError> {
        if ctor_name.is_cut() {
            return Err(ComptimeTypeError::InvalidTypeExpr { expr: ctor_name });
        }
        Ok(Self { repr, ctor_key, ctor_name })
    }
}

impl ComptimeTypeEvaluatorHook for MappedFields {
    fn eval_type_fn(
        &mut self,
        arena: &mut ComptimeTypeArena,
        function: TypeKey,
        args: &[ComptimeTypeArg<'_>],
        limits: ComptimeEvalLimits,
        alloc: Alloc<'_>,
    ) -> Result<ComptimeType, ComptimeEvalFailure> {
        let [ComptimeTypeArg::Type(target)] = args else {
            return Err(ComptimeEvalFailure::ExpectedType { index: 0 });
        };
        if limits.max_depth == 0 {
            return Err(ComptimeEvalFailure::DepthExceeded { max_depth: 0 });
        }
        let remaining = limits.fuel.checked_sub(2).ok_or(ComptimeEvalFailure::FuelExhausted)?;
        let fields = arena.fields_of(*target).ok_or(TypeSynthesisError::NotAStruct { ty: *target })?;
        if remaining < fields.len() {
            return Err(ComptimeEvalFailure::FuelExhausted);
        }
        with alloc = alloc {
            Ok(synthesize_mapped_fields(arena, function, *target, self.repr, |a, fty, al| {
                with alloc = al { a.generic_app(self.ctor_key, self.ctor_name.kept(), &[fty]) }
            })?)
        }
    }
}

/// One registered `comptime fn(T: Type) -> Type` entry in [`ComptimeTypeResolver`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegisteredComptimeFn {
    pub name: TextHead<64>,
    pub transform: ComptimeStructTransform,
}

/// Blanket trait associated type `impl<T: Reflect> Trait for T { type Assoc = Fn(T); }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlanketAssocType {
    pub trait_key: ItemKey,
    pub assoc_name: Name,
    pub fn_name: TextHead<64>,
    pub requires_reflect: bool,
}

/// Typed diagnostic emitted when resolving a comptime structural type or `comptime for` block fails.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ComptimeTypeError {
    Evaluation(ComptimeEvalFailure),
    AliasCycle { name: TextHead<64> },
    /// Feature requires a Blaze edition (`blaze-2026.11` / `blaze-2027`) or Blaze extensions.
    RequiresBlazeEdition,
    /// Item is not a comptime structural type alias (`type Alias = ComptimeFn(Arg);`).
    NotAComptimeTypeAlias { item: ItemIdx },
    /// Referenced `comptime fn` is not registered.
    UnknownComptimeFn { name: TextHead<64> },
    /// Blanket associated type `(trait_key, assoc_name)` is not registered.
    UnknownBlanketAssocType { trait_key: ItemKey, assoc_name: Name },
    /// Target type does not implement `Reflect` (no reflected `T::FIELDS` metadata).
    TargetNotReflectable { target_name: TextHead<64> },
    /// `comptime for` iterable expression did not name `<Target>::FIELDS`.
    UnsupportedIterable { iter_text: TextHead<64> },
    /// `impl` block contained no `comptime for` block.
    NoComptimeForBlock { impl_item: ItemIdx },
    /// Underlying structural type synthesis failure (duplicate field, bad ident, cycle, ...).
    Synthesis(TypeSynthesisError),
    /// Underlying `comptime for` expansion failure (bad ident, method collision, ...).
    ImplFor(ImplForError),
    /// Comptime type expression syntax was malformed (e.g. unquoted key or mismatched delimiters).
    InvalidTypeExpr { expr: TextHead<64> },
    /// Type expression evaluated to a non-struct (`KeyOf` enum or `FieldType`) where a struct was required.
    ExpectedStructResult { expr: TextHead<64> },
    /// Direct ZIR slab registration failed.
    ZirRegistrationFailed,
    ZirItemIndex(blaze_own::blaze_int::Narrowed),
    ZirLowering { operation: &'static str, reason: TextHead<96> },
    /// Invalid descriptor, inconsistent call identity, or refused storage.
    Air(SynthTypeError),
    NotSynthesized { ty: ComptimeType },
    AliasTooLong { stored: usize, additional: usize },
    InvalidUtf8 { expr: TextHead<64>, valid_up_to: usize, error_len: Option<usize> },
    /// Explicit allocator refused growth.
    AllocFailed,
}

impl From<SynthTypeError> for ComptimeTypeError {
    fn from(error: SynthTypeError) -> Self {
        Self::Air(error)
    }
}

impl From<blaze_own::AllocFailure> for ComptimeTypeError {
    fn from(error: blaze_own::AllocFailure) -> Self {
        Self::Air(error.into())
    }
}

impl From<TypeSynthesisError> for ComptimeTypeError {
    #[inline]
    fn from(err: TypeSynthesisError) -> Self {
        Self::Synthesis(err)
    }
}

impl From<ImplForError> for ComptimeTypeError {
    #[inline]
    fn from(err: ImplForError) -> Self {
        Self::ImplFor(err)
    }
}

impl fmt::Display for ComptimeTypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::AliasCycle { name } => write!(f, "cyclic comptime type alias `{}`", name.kept()),
            Self::Evaluation(error) => write!(f, "comptime type evaluation failed: {error:?}"),
            Self::RequiresBlazeEdition => f.write_str(
                "comptime structural types and `comptime for` in `impl` blocks require a Blaze edition",
            ),
            Self::NotAComptimeTypeAlias { item } => {
                write!(f, "ZIR item {} is not a comptime structural type alias", item.0)
            }
            Self::UnknownComptimeFn { name } => {
                write!(f, "unknown comptime type constructor `{}`", name.kept())
            }
            Self::UnknownBlanketAssocType { trait_key, assoc_name } => write!(
                f,
                "no blanket comptime associated type registered for trait {:?}, assoc {:?}",
                trait_key, assoc_name
            ),
            Self::TargetNotReflectable { target_name } => write!(
                f,
                "type `{}` does not satisfy `Reflect` (no reflected `::FIELDS` metadata)",
                target_name.kept()
            ),
            Self::UnsupportedIterable { iter_text } => write!(
                f,
                "`comptime for` iterable `{}` must be `<Type>::FIELDS`",
                iter_text.kept()
            ),
            Self::NoComptimeForBlock { impl_item } => {
                write!(f, "impl item {} contains no `comptime for` block", impl_item.0)
            }
            Self::Synthesis(err) => write!(f, "{err}"),
            Self::ImplFor(err) => write!(f, "{err}"),
            Self::InvalidTypeExpr { expr } => {
                write!(f, "invalid comptime type expression `{}`", expr.kept())
            }
            Self::ExpectedStructResult { expr } => {
                write!(f, "comptime type expression `{}` does not evaluate to a struct", expr.kept())
            }
            Self::ZirLowering { operation, reason } => write!(f, "{operation} failed: {}", reason.kept()),
            Self::ZirRegistrationFailed => {
                f.write_str("failed to register comptime-synthesized item directly into ZIR")
            }
            Self::ZirItemIndex(cause) => write!(f, "invalid ZIR item index: {cause}"),
            Self::Air(reason) => write!(f, "comptime type resolution failed: {reason:?}"),
            Self::NotSynthesized { ty } => write!(f, "{ty:?} has no synthesized definition"),
            Self::AliasTooLong { stored, additional } => {
                write!(f, "alias storage exceeds u32 ({stored} + {additional} bytes)")
            }
            Self::InvalidUtf8 { expr, valid_up_to, error_len } => {
                write!(f, "invalid UTF-8 in `{}` at {valid_up_to} (length {error_len:?})", expr.kept())
            }
            Self::AllocFailed => {
                f.write_str("allocator refused growth during comptime type resolution")
            }
        }
    }
}

/// Result of resolving a comptime structural type alias or blanket trait associated type directly
/// into a first-class [`ZirSlab`] and deterministic [`ItemKey`].
pub struct ResolvedComptimeStruct {
    /// Deterministic `blaze-typeck` [`ItemKey`] derived from [`SynthesizedStructKey`].
    pub item_key: ItemKey,
    /// Deterministic content-addressed [`SynthesizedStructKey`].
    pub struct_key: SynthesizedStructKey,
    /// Interned comptime type handle inside [`ComptimeTypeResolver::arena`].
    pub ty: ComptimeType,
    /// Number of synthesized struct fields.
    pub field_count: usize,
    /// `true` iff this evaluation hit the content-addressed cache in [`ComptimeTypeArena`].
    pub cache_hit: bool,
    /// Validated first-class [`ZirSlab`] holding the synthesized `ItemKind::Struct` and fields.
    pub slab: ZirSlab,
}

impl fmt::Debug for ResolvedComptimeStruct {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResolvedComptimeStruct")
            .field("item_key", &self.item_key)
            .field("struct_key", &self.struct_key)
            .field("ty", &self.ty)
            .field("field_count", &self.field_count)
            .field("cache_hit", &self.cache_hit)
            .finish()
    }
}

impl DropWith<Alloc<'_>> for ResolvedComptimeStruct {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slab.drop_with(alloc);
    }
}

/// Result of evaluating `KeyOf<T>` in type position: a compact 1-byte `#[repr(u8)]` synthesized
/// enum carrying compile-time field metadata (`field_name`, `field_index`, `field_ty_id`, `byte_offset`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ResolvedComptimeEnum {
    /// Deterministic `blaze-typeck` [`ItemKey`] derived from [`SynthesizedEnumKey`].
    pub item_key: ItemKey,
    /// Deterministic content-addressed [`SynthesizedEnumKey`].
    pub enum_key: SynthesizedEnumKey,
    /// Interned comptime type handle inside [`ComptimeTypeResolver::arena`].
    pub ty: ComptimeType,
    /// Number of synthesized unit variants (one per field of `T`).
    pub variant_count: usize,
    /// Enum discriminant representation (`EnumRepr::U8` for `KeyOf<T>`).
    pub repr: EnumRepr,
    /// `true` iff this evaluation hit the content-addressed cache in [`ComptimeTypeArena`].
    pub cache_hit: bool,
}

/// Result of evaluating `FieldType<T, "k">` / `T["k"]` indexed access in type position.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ResolvedFieldType {
    /// Resolved field [`ComptimeType`] handle inside [`ComptimeTypeResolver::arena`].
    pub ty: ComptimeType,
    /// Deterministic [`TypeKey`] of the resolved field type.
    pub ty_key: TypeKey,
    /// Target struct handle that was indexed.
    pub target: ComptimeType,
    /// Field key name that was indexed.
    pub field_name: TextHead<64>,
}

/// Unified outcome of evaluating any comptime type expression in type position
/// (`Partial<T>`, `Required<T>`, `Pick<T, ...>`, `Omit<T, ...>`, `KeyOf<T>`,
/// `FieldType<T, "k">` / `T["k"]`, `Diff<T>`, `SoaColumns<T>`).
///
/// The `Struct` variant boxes [`ResolvedComptimeStruct`] (which owns a multi-column [`ZirSlab`])
/// in a zero-stored-allocator [`CapBox`] so `ResolvedComptimeType` stays compact and avoids
/// `clippy::large_enum_variant`.
pub enum ResolvedComptimeType {
    Struct(CapBox<ResolvedComptimeStruct>),
    KeyOfEnum(ResolvedComptimeEnum),
    FieldType(ResolvedFieldType),
}

impl ResolvedComptimeType {
    fn from_struct(value: ResolvedComptimeStruct) -> Result<Self, ComptimeTypeError> using alloc: Alloc<'_> {
        let boxed = CapBox::try_new(value).map_err(|r| {
            r.value.drop_with(alloc);
            ComptimeTypeError::from(r.why)
        })?;
        Ok(Self::Struct(boxed))
    }
}

#[derive(Debug)]
#[blaze::linear]
pub struct ResolvedNominalComptimeType {
    pub synth_id: SynthTypeId,
    pub digest: ContentId,
    pub cache_hit: bool,
    pub resolved: ResolvedComptimeType,
}

impl ResolvedNominalComptimeType {
    fn into_resolved(#[blaze::consumes] self) -> ResolvedComptimeType {
        let Self { synth_id: _, digest: _, cache_hit: _, resolved } = self;
        resolved
    }
}

impl DropWith<Alloc<'_>> for ResolvedNominalComptimeType {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.resolved.drop_with(alloc);
    }
}

/// Only synthesized definitions need an AIR table entry and owned lowering.
#[derive(Debug)]
#[blaze::linear]
pub enum ComptimeTypeEvalResult {
    Nominal(ResolvedNominalComptimeType),
    Direct(ComptimeType),
}

impl DropWith<Alloc<'_>> for ComptimeTypeEvalResult {
    fn drop_with(self, alloc: Alloc<'_>) {
        if let Self::Nominal(result) = self {
            result.drop_with(alloc);
        }
    }
}

impl fmt::Debug for ResolvedComptimeType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Struct(s) => f.debug_tuple("Struct").field(&**s).finish(),
            Self::KeyOfEnum(en) => f.debug_tuple("KeyOfEnum").field(en).finish(),
            Self::FieldType(ft) => f.debug_tuple("FieldType").field(ft).finish(),
        }
    }
}

impl DropWith<Alloc<'_>> for ResolvedComptimeType {
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::Struct(s) => {
                // The public result escapes the parser scope. Both the box and the
                // ZIR slab require the caller's original allocation grant.
                let value = with alloc = alloc { s.into_inner() };
                value.drop_with(alloc);
            }
            Self::KeyOfEnum(_) | Self::FieldType(_) => {}
        }
    }
}

/// Result of expanding all `comptime for f in T::FIELDS { ... }` blocks inside an `impl` directly
/// into a validated [`ZirSlab`].
pub struct ResolvedImplFor {
    pub impl_item: ItemIdx,
    pub expanded_count: usize,
    pub digest: [u8; 32],
    pub slab: ZirSlab,
}

impl fmt::Debug for ResolvedImplFor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResolvedImplFor")
            .field("impl_item", &self.impl_item)
            .field("expanded_count", &self.expanded_count)
            .field("digest_prefix", &self.digest.get(..4).ok_or(fmt::Error)?)
            .finish()
    }
}

impl DropWith<Alloc<'_>> for ResolvedImplFor {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slab.drop_with(alloc);
    }
}

/// Explicit bindings outlive ZIR views. A declaration only shadows them in
/// its own parent namespace and revision.
#[derive(Clone, Copy, PartialEq, Eq)]
struct AliasRevision {
    key: ContentId,
    parent: u32,
}

#[derive(Clone, Copy)]
struct AliasBinding {
    name: TextSpan,
    registered: Option<ComptimeType>,
    declared: Option<(AliasRevision, ComptimeType)>,
}

impl AliasBinding {
    fn bind(&mut self, revision: Option<AliasRevision>, ty: ComptimeType) {
        if let Some(revision) = revision {
            self.declared = Some((revision, ty));
        } else {
            self.registered = Some(ty);
            self.declared = None;
        }
    }
}

/// Prepare once when resolving several roots from an immutable expansion.
/// A resolver may outlive the source, so a slice address cannot identify a revision.
#[derive(Clone, Copy)]
pub struct ComptimeAliasView<'a> {
    view: ZirView<'a>,
    key: ContentId,
}

impl<'a> ComptimeAliasView<'a> {
    /// Capture the directory revision once, including fileless ZIR item fingerprints.
    pub fn new(view: ZirView<'a>) -> Result<Self, ComptimeTypeError> {
        if !comptime_types_enabled_for(view.edition, view.extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let mut hash = Hasher::new("blaze.typeck.alias_siblings.v3");
        if let (Some(file), Some(surface)) = (view.file_items(), view.outline().surface()) {
            hash.part(b"file").id(&file.file()).id(&surface).part(&view.item_kind.len().to_le_bytes());
        } else {
            // ZIR already fingerprinted both halves of each declaration during lowering.
            hash.part(b"directory").part(view.item_kind);
            for (i, &kind) in view.item_kind.iter().enumerate() {
                if ItemKind::from_byte(kind) == Some(ItemKind::Type) {
                    let parent = view.item_parent.get(i).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
                    let sig = view.item_sig_hash.get(i).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
                    let body = view.item_body_hash.get(i).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
                    hash.part(&parent.to_le_bytes()).part(view.item_name_text(i).as_bytes()).part(sig).part(body);
                }
            }
        }
        Ok(Self { view, key: hash.finish() })
    }

    /// Resolve any comptime type expression using this view's sibling index.
    pub fn resolve_type_expr_alias(
        self,
        resolver: &mut ComptimeTypeResolver,
        alias_item: ItemIdx,
    ) -> Result<ResolvedComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        let view = self.view;
        let (alias_name, rhs, revision) = resolver.resolve_alias_chain(self, alias_item, false)?;
        BrandedAlloc::scope(alloc, |cx| {
            resolver.eval_type_expr_inner(cx, alias_name, rhs, view.edition, view.extensions, true, Some(revision))
        })
    }

    /// Resolve a struct-producing alias using this view's sibling index.
    pub fn resolve_type_alias(
        self,
        resolver: &mut ComptimeTypeResolver,
        alias_item: ItemIdx,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        let view = self.view;
        let (alias_name, rhs, revision) = resolver.resolve_alias_chain(self, alias_item, true)?;
        match BrandedAlloc::scope(alloc, |cx| {
            resolver.eval_type_expr_inner(cx, alias_name, rhs, view.edition, view.extensions, false, Some(revision))
        })? {
            ResolvedComptimeType::Struct(boxed) => Ok(boxed.into_inner()),
            ResolvedComptimeType::KeyOfEnum(_) | ResolvedComptimeType::FieldType(_) => {
                Err(ComptimeTypeError::ExpectedStructResult { expr: TextHead::of(rhs) })
            }
        }
    }
}

/// Store only stable name hashes and item indices across alias walks.
struct SiblingIndex {
    key: Option<ContentId>,
    map: BTreeMap<(u32, Name), ItemIdx>,
}

impl SiblingIndex {
    fn empty() -> Self {
        Self { key: None, map: BTreeMap::new() }
    }

    fn new(view: ZirView<'_>, key: ContentId) -> Result<Self, ComptimeTypeError> using alloc: Alloc<'_> {
        let mut map = LinearGuard::new(BTreeMap::new(), |map| map.drop_with(alloc));
        for (i, &kind) in view.item_kind.iter().enumerate() {
            if ItemKind::from_byte(kind) == Some(ItemKind::Type) {
                let parent = *view.item_parent.get(i).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
                let key = (parent, Name::of(view.item_name_text(i)));
                // Preserve the first declaration in each parent namespace.
                if !map.contains_key(&key) {
                    let index = blaze_own::blaze_int::len32(i).map_err(ComptimeTypeError::ZirItemIndex)?;
                    let _ = map.try_insert(key, ItemIdx(index)).map_err(|e| e.why)?;
                }
            }
        }
        Ok(Self { key: Some(key), map: LinearGuard::dismiss(map) })
    }

    fn lookup(&self, view: ZirView<'_>, parent: u32, target: &str) -> Option<ItemIdx> {
        let &item = self.map.get(&(parent, Name::of(target)))?;
        if view.item_name_text(crate::u32_to_usize(item.0)) == target {
            return Some(item);
        }
        // A name hash collision must still select the first exact sibling.
        let index = view.item_kind.iter().enumerate().position(|(i, &kind)| {
            ItemKind::from_byte(kind) == Some(ItemKind::Type)
                && view.item_parent.get(i) == Some(&parent)
                && view.item_name_text(i) == target
        })?;
        let Ok(index) = u32::try_from(index) else { return None };
        Some(ItemIdx(index))
    }
}

impl DropWith<Alloc<'_>> for SiblingIndex {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.map.drop_with(alloc);
    }
}

/// Type-checker resolver bridging [`ComptimeTypeArena`], registered `comptime fn(T: Type) -> Type`
/// transforms, blanket `impl<T: Reflect> Trait for T { type Assoc = Fn(T); }` templates, and
/// direct [`ZirSlab`] registration.
pub struct ComptimeTypeResolver {
    pub arena: ComptimeTypeArena,
    nominal: ComptimeTypeTable,
    // AIR validates layouts. Arena results also carry an identity, even for equal layouts.
    result_keys: BTreeMap<ComptimeTypeKey, TypeKey>,
    fns: CapVec<RegisteredComptimeFn>,
    blanket_assocs: CapVec<BlanketAssocType>,
    alias_names: CapVec<u8>,
    resolved_aliases: CapVec<AliasBinding>,
    revision: Option<AliasRevision>,
    siblings: SiblingIndex,
}

impl ComptimeTypeResolver {
    /// Creates an empty resolver with built-in `Partial`, `Required`, `Diff`, and `SoaColumns`
    /// constructors pre-registered (alongside built-in `KeyOf`, `FieldType`, `Pick`, `Omit`, and
    /// `T["key"]` indexed access in [`Self::eval_type_expr`]).
    pub fn with_builtins() -> Result<Self, ComptimeTypeError> using alloc: Alloc<'_> {
        let mut resolver = LinearGuard::new(
            Self {
                arena: ComptimeTypeArena::new(),
                nominal: ComptimeTypeTable::new(),
                result_keys: BTreeMap::new(),
                fns: CapVec::new(),
                blanket_assocs: CapVec::new(),
                alias_names: CapVec::new(),
                resolved_aliases: CapVec::new(),
                revision: None,
                siblings: SiblingIndex::empty(),
            },
            move |r: Self| r.drop_with(alloc),
        );
        resolver.register_fn("Partial", ComptimeStructTransform::Partial)?;
        resolver.register_fn("Required", ComptimeStructTransform::Required)?;
        resolver.register_fn("Diff", ComptimeStructTransform::Diff)?;
        resolver.register_fn("SoaColumns", ComptimeStructTransform::SoaColumns)?;
        resolver.register_fn("Archived", ComptimeStructTransform::Archived)?;
        Ok(LinearGuard::dismiss(resolver))
    }

    /// Published call identities. The arena retains the reflection metadata.
    pub fn nominal_types(&self) -> &ComptimeTypeTable {
        &self.nominal
    }

    /// Evaluators can submit borrowed descriptors, including data-carrying enums.
    /// No evaluator-owned memory escapes this call.
    pub fn register_comptime_type(
        &mut self,
        key: ComptimeTypeKey,
        def: ComptimeTypeDef<'_>,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<(SynthTypeId, bool), ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        self.intern_definition(key, def)
    }

    fn require_nominal_key(&self, key: ComptimeTypeKey) -> Result<(), ComptimeTypeError> {
        if let Some(&direct) = self.result_keys.get(&key)
            && self.nominal.lookup(key).is_none()
        {
            return Err(TypeSynthesisError::ConflictingTypeKey { key: direct }.into());
        }
        Ok(())
    }

    fn intern_definition(
        &mut self,
        key: ComptimeTypeKey,
        def: ComptimeTypeDef<'_>,
    ) -> Result<(SynthTypeId, bool), ComptimeTypeError> using alloc: Alloc<'_> {
        self.require_nominal_key(key)?;
        Ok(self.nominal.intern(key, def)?)
    }

    /// Lower the arena's resolved nominal result. The caller supplies the digest
    /// of the evaluated arguments, never the alias spelling or local arena index.
    pub fn lower_comptime_type(
        &mut self,
        ty: ComptimeType,
        comptime_args_digest: [u8; 32],
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<(SynthTypeId, bool), ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        self.lower_builtin(ty, comptime_args_digest)
    }

    fn lower_builtin(
        &mut self,
        ty: ComptimeType,
        comptime_args_digest: [u8; 32],
    ) -> Result<(SynthTypeId, bool), ComptimeTypeError> using alloc: Alloc<'_> {
        let function = self.arena.get_synthesized_by_ty(ty).map(|e| e.comptime_fn_key)
            .or_else(|| self.arena.get_synthesized_enum_by_ty(ty).map(|e| e.comptime_fn_key))
            .ok_or(ComptimeTypeError::NotSynthesized { ty })?;
        self.lower_nominal(ty, ComptimeTypeKey { def_id: ContentId(function.0), comptime_args_digest })
    }

    fn lower_nominal(
        &mut self,
        ty: ComptimeType,
        key: ComptimeTypeKey,
    ) -> Result<(SynthTypeId, bool), ComptimeTypeError> using alloc: Alloc<'_> {
        self.require_nominal_key(key)?;
        let result_key = self.arena.key_of(ty)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: ty })?;
        if let Some(&previous) = self.result_keys.get(&key) {
            if previous != result_key {
                return Err(TypeSynthesisError::ConflictingTypeKey { key: previous }.into());
            }
            return self.intern_layout(ty, key);
        }
        // Reserve the identity before publishing to AIR and undo it on failure.
        self.result_keys.try_insert(key, result_key).map_err(|e| e.why)?;
        let result = self.intern_layout(ty, key);
        if result.is_err() {
            let _ = self.result_keys.remove(&key);
        }
        result
    }

    fn intern_layout(
        &mut self,
        ty: ComptimeType,
        key: ComptimeTypeKey,
    ) -> Result<(SynthTypeId, bool), ComptimeTypeError> using alloc: Alloc<'_> {
        if let Some(entry) = self.arena.get_synthesized_by_ty(ty) {
            let repr = match entry.repr {
                StructRepr::Rust => SynthRepr::Rust,
                StructRepr::C => SynthRepr::C,
                StructRepr::Packed => SynthRepr::Packed,
                StructRepr::Wire => SynthRepr::Wire,
            };
            let mut fields = crate::scratch_vec(alloc);
            let source = self.arena.synthesized_fields(entry);
            fields.try_reserve(source.len())?;
            for field in source {
                let visibility = match field.vis {
                    blaze_comptime::FieldVis::Private => SynthVisibility::Private,
                    blaze_comptime::FieldVis::Pub => SynthVisibility::Pub,
                    blaze_comptime::FieldVis::PubCrate => SynthVisibility::PubCrate,
                    blaze_comptime::FieldVis::PubSuper => SynthVisibility::PubSuper,
                };
                fields.try_push(SynthField {
                    name: self.arena.str_at(field.name),
                    ty: ContentId(field.ty_key.0),
                    visibility,
                }).map_err(|r| r.why)?;
            }
            let def = ComptimeTypeDef::Struct(SynthStructDef { repr, fields: fields.as_slice() });
            return Ok(self.nominal.intern(key, def)?);
        }
        let entry = self.arena.get_synthesized_enum_by_ty(ty)
            .ok_or(ComptimeTypeError::NotSynthesized { ty })?;
        let repr = match entry.repr {
            EnumRepr::Rust => SynthRepr::Rust,
            EnumRepr::U8 => SynthRepr::U8,
            EnumRepr::U16 => SynthRepr::U16,
            EnumRepr::U32 => SynthRepr::U32,
        };
        let mut variants = crate::scratch_vec(alloc);
        let source = self.arena.synthesized_enum_variants(entry);
        variants.try_reserve(source.len())?;
        for variant in source {
            variants.try_push(SynthVariant {
                name: self.arena.str_at(variant.name),
                discriminant: i128::from(variant.discriminant),
                fields: SynthVariantFields::Unit,
            }).map_err(|r| r.why)?;
        }
        let def = ComptimeTypeDef::Enum(SynthEnumDef { repr, variants: variants.as_slice() });
        Ok(self.nominal.intern(key, def)?)
    }

    fn intern_outcome(
        &mut self,
        key: ComptimeTypeKey,
        outcome: ComptimeTypeEvalOutcome<'_>,
    ) -> Result<(SynthTypeId, ContentId, bool), ComptimeTypeError> using alloc: Alloc<'_> {
        let (id, hit) = match outcome {
            ComptimeTypeEvalOutcome::Arena(ty) => self.lower_nominal(ty, key)?,
            ComptimeTypeEvalOutcome::Definition(def) => self.intern_definition(key, def)?,
        };
        let digest = self.nominal.digest(id).ok_or(SynthTypeError::MissingDigest { id })?;
        Ok((id, digest, hit))
    }

    /// Accept borrowed AIR payloads without manufacturing a unit-only arena enum.
    pub fn eval_comptime_def_call(
        &mut self,
        function: TypeKey,
        args: &[ComptimeTypeArg<'_>],
        def: ComptimeTypeDef<'_>,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<(SynthTypeId, ContentId, bool), ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let key = comptime_call_key(&self.arena, function, args).map_err(ComptimeTypeError::Evaluation)?;
        self.intern_outcome(key, ComptimeTypeEvalOutcome::Definition(def))
    }

    // Nested calls need the same key and evaluator contract without a ZIR slab.
    fn evaluate_call(
        &mut self,
        hook: &mut impl ComptimeTypeEvaluatorHook,
        function: TypeKey,
        args: &[ComptimeTypeArg<'_>],
        limits: ComptimeEvalLimits,
    ) -> Result<(ComptimeTypeKey, ComptimeType), ComptimeTypeError> using alloc: Alloc<'_> {
        if limits.fuel < args.len() {
            return Err(ComptimeTypeError::Evaluation(ComptimeEvalFailure::FuelExhausted));
        }
        let key = comptime_call_key(&self.arena, function, args).map_err(ComptimeTypeError::Evaluation)?;
        // Match consteval's recursion ceiling even for custom evaluator hooks.
        let limits = ComptimeEvalLimits {
            max_depth: limits.max_depth.min(blaze_comptime::MAX_CYCLE_DEPTH),
            ..limits
        };
        if limits.max_depth == 0 {
            return Err(ComptimeTypeError::Evaluation(ComptimeEvalFailure::DepthExceeded { max_depth: 0 }));
        }
        if limits.fuel == args.len() {
            return Err(ComptimeTypeError::Evaluation(ComptimeEvalFailure::FuelExhausted));
        }
        let ty = hook.eval_type_fn(&mut self.arena, function, args, limits, alloc)
            .map_err(ComptimeTypeError::Evaluation)?;
        Ok((key, ty))
    }

    /// Bind the returned type directly unless it needs a nominal AIR definition.
    pub fn eval_type_position_call(
        &mut self,
        host: &mut impl ConstEvalHost,
        function: TypeKey,
        args: &[ComptimeTypeArg<'_>],
        limits: ComptimeEvalLimits,
        edition: SyntaxEdition,
        extensions: Extensions,
        alias_name: &str,
    ) -> Result<ComptimeTypeEvalResult, ComptimeTypeError> using alloc: Alloc<'_> {
        self.eval_type_position_call_result(
            &mut AirComptimeEvaluatorHook { host }, function, args, limits, edition, extensions, alias_name,
        )
    }

    /// Reevaluate even on a hit. A call may reproduce its original result but
    /// cannot switch between direct and nominal identities or change types.
    pub fn eval_type_position_call_result(
        &mut self,
        hook: &mut impl ComptimeTypeEvaluatorHook,
        function: TypeKey,
        args: &[ComptimeTypeArg<'_>],
        limits: ComptimeEvalLimits,
        edition: SyntaxEdition,
        extensions: Extensions,
        alias_name: &str,
    ) -> Result<ComptimeTypeEvalResult, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let (key, ty) = self.evaluate_call(hook, function, args, limits)?;
        if self.arena.get_synthesized_by_ty(ty).is_none()
            && self.arena.get_synthesized_enum_by_ty(ty).is_none()
        {
            let result_key = self.arena.key_of(ty)
                .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: ty })?;
            if self.nominal.lookup(key).is_some() {
                return Err(TypeSynthesisError::ConflictingTypeKey { key: result_key }.into());
            }
            if let Some(&previous) = self.result_keys.get(&key) {
                if previous != result_key {
                    return Err(TypeSynthesisError::ConflictingTypeKey { key: previous }.into());
                }
            } else {
                self.result_keys.try_insert(key, result_key).map_err(|e| e.why)?;
            }
            self.register_alias(alias_name, ty)?;
            return Ok(ComptimeTypeEvalResult::Direct(ty));
        }
        self.publish_nominal_call(key, ty, edition, extensions, alias_name, None)
            .map(ComptimeTypeEvalResult::Nominal)
    }

    /// The evaluator owns execution caching. Revalidate its output against AIR
    /// on a hit so a changed definition cannot silently reuse the first result.
    pub fn eval_comptime_fn_call(
        &mut self,
        hook: &mut impl ComptimeTypeEvaluatorHook,
        function: TypeKey,
        args: &[ComptimeTypeArg<'_>],
        limits: ComptimeEvalLimits,
        edition: SyntaxEdition,
        extensions: Extensions,
        alias_name: &str,
    ) -> Result<ResolvedNominalComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let (key, ty) = self.evaluate_call(hook, function, args, limits)?;
        self.publish_nominal_call(key, ty, edition, extensions, alias_name, None)
    }

    fn publish_nominal_call(
        &mut self,
        key: ComptimeTypeKey,
        ty: ComptimeType,
        edition: SyntaxEdition,
        extensions: Extensions,
        alias_name: &str,
        revision: Option<AliasRevision>,
    ) -> Result<ResolvedNominalComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        let hit = self.nominal.lookup(key).is_some();
        let resolved = if self.arena.get_synthesized_by_ty(ty).is_some() {
            ResolvedComptimeType::from_struct(
                self.build_resolved_struct(alias_name, ty, hit, edition, extensions)?,
            )?
        } else {
            ResolvedComptimeType::KeyOfEnum(self.resolved_enum(ty, hit)?)
        };
        let resolved = LinearGuard::new(resolved, move |r: ResolvedComptimeType| r.drop_with(alloc));
        let (synth_id, digest, cache_hit) = self.intern_outcome(key, ComptimeTypeEvalOutcome::Arena(ty))?;
        self.bind_alias(alias_name, ty, revision)?;
        Ok(ResolvedNominalComptimeType {
            synth_id, digest, cache_hit, resolved: LinearGuard::dismiss(resolved),
        })
    }

    // Only reached from edition-gated expression evaluation. The arena's
    // borrowed constructors already specialize their function key by lifetime.
    fn record_call(
        &mut self,
        ty: ComptimeType,
        target: ComptimeType,
        keys: &[&str],
    ) -> Result<ComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        let target_key = self.arena.key_of(target)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: target })?;
        let digest = comptime_args_digest(target_key, keys);
        self.lower_builtin(ty, digest)?;
        Ok(ty)
    }

    /// Registers a `comptime fn(T: Type) -> Type` constructor by name.
    pub fn register_fn(
        &mut self,
        name: &str,
        transform: ComptimeStructTransform,
    ) -> Result<(), ComptimeTypeError> using alloc: Alloc<'_> {
        let name = TextHead::of(name);
        if name.is_cut() {
            return Err(ComptimeTypeError::InvalidTypeExpr { expr: name });
        }
        self.fns
            .try_push(RegisteredComptimeFn { name, transform })
            .map_err(|r| ComptimeTypeError::from(r.why))
    }

    /// Borrows an interned alias name stored in `self.alias_names`.
    #[inline]
    fn alias_bytes(&self, span: TextSpan) -> Option<&[u8]> {
        let lo = crate::u32_to_usize(span.start);
        let len = crate::u32_to_usize(span.len);
        self.alias_names.as_slice().get(lo..lo.checked_add(len)?)
    }

    /// Binds a type alias name of arbitrary length to a resolved [`ComptimeType`] so downstream
    /// comptime type expressions (`Required<UserPatch>`, `PublicUser["email"]`,
    /// `KeyOf<PublicUser>`) can reference it directly without 64-byte truncation.
    pub fn register_alias(
        &mut self,
        name: &str,
        ty: ComptimeType,
    ) -> Result<(), ComptimeTypeError> using alloc: Alloc<'_> {
        self.bind_alias(name, ty, None)
    }

    fn bind_alias(
        &mut self,
        name: &str,
        ty: ComptimeType,
        revision: Option<AliasRevision>,
    ) -> Result<(), ComptimeTypeError> using alloc: Alloc<'_> {
        if name.is_empty() {
            return Ok(());
        }
        let mut existing_idx = None;
        for (i, binding) in self.resolved_aliases.as_slice().iter().enumerate() {
            if self.alias_bytes(binding.name) == Some(name.as_bytes()) {
                existing_idx = Some(i);
                break;
            }
        }
        if let Some(i) = existing_idx {
            let entry = self.resolved_aliases.as_mut_slice().get_mut(i)
                .ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            entry.bind(revision, ty);
            return Ok(());
        }
        let saved_names = self.alias_names.len();
        let limit = ComptimeTypeError::AliasTooLong { stored: saved_names, additional: name.len() };
        let start = u32::try_from(saved_names).or(Err(limit))?;
        let len = u32::try_from(name.len()).or(Err(limit))?;
        start.checked_add(len).ok_or(limit)?;
        self.alias_names.try_extend_from_slice(name.as_bytes())?;
        let mut binding = AliasBinding { name: TextSpan { start, len }, registered: None, declared: None };
        binding.bind(revision, ty);
        if let Err(refused) = self.resolved_aliases.try_push(binding) {
            self.alias_names.truncate(saved_names);
            return Err(refused.why.into());
        }
        Ok(())
    }

    /// Resolves a named struct target (either a registered `#[blaze::reflect]` source struct or
    /// a previously resolved comptime type alias).
    fn lookup_target_ty(&self, name: &str) -> Option<ComptimeType> {
        let binding = self.resolved_aliases.as_slice().iter()
            .find(|binding| self.alias_bytes(binding.name) == Some(name.as_bytes()));
        if let Some((revision, ty)) = binding.and_then(|b| b.declared) {
            if self.revision == Some(revision) {
                return Some(ty);
            }
        }
        self.arena.source_struct_by_name(name).map(|entry| entry.ty)
            .or_else(|| binding.and_then(|b| b.registered))
    }

    /// Looks up a registered `comptime fn` transform, allowing exact matches or canonical
    /// `blaze::comptime::*` / `bstd::reflect::*` prefixes (never unrelated module paths).
    fn lookup_registered_fn(&self, fn_name: &str) -> Option<ComptimeStructTransform> {
        let canonical_builtin = strip_builtin_prefix(fn_name);
        self.fns
            .as_slice()
            .iter()
            .find(|f| {
                f.name.kept() == fn_name
                    || canonical_builtin.is_some_and(|short| f.name.kept() == short)
            })
            .map(|f| f.transform)
    }

    /// Finalizes a synthesized struct handle into a validated [`ResolvedComptimeStruct`] and
    /// registers `alias_name` for chained type-position references.
    fn finish_resolved_struct(
        &mut self,
        alias_name: &str,
        synth_ty: ComptimeType,
        cache_hit: bool,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        let resolved = LinearGuard::new(
            self.build_resolved_struct(alias_name, synth_ty, cache_hit, edition, extensions)?,
            move |s: ResolvedComptimeStruct| s.drop_with(alloc),
        );
        self.register_alias(alias_name, synth_ty)?;
        Ok(LinearGuard::dismiss(resolved))
    }

    fn build_resolved_struct(
        &self,
        alias_name: &str,
        synth_ty: ComptimeType,
        cache_hit: bool,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        let entry = *self
            .arena
            .get_synthesized_by_ty(synth_ty)
            .ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
        let field_count = crate::u32_to_usize(entry.fields_len);
        let slab = synthesize_struct_slab(alias_name, &entry, &self.arena, edition, extensions)
            .map_err(|e| ComptimeTypeError::ZirLowering {
                operation: "struct slab",
                reason: TextHead::shown(&format_args!("{e:?}")),
            })?;

        Ok(ResolvedComptimeStruct {
            item_key: ItemKey(entry.key.type_id_u128()),
            struct_key: entry.key,
            ty: synth_ty,
            field_count,
            cache_hit,
            slab,
        })
    }

    /// Registers a blanket trait associated type (`impl<T: Reflect> Trait for T { type Assoc = Fn(T); }`).
    pub fn register_blanket_assoc_type(
        &mut self,
        trait_key: ItemKey,
        assoc_name: Name,
        fn_name: &str,
        requires_reflect: bool,
    ) -> Result<(), ComptimeTypeError> using alloc: Alloc<'_> {
        let fn_name = TextHead::of(fn_name);
        if fn_name.is_cut() {
            return Err(ComptimeTypeError::InvalidTypeExpr { expr: fn_name });
        }
        self.blanket_assocs
            .try_push(BlanketAssocType {
                trait_key,
                assoc_name,
                fn_name,
                requires_reflect,
            })
            .map_err(|r| ComptimeTypeError::from(r.why))
    }

    /// Evaluates `comptime_fn_name(target_struct_name)` and registers the synthesized struct
    /// directly into a validated first-class [`ZirSlab`].
    pub fn eval_struct_call(
        &mut self,
        alias_name: &str,
        fn_name: &str,
        target_name: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let transform = self.lookup_registered_fn(fn_name).ok_or_else(|| {
            ComptimeTypeError::UnknownComptimeFn { name: TextHead::of(fn_name) }
        })?;
        let target_ty = self.alias_target(alias_name, target_name)?;

        let hits_before = self.arena.cache_hits();
        let synth_ty = self.apply_struct_transform(transform, target_ty)?;
        let cache_hit = self.arena.cache_hits() > hits_before;
        self.finish_resolved_struct(alias_name, synth_ty, cache_hit, edition, extensions)
    }

    fn apply_struct_transform(
        &mut self,
        transform: ComptimeStructTransform,
        target_ty: ComptimeType,
    ) -> Result<ComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        let ty = match transform {
            ComptimeStructTransform::Partial => synthesize_partial(&mut self.arena, target_ty)?,
            ComptimeStructTransform::Required => synthesize_required(&mut self.arena, target_ty)?,
            ComptimeStructTransform::Diff => synthesize_diff(&mut self.arena, target_ty)?,
            ComptimeStructTransform::SoaColumns => {
                synthesize_soa_columns(&mut self.arena, target_ty)?
            }
            ComptimeStructTransform::Archived => synthesize_archived(&mut self.arena, target_ty)?,
            ComptimeStructTransform::WrapGeneric { fn_key, repr, ctor_key, ctor_name } => {
                let (key, ty) = self.evaluate_call(
                    &mut MappedFields::new(repr, ctor_key, ctor_name)?,
                    fn_key, &[ComptimeTypeArg::Type(target_ty)], ComptimeEvalLimits::default(),
                )?;
                self.lower_nominal(ty, key)?;
                return Ok(ty);
            }
        };
        self.record_call(ty, target_ty, &[])
    }

    /// Evaluates `Pick<target_name, keys>` and registers the synthesized struct into a [`ZirSlab`].
    pub fn eval_pick(
        &mut self,
        alias_name: &str,
        target_name: &str,
        keys: &[&str],
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let target_ty = self.alias_target(alias_name, target_name)?;
        let hits_before = self.arena.cache_hits();
        let synth_ty = synthesize_pick(&mut self.arena, target_ty, keys)?;
        self.record_call(synth_ty, target_ty, keys)?;
        let cache_hit = self.arena.cache_hits() > hits_before;
        self.finish_resolved_struct(alias_name, synth_ty, cache_hit, edition, extensions)
    }

    /// Evaluates `Omit<target_name, keys>` and registers the synthesized struct into a [`ZirSlab`].
    pub fn eval_omit(
        &mut self,
        alias_name: &str,
        target_name: &str,
        keys: &[&str],
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let target_ty = self.alias_target(alias_name, target_name)?;
        let hits_before = self.arena.cache_hits();
        let synth_ty = synthesize_omit(&mut self.arena, target_ty, keys)?;
        self.record_call(synth_ty, target_ty, keys)?;
        let cache_hit = self.arena.cache_hits() > hits_before;
        self.finish_resolved_struct(alias_name, synth_ty, cache_hit, edition, extensions)
    }

    /// Evaluates `Required<target_name>` and registers the synthesized struct into a [`ZirSlab`].
    pub fn eval_required(
        &mut self,
        alias_name: &str,
        target_name: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        self.eval_struct_call(alias_name, "Required", target_name, edition, extensions)
    }

    /// Evaluates `Borrowed<'a, target_name>` and registers the synthesized struct into a [`ZirSlab`].
    pub fn eval_borrowed(
        &mut self,
        alias_name: &str,
        lifetime: &str,
        target_name: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let target_ty = self.alias_target(alias_name, target_name)?;
        let hits_before = self.arena.cache_hits();
        let synth_ty = synthesize_borrowed(&mut self.arena, target_ty, lifetime)?;
        self.record_call(synth_ty, target_ty, &[])?;
        let cache_hit = self.arena.cache_hits() > hits_before;
        self.finish_resolved_struct(alias_name, synth_ty, cache_hit, edition, extensions)
    }

    /// Evaluates `BorrowedExcept<'a, target_name, owned_keys>` and registers the synthesized
    /// struct into a [`ZirSlab`].
    pub fn eval_borrowed_except(
        &mut self,
        alias_name: &str,
        lifetime: &str,
        target_name: &str,
        owned_keys: &[&str],
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let target_ty = self.alias_target(alias_name, target_name)?;
        let hits_before = self.arena.cache_hits();
        let synth_ty =
            synthesize_borrowed_except(&mut self.arena, target_ty, lifetime, owned_keys)?;
        self.record_call(synth_ty, target_ty, owned_keys)?;
        let cache_hit = self.arena.cache_hits() > hits_before;
        self.finish_resolved_struct(alias_name, synth_ty, cache_hit, edition, extensions)
    }

    /// Evaluates `Archived<target_name>` and registers the synthesized `#[repr(wire)]` struct into
    /// a [`ZirSlab`].
    pub fn eval_archived(
        &mut self,
        alias_name: &str,
        target_name: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        self.eval_struct_call(alias_name, "Archived", target_name, edition, extensions)
    }

    /// Evaluates `KeyOf<target_name>` into a compact 1-byte `#[repr(u8)]` synthesized enum
    /// carrying compile-time field metadata (`field_name`, `field_index`, `field_ty_id`, `byte_offset`).
    pub fn eval_key_of(
        &mut self,
        target_name: &str,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeEnum, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled(extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let target_ty = self.lookup_target_ty(target_name).ok_or_else(|| {
            ComptimeTypeError::TargetNotReflectable { target_name: TextHead::of(target_name) }
        })?;
        self.eval_key_of_ty(target_ty)
    }

    fn eval_key_of_ty(
        &mut self,
        target_ty: ComptimeType,
    ) -> Result<ResolvedComptimeEnum, ComptimeTypeError> using alloc: Alloc<'_> {
        let hits_before = self.arena.cache_hits();
        let enum_ty = synthesize_key_of(&mut self.arena, target_ty)?;
        self.record_call(enum_ty, target_ty, &[])?;
        let cache_hit = self.arena.cache_hits() > hits_before;
        self.resolved_enum(enum_ty, cache_hit)
    }

    fn resolved_enum(&self, enum_ty: ComptimeType, cache_hit: bool) -> Result<ResolvedComptimeEnum, ComptimeTypeError> {
        let entry = *self
            .arena
            .get_synthesized_enum_by_ty(enum_ty)
            .ok_or(ComptimeTypeError::NotSynthesized { ty: enum_ty })?;
        Ok(ResolvedComptimeEnum {
            item_key: ItemKey(entry.key.type_id_u128()),
            enum_key: entry.key,
            ty: enum_ty,
            variant_count: crate::u32_to_usize(entry.variants_len),
            repr: entry.repr,
            cache_hit,
        })
    }

    /// Evaluates `FieldType<target_name, key_name>` / `target_name["key_name"]` indexed access.
    pub fn eval_field_type(
        &self,
        target_name: &str,
        key_name: &str,
        extensions: Extensions,
    ) -> Result<ResolvedFieldType, ComptimeTypeError> {
        if !comptime_types_enabled(extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let target_ty = self.lookup_target_ty(target_name).ok_or_else(|| {
            ComptimeTypeError::TargetNotReflectable { target_name: TextHead::of(target_name) }
        })?;
        self.eval_field_type_ty(target_ty, key_name)
    }

    fn eval_field_type_ty(
        &self,
        target_ty: ComptimeType,
        key_name: &str,
    ) -> Result<ResolvedFieldType, ComptimeTypeError> {
        let field_ty = self.arena.field_type(target_ty, key_name)?;
        let ty_key = self
            .arena
            .key_of(field_ty)
            .ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
        Ok(ResolvedFieldType {
            ty: field_ty,
            ty_key,
            target: target_ty,
            field_name: TextHead::of(key_name),
        })
    }

    /// Evaluates any type-position comptime expression:
    /// - `Partial<T>` / `Partial(T)`
    /// - `Required<T>` / `Required(T)` (including nested `Required<Partial<User>>`)
    /// - `Pick<T, "a", "b">` / `Pick<T, ["a", "b"]>` / `Pick(T, ...)`
    /// - `Omit<T, "password">` / `Omit<T, ["password"]>` / `Omit(T, ...)`
    /// - `KeyOf<T>` / `KeyOf(T)`
    /// - `FieldType<T, "id">` / `FieldType(T, "id")` / `T["id"]` (including `Partial<User>["email"]`)
    /// - `Diff<T>`, `SoaColumns<T>`, and user-registered `WrapGeneric` constructors.
    pub fn eval_type_expr(
        &mut self,
        alias_name: &str,
        expr: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        BrandedAlloc::scope(alloc, |cx| {
            self.eval_type_expr_inner(cx, alias_name, expr, edition, extensions, true, None)
        })
    }

    fn eval_type_expr_inner(
        &mut self,
        cx: &BrandedAlloc<'_, Alloc<'_>>,
        alias_name: &str,
        expr: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
        record_non_struct_alias: bool,
        revision: Option<AliasRevision>,
    ) -> Result<ResolvedComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let mut clean_buf = LinearGuard::new(BrandedVecIdx::<u8, usize>::new(), |v| v.free(cx));
        let trimmed = strip_rust_comments(cx, expr, &mut clean_buf)?;
        if trimmed.is_empty() {
            return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(expr) });
        }

        // 1. Indexed access `T["key"]` (including chained `Partial<User>["email"]`).
        if let Some((base_expr, index_expr)) = split_indexed_access(trimmed) {
            let key_name = parse_quoted_key(index_expr).ok_or_else(|| {
                ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) }
            })?;
            let target_ty = self.eval_nested_ty(cx, alias_name, base_expr, 1)?;
            let field = self.eval_field_type_ty(target_ty, key_name)?;
            if record_non_struct_alias {
                self.bind_alias(alias_name, field.ty, revision)?;
            }
            return Ok(ResolvedComptimeType::FieldType(field));
        }

        // 2. Type constructor application `Head<args..>` or `Head(args..)`.
        let Some((head, inner)) = split_type_app(trimmed) else {
            return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) });
        };
        let mut compact_head = LinearGuard::new(BrandedVecIdx::<u8, usize>::new(), |v| v.free(cx));
        let norm_head = normalize_path_head(cx, head, &mut compact_head)?;
        let short = canonical_builtin_head(norm_head);

        let mut args = LinearGuard::new(BrandedVecIdx::<&str, usize>::new(), |v| v.free(cx));
        split_top_level_commas(cx, inner, &mut args)?;

        let (synth_ty, cache_hit) = match parse_builtin_head(short) {
            Some(BuiltinHead::KeyOf) => {
                let [target] = args.as_slice() else {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) });
                };
                let target_ty = self.eval_nested_ty(cx, alias_name, target, 1)?;
                let resolved = self.eval_key_of_ty(target_ty)?;
                if record_non_struct_alias {
                    self.bind_alias(alias_name, resolved.ty, revision)?;
                }
                return Ok(ResolvedComptimeType::KeyOfEnum(resolved));
            }
            Some(BuiltinHead::FieldType) => {
                let [target, key] = args.as_slice() else {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) });
                };
                let target_ty = self.eval_nested_ty(cx, alias_name, target, 1)?;
                let key_name = parse_quoted_key(key).ok_or_else(|| {
                    ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) }
                })?;
                let resolved = self.eval_field_type_ty(target_ty, key_name)?;
                if record_non_struct_alias {
                    self.bind_alias(alias_name, resolved.ty, revision)?;
                }
                return Ok(ResolvedComptimeType::FieldType(resolved));
            }
            Some(BuiltinHead::Borrowed) => {
                let (lifetime, target_expr) = borrowed_args(args.as_slice(), trimmed)?;
                let target_ty = self.eval_nested_ty(cx, alias_name, target_expr, 1)?;
                let hits_before = self.arena.cache_hits();
                let synth_ty = synthesize_borrowed(&mut self.arena, target_ty, lifetime)?;
                self.record_call(synth_ty, target_ty, &[])?;
                (synth_ty, self.arena.cache_hits() > hits_before)
            }
            Some(BuiltinHead::BorrowedExcept) => {
                let (lifetime, target_expr, key_args) =
                    borrowed_except_args(args.as_slice(), trimmed)?;
                let target_ty = self.eval_nested_ty(cx, alias_name, target_expr, 1)?;
                let mut keys = LinearGuard::new(BrandedVecIdx::<&str, usize>::new(), |v| v.free(cx));
                parse_key_args(cx, key_args, trimmed, &mut keys)?;
                let hits_before = self.arena.cache_hits();
                let synth_ty = synthesize_borrowed_except(
                    &mut self.arena,
                    target_ty,
                    lifetime,
                    keys.as_slice(),
                )?;
                self.record_call(synth_ty, target_ty, keys.as_slice())?;
                (synth_ty, self.arena.cache_hits() > hits_before)
            }
            Some(BuiltinHead::Pick | BuiltinHead::Omit) => {
                let is_pick = matches!(parse_builtin_head(short), Some(BuiltinHead::Pick));
                let [target, key_args @ ..] = args.as_slice() else {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) });
                };
                if key_args.is_empty() {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) });
                }
                let target_ty = self.eval_nested_ty(cx, alias_name, target, 1)?;
                let mut keys = LinearGuard::new(BrandedVecIdx::<&str, usize>::new(), |v| v.free(cx));
                parse_key_args(cx, key_args, trimmed, &mut keys)?;
                let hits_before = self.arena.cache_hits();
                let synth_ty = if is_pick {
                    synthesize_pick(&mut self.arena, target_ty, keys.as_slice())?
                } else {
                    synthesize_omit(&mut self.arena, target_ty, keys.as_slice())?
                };
                self.record_call(synth_ty, target_ty, keys.as_slice())?;
                (synth_ty, self.arena.cache_hits() > hits_before)
            }
            None => {
                let transform = self.lookup_registered_fn(norm_head).ok_or_else(|| {
                    ComptimeTypeError::UnknownComptimeFn { name: TextHead::of(norm_head) }
                })?;
                let [target] = args.as_slice() else {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) });
                };
                let target_ty = self.eval_nested_ty(cx, alias_name, target, 1)?;
                if let ComptimeStructTransform::WrapGeneric { fn_key, repr, ctor_key, ctor_name } = transform {
                    let (key, ty) = self.evaluate_call(
                        &mut MappedFields::new(repr, ctor_key, ctor_name)?,
                        fn_key, &[ComptimeTypeArg::Type(target_ty)], ComptimeEvalLimits::default(),
                    )?;
                    let nominal = self.publish_nominal_call(key, ty, edition, extensions, alias_name, revision)?;
                    return Ok(nominal.into_resolved());
                }
                let hits_before = self.arena.cache_hits();
                let synth_ty = self.apply_struct_transform(transform, target_ty)?;
                (synth_ty, self.arena.cache_hits() > hits_before)
            }
        };
        // A refused box must leave any previous alias binding intact.
        let resolved =
            self.build_resolved_struct(alias_name, synth_ty, cache_hit, edition, extensions)?;
        let result = LinearGuard::new(
            ResolvedComptimeType::from_struct(resolved)?,
            move |value: ResolvedComptimeType| value.drop_with(alloc),
        );
        self.bind_alias(alias_name, synth_ty, revision)?;
        Ok(LinearGuard::dismiss(result))
    }

    /// Recursively evaluates a nested type expression inside a comptime call
    /// (e.g. `Partial<User>` inside `Required<Partial<User>>` or `Omit<User, "password">`
    /// inside `Omit<User, "password">["email"]`).
    fn eval_nested_ty(
        &mut self,
        cx: &BrandedAlloc<'_, Alloc<'_>>,
        alias_name: &str,
        expr: &str,
        depth: usize,
    ) -> Result<ComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        if depth > MAX_TYPE_EXPR_DEPTH {
            return Err(ComptimeTypeError::Synthesis(TypeSynthesisError::DepthLimitExceeded {
                max_depth: MAX_TYPE_EXPR_DEPTH,
            }));
        }
        let trimmed = expr.trim();
        if trimmed.is_empty() {
            return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(expr) });
        }

        if let Some((base_expr, index_expr)) = split_indexed_access(trimmed) {
            let key_name = parse_quoted_key(index_expr).ok_or_else(|| {
                ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) }
            })?;
            let base_ty = self.eval_nested_ty(cx, alias_name, base_expr, depth + 1)?;
            return Ok(self.arena.field_type(base_ty, key_name)?);
        }

        if let Some((head, inner)) = split_type_app(trimmed) {
            let mut compact_head = LinearGuard::new(BrandedVecIdx::<u8, usize>::new(), |v| v.free(cx));
            let norm_head = normalize_path_head(cx, head, &mut compact_head)?;
            let short = canonical_builtin_head(norm_head);
            let mut args = LinearGuard::new(BrandedVecIdx::<&str, usize>::new(), |v| v.free(cx));
            split_top_level_commas(cx, inner, &mut args)?;
            return match parse_builtin_head(short) {
                Some(BuiltinHead::KeyOf) => {
                    let [target] = args.as_slice() else {
                        return Err(ComptimeTypeError::InvalidTypeExpr {
                            expr: TextHead::of(trimmed),
                        });
                    };
                    let target_ty = self.eval_nested_ty(cx, alias_name, target, depth + 1)?;
                    let ty = synthesize_key_of(&mut self.arena, target_ty)?;
                    self.record_call(ty, target_ty, &[])
                }
                Some(BuiltinHead::FieldType) => {
                    let [target, key] = args.as_slice() else {
                        return Err(ComptimeTypeError::InvalidTypeExpr {
                            expr: TextHead::of(trimmed),
                        });
                    };
                    let target_ty = self.eval_nested_ty(cx, alias_name, target, depth + 1)?;
                    let key_name = parse_quoted_key(key).ok_or_else(|| {
                        ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(trimmed) }
                    })?;
                    Ok(self.arena.field_type(target_ty, key_name)?)
                }
                Some(BuiltinHead::Borrowed) => {
                    let (lifetime, target_expr) = borrowed_args(args.as_slice(), trimmed)?;
                    let target_ty = self.eval_nested_ty(cx, alias_name, target_expr, depth + 1)?;
                    let ty = synthesize_borrowed(&mut self.arena, target_ty, lifetime)?;
                    self.record_call(ty, target_ty, &[])
                }
                Some(BuiltinHead::BorrowedExcept) => {
                    let (lifetime, target_expr, key_args) =
                        borrowed_except_args(args.as_slice(), trimmed)?;
                    let target_ty = self.eval_nested_ty(cx, alias_name, target_expr, depth + 1)?;
                    let mut keys = LinearGuard::new(BrandedVecIdx::<&str, usize>::new(), |v| v.free(cx));
                    parse_key_args(cx, key_args, trimmed, &mut keys)?;
                    let ty = synthesize_borrowed_except(
                        &mut self.arena,
                        target_ty,
                        lifetime,
                        keys.as_slice(),
                    )?;
                    self.record_call(ty, target_ty, keys.as_slice())
                }
                Some(BuiltinHead::Pick | BuiltinHead::Omit) => {
                    let [target, key_args @ ..] = args.as_slice() else {
                        return Err(ComptimeTypeError::InvalidTypeExpr {
                            expr: TextHead::of(trimmed),
                        });
                    };
                    if key_args.is_empty() {
                        return Err(ComptimeTypeError::InvalidTypeExpr {
                            expr: TextHead::of(trimmed),
                        });
                    }
                    let target_ty = self.eval_nested_ty(cx, alias_name, target, depth + 1)?;
                    let mut keys = LinearGuard::new(BrandedVecIdx::<&str, usize>::new(), |v| v.free(cx));
                    parse_key_args(cx, key_args, trimmed, &mut keys)?;
                    if matches!(parse_builtin_head(short), Some(BuiltinHead::Pick)) {
                        let ty = synthesize_pick(&mut self.arena, target_ty, keys.as_slice())?;
                        self.record_call(ty, target_ty, keys.as_slice())
                    } else {
                        let ty = synthesize_omit(&mut self.arena, target_ty, keys.as_slice())?;
                        self.record_call(ty, target_ty, keys.as_slice())
                    }
                }
                None => {
                    let transform = self.lookup_registered_fn(norm_head).ok_or_else(|| {
                        ComptimeTypeError::UnknownComptimeFn { name: TextHead::of(norm_head) }
                    })?;
                    let [target] = args.as_slice() else {
                        return Err(ComptimeTypeError::InvalidTypeExpr {
                            expr: TextHead::of(trimmed),
                        });
                    };
                    let target_ty = self.eval_nested_ty(cx, alias_name, target, depth + 1)?;
                    self.apply_struct_transform(transform, target_ty)
                }
            };
        }

        self.alias_target(alias_name, trimmed)
    }

    // A previous successful definition must never satisfy its own replacement.
    fn alias_target(&self, alias: &str, target: &str) -> Result<ComptimeType, ComptimeTypeError> {
        if !alias.is_empty() && alias == target {
            return Err(ComptimeTypeError::AliasCycle { name: TextHead::of(alias) });
        }
        self.lookup_target_ty(target).ok_or_else(|| {
            ComptimeTypeError::TargetNotReflectable { target_name: TextHead::of(target) }
        })
    }

    // Each supported constructor has one type operand. Follow that spine before
    // consulting completed aliases, even when a previous revision populated them.
    // ZIR siblings share a namespace here. Never follow an ident into another impl.
    fn resolve_alias_chain<'v>(
        &mut self,
        aliases: ComptimeAliasView<'v>,
        root: ItemIdx,
        struct_only: bool,
    ) -> Result<(&'v str, &'v str, AliasRevision), ComptimeTypeError> using alloc: Alloc<'_> {
        let ComptimeAliasView { view, key } = aliases;
        let not_alias = ComptimeTypeError::NotAComptimeTypeAlias { item: root };
        let (root_name, root_rhs) = extract_type_alias_rhs(view, root).ok_or(not_alias)?;
        let mut item = root;
        let Some(&parent) = view.item_parent.get(crate::u32_to_usize(item.0)) else {
            return Err(ComptimeTypeError::NotAComptimeTypeAlias { item });
        };
        if self.siblings.key != Some(key) {
            let index = SiblingIndex::new(view, key)?;
            blaze_own::replace_linear(&mut self.siblings, index).drop_with(alloc);
        }
        let revision = AliasRevision { key, parent };
        let mut active = LinearGuard::new(BTreeSet::<ItemIdx>::new(), |set| set.drop_with(alloc));
        BrandedAlloc::scope(alloc, |cx| {
            let mut dependencies = LinearGuard::new(BrandedVecIdx::<(&str, &str), usize>::new(), |v| v.free(cx));
            let mut invalid_head = None;
            loop {
                let (name, rhs) = if item == root {
                    (root_name, root_rhs)
                } else {
                    extract_type_alias_rhs(view, item).ok_or(ComptimeTypeError::NotAComptimeTypeAlias { item })?
                };
                if active.get(&item).is_some() {
                    return Err(ComptimeTypeError::AliasCycle { name: TextHead::of(name) });
                }
                if active.len() == blaze_comptime::MAX_CYCLE_DEPTH {
                    return Err(TypeSynthesisError::DepthLimitExceeded {
                        max_depth: blaze_comptime::MAX_CYCLE_DEPTH,
                    }.into());
                }
                if item != root {
                    dependencies.try_push(cx, (name, rhs)).map_err(|r| r.why)?;
                }
                let _ = active.try_insert(item).map_err(|e| e.why)?;
                let mut clean = LinearGuard::new(BrandedVecIdx::<u8, usize>::new(), |v| v.free(cx));
                let expr = strip_rust_comments(cx, rhs, &mut clean)?;
                let target = alias_operand(cx, expr, |depth, head| {
                    // Only the outermost root can be an ordinary non-comptime alias.
                    if (item != root || depth != 0) && invalid_head.is_none()
                        && self.lookup_registered_fn(head).is_none()
                    {
                        invalid_head = Some(ComptimeTypeError::UnknownComptimeFn {
                            name: TextHead::of(head),
                        });
                    }
                })?;
                if target == name {
                    return Err(ComptimeTypeError::AliasCycle { name: TextHead::of(name) });
                }
                let Some(next) = self.siblings.lookup(view, parent, target) else { break };
                item = next;
            }
            // Cycles and excessive depth take precedence even for ordinary aliases.
            self.validate_alias_root(view, root, root_rhs, struct_only)?;
            if let Some(error) = invalid_head {
                return Err(error);
            }
            self.revision = Some(revision);
            // Each operand is bound from this view before its caller reads it.
            for &(name, rhs) in dependencies.as_slice().iter().rev() {
                let mut clean = LinearGuard::new(BrandedVecIdx::<u8, usize>::new(), |v| v.free(cx));
                let expr = strip_rust_comments(cx, rhs, &mut clean)?;
                let ty = self.eval_nested_ty(cx, name, expr, 0)?;
                self.bind_alias(name, ty, Some(revision))?;
            }
            Ok((root_name, root_rhs, revision))
        })
    }

    fn validate_alias_root(
        &self,
        view: ZirView<'_>,
        root: ItemIdx,
        rhs: &str,
        struct_only: bool,
    ) -> Result<(), ComptimeTypeError> using alloc: Alloc<'_> {
        BrandedAlloc::scope(alloc, |cx| {
            let mut clean_buf = LinearGuard::new(BrandedVecIdx::<u8, usize>::new(), |v| v.free(cx));
            let trimmed = strip_rust_comments(cx, rhs, &mut clean_buf)?;
            if split_indexed_access(trimmed).is_some_and(|(_, idx)| parse_quoted_key(idx).is_some()) {
                return Ok(());
            }
            let Some((head, _)) = split_type_app(trimmed) else {
                return Err(ComptimeTypeError::NotAComptimeTypeAlias { item: root });
            };
            let mut compact_head = LinearGuard::new(BrandedVecIdx::<u8, usize>::new(), |v| v.free(cx));
            let norm_head = normalize_path_head(cx, head, &mut compact_head)?;
            let short = canonical_builtin_head(norm_head);
            if parse_builtin_head(short).is_some() || self.lookup_registered_fn(norm_head).is_some() {
                return Ok(());
            }
            if struct_only && extract_comptime_type_alias(view, root).is_some() {
                return Err(ComptimeTypeError::UnknownComptimeFn { name: TextHead::of(norm_head) });
            }
            Err(ComptimeTypeError::NotAComptimeTypeAlias { item: root })
        })
    }

    /// Resolves any type-position comptime type alias directly from a lowered [`ZirView`],
    /// supporting `Partial<T>`, `Required<T>`, `Pick<T, ...>`, `Omit<T, ...>`, `KeyOf<T>`,
    /// `FieldType<T, "k">`, `T["k"]`, and call-syntax `Partial(T)`.
    /// For multiple roots, prepare one [`ComptimeAliasView`] before the loop.
    pub fn resolve_type_expr_alias(
        &mut self,
        view: ZirView<'_>,
        alias_item: ItemIdx,
    ) -> Result<ResolvedComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        ComptimeAliasView::new(view)?.resolve_type_expr_alias(self, alias_item)
    }

    /// Resolves a concrete struct-producing comptime type alias (`type UserPatch = Partial(User);`,
    /// `type UserPatch = Partial<User>;`, `type PublicUser = Omit<User, "password">;`,
    /// `type UserFull = Required<Partial<User>>;`) directly from a lowered [`ZirView`],
    /// synthesizing its struct definition straight into a [`ZirSlab`].
    /// For multiple roots, prepare one [`ComptimeAliasView`] before the loop.
    pub fn resolve_type_alias(
        &mut self,
        view: ZirView<'_>,
        alias_item: ItemIdx,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        ComptimeAliasView::new(view)?.resolve_type_alias(self, alias_item)
    }

    /// Instantiates a blanket trait associated type (`impl<T: Reflect> HasPartial for T { type
    /// Patch = Partial(T); }`) at a concrete reflected type `target_name`.
    pub fn resolve_blanket_assoc_type(
        &mut self,
        trait_key: ItemKey,
        assoc_name: Name,
        alias_name: &str,
        target_name: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(edition, extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let blanket = self
            .blanket_assocs
            .as_slice()
            .iter()
            .copied()
            .find(|b| b.trait_key == trait_key && b.assoc_name == assoc_name)
            .ok_or(ComptimeTypeError::UnknownBlanketAssocType { trait_key, assoc_name })?;

        if blanket.requires_reflect && self.arena.source_struct_by_name(target_name).is_none() {
            return Err(ComptimeTypeError::TargetNotReflectable {
                target_name: TextHead::of(target_name),
            });
        }

        self.eval_struct_call(
            alias_name,
            blanket.fn_name.kept(),
            target_name,
            edition,
            extensions,
        )
    }

    /// Expands ALL `comptime for f in <Target>::FIELDS { ... }` blocks inside `impl_item` of
    /// `view` directly into a validated first-class [`ZirSlab`], checking every interpolated
    /// identifier and rejecting collisions within loops, across loops, and against explicit items.
    pub fn resolve_impl_for_block(
        &self,
        view: ZirView<'_>,
        impl_item: ItemIdx,
    ) -> Result<ResolvedImplFor, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled_for(view.edition, view.extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let blocks = crate::zir::Guarded::new(extract_comptime_for_blocks(view, impl_item), alloc);
        if blocks.as_slice().is_empty() {
            return Err(ComptimeTypeError::NoComptimeForBlock { impl_item });
        }

        let explicit_items = crate::zir::Guarded::new(
            extract_explicit_impl_items(view, impl_item, blocks.as_slice()),
            alloc,
        );

        let mut expanded = LinearGuard::new(
            ExpandedAssocList::new(),
            move |list: ExpandedAssocList| list.drop_with(alloc),
        );

        // The iterated struct may differ from the receiver (e.g. a wrapper).
        let impl_receiver = extract_impl_receiver_name(view, impl_item)
            .filter(|name| !name.trim().is_empty())
            .ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
        for &block in blocks.as_slice() {
            let target_name = block
                .iter_target
                .strip_suffix("::FIELDS")
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| ComptimeTypeError::UnsupportedIterable {
                    iter_text: TextHead::of(block.iter_target),
                })?;

            let target_ty = self
                .arena
                .source_struct_by_name(target_name)
                .map(|entry| entry.ty)
                .ok_or_else(|| ComptimeTypeError::TargetNotReflectable {
                    target_name: TextHead::of(target_name),
                })?;

            let tmpl_items = crate::zir::Guarded::new(extract_comptime_for_template_items(view, block), alloc);

            BrandedAlloc::scope(alloc, |cx| {
                let mut templates = LinearGuard::new(
                    BrandedVecIdx::<AssocItemTemplate<'_>, usize>::new(),
                    |v| v.free(cx),
                );
                for item in tmpl_items.as_slice() {
                    templates
                        .try_push(cx, AssocItemTemplate {
                            kind: item.kind,
                            vis: item.vis,
                            name_template: item.name_template,
                            body_snippet: item.body_snippet,
                        })
                        .map_err(|r| ComptimeTypeError::from(r.why))?;
                }

                expand_impl_for_into(
                    &self.arena,
                    target_ty,
                    block.loop_var,
                    templates.as_slice(),
                    explicit_items.as_slice(),
                    &mut expanded,
                ).map_err(ComptimeTypeError::from)
            })?;
        }

        recompute_expansion_digest(&mut expanded);
        let expanded_count = expanded.len();
        let digest = expanded.digest();
        let slab = expand_impl_for_to_slab(impl_receiver, &expanded, view.edition, view.extensions)
            .map_err(|e| ComptimeTypeError::ZirLowering {
                operation: "expanded impl slab",
                reason: TextHead::shown(&format_args!("{e:?}")),
            })?;

        Ok(ResolvedImplFor { impl_item, expanded_count, digest, slab })
    }
}

impl DropWith<Alloc<'_>> for ComptimeTypeResolver {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nominal.drop_with(alloc);
        self.result_keys.drop_with(alloc);
        self.arena.drop_with(alloc);
        self.fns.drop_with(alloc);
        self.blanket_assocs.drop_with(alloc);
        self.alias_names.drop_with(alloc);
        self.resolved_aliases.drop_with(alloc);
        self.siblings.drop_with(alloc);
    }
}

/// Keep the comment and delimiter scans in sync on quoted strings and characters.
#[derive(Default)]
struct LiteralScan {
    delimiter: Option<u8>,
    escaped: bool,
}

impl LiteralScan {
    /// Includes the opening and closing delimiters. A lifetime has neither a
    /// leading escape nor a closing apostrophe immediately after its first scalar.
    fn consumes(&mut self, s: &str, i: usize, b: u8) -> bool {
        if let Some(end) = self.delimiter {
            if self.escaped {
                self.escaped = false;
            } else if b == b'\\' {
                self.escaped = true;
            } else if b == end {
                self.delimiter = None;
            }
            return true;
        }
        let starts_char = b == b'\''
            && s.get(i..).and_then(|tail| tail.strip_prefix('\'')).is_some_and(|body| {
                let mut chars = body.chars();
                chars.next() == Some('\\') || chars.next() == Some('\'')
            });
        if b == b'"' || starts_char {
            self.delimiter = Some(b);
            return true;
        }
        false
    }
}

/// Strips Rust `//...` line comments and nested `/* ... */` block comments from `s` into `out`
/// while preserving quoted literals verbatim (replacing comments with a space so
/// neighboring tokens stay separated).
fn strip_rust_comments<'id, 'out>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    s: &str,
    out: &'out mut BrandedVecIdx<'id, u8, usize>,
) -> Result<&'out str, ComptimeTypeError> {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut literal = LiteralScan::default();
    let mut block_depth = 0usize;

    while let Some(&b) = bytes.get(i) {
        if block_depth > 0 {
            if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
                block_depth = block_depth.saturating_add(1);
                i += 2;
                continue;
            }
            if b == b'*' && bytes.get(i + 1) == Some(&b'/') {
                block_depth -= 1;
                i += 2;
                if block_depth == 0 {
                    out.try_push(cx, b' ').map_err(|r| ComptimeTypeError::from(r.why))?;
                }
                continue;
            }
            i += 1;
            continue;
        }
        if literal.consumes(s, i, b) {
            out.try_push(cx, b).map_err(|r| ComptimeTypeError::from(r.why))?;
            i += 1;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while bytes.get(i).is_some_and(|&b| b != b'\n') {
                i += 1;
            }
            out.try_push(cx, b' ').map_err(|r| ComptimeTypeError::from(r.why))?;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            block_depth = 1;
            i += 2;
            continue;
        }
        out.try_push(cx, b).map_err(|r| ComptimeTypeError::from(r.why))?;
        i += 1;
    }
    if block_depth != 0 || literal.delimiter.is_some() {
        return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) });
    }
    core::str::from_utf8(out.as_slice()).map(str::trim).map_err(|e| ComptimeTypeError::InvalidUtf8 {
        expr: TextHead::of(s), valid_up_to: e.valid_up_to(), error_len: e.error_len(),
    })
}

/// Normalizes optional whitespace around `::` in a type constructor path head
/// (`blaze :: comptime :: Partial` -> `blaze::comptime::Partial`).
fn normalize_path_head<'id, 'out>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    head: &str,
    out: &'out mut BrandedVecIdx<'id, u8, usize>,
) -> Result<&'out str, ComptimeTypeError> {
    for (idx, seg) in head.split("::").enumerate() {
        if idx > 0 {
            out.try_extend_from_slice(cx, b"::")?;
        }
        out.try_extend_from_slice(cx, seg.trim().as_bytes())?;
    }
    core::str::from_utf8(out.as_slice()).map_err(|e| ComptimeTypeError::InvalidUtf8 {
        expr: TextHead::of(head), valid_up_to: e.valid_up_to(), error_len: e.error_len(),
    })
}

/// Returns `true` when `head` is a syntactically valid Rust path head (supports `::`, optional
/// whitespace around `::`, raw `r#ident`, and Unicode identifiers; refuses `dyn Fn`).
fn is_valid_type_app_head(head: &str) -> bool {
    let trimmed = head.trim();
    if trimmed.is_empty() {
        return false;
    }
    let mut saw_segment = false;
    for (idx, seg) in trimmed.split("::").enumerate() {
        let s = seg.trim();
        if s.is_empty() {
            // Allow leading `::foo` only at segment 0.
            if idx == 0 {
                continue;
            }
            return false;
        }
        if s.chars().any(char::is_whitespace) {
            return false;
        }
        saw_segment = true;
    }
    saw_segment
}

/// Strips canonical built-in module prefixes (`blaze::comptime::`, `bstd::reflect::`,
/// `bstd::archive::`, or `bstd::ownership::`).
#[inline]
fn strip_builtin_prefix(fn_name: &str) -> Option<&str> {
    fn_name
        .strip_prefix("blaze::comptime::")
        .or_else(|| fn_name.strip_prefix("bstd::reflect::"))
        .or_else(|| fn_name.strip_prefix("bstd::archive::"))
        .or_else(|| fn_name.strip_prefix("bstd::ownership::"))
}

/// Special-form built-in comptime type constructors whose arity or argument grammar differs
/// from single-type `ComptimeStructTransform` calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BuiltinHead {
    KeyOf,
    FieldType,
    Borrowed,
    BorrowedExcept,
    Pick,
    Omit,
}

/// Parses a canonical short built-in head name into [`BuiltinHead`].
#[inline]
fn parse_builtin_head(short: &str) -> Option<BuiltinHead> {
    match short {
        "KeyOf" => Some(BuiltinHead::KeyOf),
        "FieldType" => Some(BuiltinHead::FieldType),
        "Borrowed" => Some(BuiltinHead::Borrowed),
        "BorrowedExcept" => Some(BuiltinHead::BorrowedExcept),
        "Pick" => Some(BuiltinHead::Pick),
        "Omit" => Some(BuiltinHead::Omit),
        _ => None,
    }
}

/// Returns the short built-in name if `fn_name` is bare or prefixed with `blaze::comptime::` /
/// `bstd::reflect::` / `bstd::archive::` / `bstd::ownership::` (never stripping unrelated module
/// paths like `bogus::Partial`).
#[inline]
fn canonical_builtin_head(fn_name: &str) -> &str {
    strip_builtin_prefix(fn_name).unwrap_or(fn_name)
}

/// Extracts `(alias_name, rhs_text)` from a lowered `ItemKind::Type` item in `view`
/// (supports `Partial<User>`, `Omit<User, "password">`, `FieldType<User, "id">`, `User["id"]`,
/// `KeyOf<User>`, `Required<Partial<User>>`, and call syntax `Partial(User)`).
fn extract_type_alias_rhs<'a>(view: ZirView<'a>, item: ItemIdx) -> Option<(&'a str, &'a str)> {
    if view.extensions.is_none() {
        return None;
    }
    let idx = crate::u32_to_usize(item.0);
    if ItemKind::from_byte(*view.item_kind.get(idx)?) != Some(ItemKind::Type) {
        return None;
    }
    let toks = *view.item_tokens.get(idx)?;
    let start = crate::u32_to_usize(toks.start);
    let end = crate::u32_to_usize(toks.end);
    if end <= start || end > view.token_ranges.len() {
        return None;
    }

    let token_text = |t: usize| -> Option<&'a str> {
        let range = view.token_ranges.get(t)?;
        core::str::from_utf8(view.strings.get(range.as_range())?).ok()
    };
    // Locate top-level `type` keyword (skipping outer attributes `#[...]`).
    let mut type_kw = None;
    let mut attr_depth = 0u32;
    for t in start..end {
        match token_text(t)? {
            "[" | "(" | "{" => attr_depth = attr_depth.saturating_add(1),
            "]" | ")" | "}" => attr_depth = attr_depth.saturating_sub(1),
            "type" if attr_depth == 0 => {
                type_kw = Some(t);
                break;
            }
            _ => {}
        }
    }
    let after_type = type_kw? + 1;

    // Locate top-level `=` outside delimiters and `<...>`.
    let mut eq_at = None;
    let mut delim_depth = 0u32;
    let mut angle_depth = 0u32;
    let mut prev = "";
    for t in after_type..end {
        let tok = token_text(t)?;
        match tok {
            "[" | "(" | "{" => delim_depth = delim_depth.saturating_add(1),
            "]" | ")" | "}" => delim_depth = delim_depth.saturating_sub(1),
            "<" if delim_depth == 0 => angle_depth = angle_depth.saturating_add(1),
            ">" if delim_depth == 0 && prev != "-" && prev != "=" => {
                angle_depth = angle_depth.saturating_sub(1);
            }
            "=" if delim_depth == 0 && angle_depth == 0 => {
                eq_at = Some(t);
                break;
            }
            _ => {}
        }
        prev = tok;
    }
    let rhs_start = eq_at? + 1;
    if rhs_start >= end {
        return None;
    }

    // Scan RHS up to top-level `;` or `where`.
    let mut rhs_end = end;
    let mut r_delim = 0u32;
    let mut r_angle = 0u32;
    let mut r_prev = "";
    for t in rhs_start..end {
        let tok = token_text(t)?;
        match tok {
            "[" | "(" | "{" => r_delim = r_delim.saturating_add(1),
            "]" | ")" | "}" => r_delim = r_delim.saturating_sub(1),
            "<" if r_delim == 0 => r_angle = r_angle.saturating_add(1),
            ">" if r_delim == 0 && r_prev != "-" && r_prev != "=" => {
                r_angle = r_angle.saturating_sub(1);
            }
            ";" | "where" if r_delim == 0 && r_angle == 0 => {
                rhs_end = t;
                break;
            }
            _ => {}
        }
        r_prev = tok;
    }
    if rhs_end <= rhs_start {
        return None;
    }

    let lo = crate::u32_to_usize(view.token_ranges.get(rhs_start)?.start);
    let hi = crate::u32_to_usize(view.token_ranges.get(rhs_end - 1)?.end);
    let rhs = core::str::from_utf8(view.strings.get(lo..hi)?).ok()?.trim();
    if rhs.is_empty() {
        return None;
    }
    let name = view.item_name_text(idx);
    (!name.is_empty()).then_some((name, rhs))
}

/// Parses a single double-quoted field key literal (`"email"` -> `Some("email")`), rejecting
/// unquoted tokens or unescaped quotes/backslashes.
fn parse_quoted_key(s: &str) -> Option<&str> {
    let t = s.trim();
    let inner = t.strip_prefix('"')?.strip_suffix('"')?;
    if inner.bytes().any(|b| b == b'"' || b == b'\\') {
        return None;
    }
    Some(inner)
}

/// Splits top-level comma-separated arguments inside `<...>` / `(...)` / `[...]`, respecting
/// nested delimiters and quoted literals.
fn split_top_level_commas<'a, 'id>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    s: &'a str,
    out: &mut BrandedVecIdx<'id, &'a str, usize>,
) -> Result<(), ComptimeTypeError> {
    let bytes = s.as_bytes();
    let mut literal = LiteralScan::default();
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut start = 0usize;

    for (i, &b) in bytes.iter().enumerate() {
        if literal.consumes(s, i, b) {
            continue;
        }
        match b {
            b'<' => angle = angle.saturating_add(1),
            b'>' => {
                let prev = i.checked_sub(1).and_then(|j| bytes.get(j)).copied();
                if !matches!(prev, Some(b'-' | b'=')) {
                    if angle == 0 {
                        return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) });
                    }
                    angle -= 1;
                }
            }
            b'(' => paren = paren.saturating_add(1),
            b')' => {
                if paren == 0 {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) });
                }
                paren -= 1;
            }
            b'[' => bracket = bracket.saturating_add(1),
            b']' => {
                if bracket == 0 {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) });
                }
                bracket -= 1;
            }
            b'{' => brace = brace.saturating_add(1),
            b'}' => {
                if brace == 0 {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) });
                }
                brace -= 1;
            }
            b',' if angle == 0 && paren == 0 && bracket == 0 && brace == 0 => {
                let seg = s.get(start..i).ok_or_else(|| {
                    ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) }
                })?.trim();
                if seg.is_empty() {
                    return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) });
                }
                out.try_push(cx, seg).map_err(|r| ComptimeTypeError::from(r.why))?;
                start = i + 1;
            }
            _ => {}
        }
    }

    if literal.delimiter.is_some() || angle != 0 || paren != 0 || bracket != 0 || brace != 0 {
        return Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) });
    }
    let tail = s.get(start..).ok_or_else(|| {
        ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(s) }
    })?.trim();
    if !tail.is_empty() {
        out.try_push(cx, tail).map_err(|r| ComptimeTypeError::from(r.why))?;
    }
    Ok(())
}

/// Strip applications and projections without evaluating or publishing any of them.
fn alias_operand<'a, 'id>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    expr: &'a str,
    mut visit_transform: impl FnMut(usize, &str),
) -> Result<&'a str, ComptimeTypeError> {
    let mut target = expr.trim();
    let max_depth = MAX_TYPE_EXPR_DEPTH.min(blaze_comptime::MAX_CYCLE_DEPTH);
    for depth in 0..=max_depth {
        if let Some((base, _)) = split_indexed_access(target) {
            target = base.trim();
        } else if let Some((head, inner)) = split_type_app(target) {
            let mut args = LinearGuard::new(BrandedVecIdx::<&str, usize>::new(), |v| v.free(cx));
            split_top_level_commas(cx, inner, &mut args)?;
            let mut compact_head = LinearGuard::new(BrandedVecIdx::<u8, usize>::new(), |v| v.free(cx));
            let norm_head = normalize_path_head(cx, head, &mut compact_head)?;
            let builtin = parse_builtin_head(canonical_builtin_head(norm_head));
            if builtin.is_none() {
                visit_transform(depth, norm_head);
            }
            target = if builtin == Some(BuiltinHead::Borrowed) {
                borrowed_args(args.as_slice(), target)?.1
            } else if builtin == Some(BuiltinHead::BorrowedExcept) {
                borrowed_except_args(args.as_slice(), target)?.1
            } else {
                let Some(ty) = args.as_slice().first() else { return Ok(target) };
                ty.trim()
            };
        } else {
            return Ok(target);
        }
    }
    Err(TypeSynthesisError::DepthLimitExceeded { max_depth }.into())
}

/// With two arguments the first is always a lifetime, never a type dependency.
fn borrowed_args<'a>(
    args: &[&'a str],
    expr: &str,
) -> Result<(&'a str, &'a str), ComptimeTypeError> {
    match args {
        [target] => Ok(("'_", *target)),
        [lt, target] => Ok((validate_lifetime(lt)?, *target)),
        [] | [_, _, _, ..] => Err(ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(expr) }),
    }
}

/// Split the optional lifetime and target while requiring at least one key argument.
fn borrowed_except_args<'a, 'b>(
    args: &'b [&'a str],
    expr: &str,
) -> Result<(&'a str, &'a str, &'b [&'a str]), ComptimeTypeError> {
    let invalid = || ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(expr) };
    let (&first, rest) = args.split_first().ok_or_else(invalid)?;
    let (lifetime, target, keys) = if first.starts_with('\'') {
        let (&target, keys) = rest.split_first().ok_or_else(invalid)?;
        (validate_lifetime(first)?, target, keys)
    } else {
        ("'_", first, rest)
    };
    if keys.is_empty() {
        return Err(invalid());
    }
    Ok((lifetime, target, keys))
}

/// Parses `Pick`/`Omit` key arguments in either variadic form (`"id", "email"`) or bracketed
/// list form (`["id", "email"]`).
fn parse_key_args<'a, 'id>(
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    raw_args: &[&'a str],
    full_expr: &str,
    out: &mut BrandedVecIdx<'id, &'a str, usize>,
) -> Result<(), ComptimeTypeError> {
    if let [only] = raw_args {
        let single = only.trim();
        if let Some(inner) = single.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')) {
            let mut items = LinearGuard::new(BrandedVecIdx::<&str, usize>::new(), |v| v.free(cx));
            split_top_level_commas(cx, inner, &mut items)?;
            for &item in items.as_slice() {
                let key = parse_quoted_key(item).ok_or_else(|| {
                    ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(full_expr) }
                })?;
                out.try_push(cx, key).map_err(|r| ComptimeTypeError::from(r.why))?;
            }
            return Ok(());
        }
    }
    for &arg in raw_args {
        let key = parse_quoted_key(arg).ok_or_else(|| {
            ComptimeTypeError::InvalidTypeExpr { expr: TextHead::of(full_expr) }
        })?;
        out.try_push(cx, key).map_err(|r| ComptimeTypeError::from(r.why))?;
    }
    Ok(())
}

/// Splits a trailing indexed-access expression `Base["key"]` into `("Base", "\"key\"")`.
fn split_indexed_access(expr: &str) -> Option<(&str, &str)> {
    let t = expr.trim();
    let bytes = t.as_bytes();
    if bytes.last() != Some(&b']') {
        return None;
    }
    let mut literal = LiteralScan::default();
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut open_idx: Option<usize> = None;

    for (i, &b) in bytes.iter().enumerate() {
        if literal.consumes(t, i, b) {
            continue;
        }
        match b {
            b'<' => angle = angle.saturating_add(1),
            b'>' => {
                let prev = i.checked_sub(1).and_then(|j| bytes.get(j)).copied();
                if !matches!(prev, Some(b'-' | b'=')) {
                    if angle == 0 {
                        return None;
                    }
                    angle -= 1;
                }
            }
            b'(' => paren = paren.saturating_add(1),
            b')' => {
                if paren == 0 {
                    return None;
                }
                paren -= 1;
            }
            b'{' => brace = brace.saturating_add(1),
            b'}' => {
                if brace == 0 {
                    return None;
                }
                brace -= 1;
            }
            b'[' => {
                if angle == 0 && paren == 0 && bracket == 0 && brace == 0 {
                    open_idx = Some(i);
                }
                bracket = bracket.saturating_add(1);
            }
            b']' => {
                if bracket == 0 {
                    return None;
                }
                bracket -= 1;
                if angle == 0 && paren == 0 && bracket == 0 && brace == 0 && i + 1 < bytes.len() {
                    open_idx = None;
                }
            }
            _ => {}
        }
    }
    let open = open_idx?;
    if open == 0 || literal.delimiter.is_some()
        || angle != 0 || paren != 0 || bracket != 0 || brace != 0
    {
        return None;
    }
    let base = t.get(..open)?.trim();
    let index = t.get(open.checked_add(1)?..t.len().checked_sub(1)?)?.trim();
    if base.is_empty() || index.is_empty() {
        return None;
    }
    Some((base, index))
}

/// Splits a type application `Head<Inner>` or `Head(Inner)` into `("Head", "Inner")` when the
/// opening delimiter closes cleanly at the very end of `expr`.
fn split_type_app(expr: &str) -> Option<(&str, &str)> {
    let t = expr.trim();
    let bytes = t.as_bytes();
    let mut open_pos = None;
    let mut open_delim = 0u8;
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'<' || b == b'(' {
            open_pos = Some(i);
            open_delim = b;
            break;
        }
        if matches!(b, b'>' | b')' | b'[' | b']' | b'{' | b'}' | b'"' | b',' | b';' | b'=') {
            return None;
        }
    }
    let open = open_pos?;
    let close_delim = if open_delim == b'<' { b'>' } else { b')' };
    if bytes.last() != Some(&close_delim) {
        return None;
    }

    let head = t.get(..open)?.trim();
    if !is_valid_type_app_head(head) {
        return None;
    }

    let mut literal = LiteralScan::default();
    let mut depth = 0usize;
    for (i, &b) in bytes.get(open..)?.iter().enumerate() {
        let abs_i = open + i;
        if literal.consumes(t, abs_i, b) {
            continue;
        }
        if b == open_delim {
            depth += 1;
        } else if b == close_delim {
            let prev = abs_i.checked_sub(1).and_then(|j| bytes.get(j)).copied();
            if close_delim == b'>' && matches!(prev, Some(b'-' | b'=')) {
                continue;
            }
            if depth == 0 {
                return None;
            }
            depth -= 1;
            if depth == 0 && abs_i + 1 != bytes.len() {
                return None;
            }
        }
    }
    if literal.delimiter.is_some() || depth != 0 {
        return None;
    }
    Some((head, t.get(open.checked_add(1)?..t.len().checked_sub(1)?)?.trim()))
}

#[cfg(test)]
mod tests {
    use crate::tests::failure;
    use blaze_air::consteval_host::ComptimeTypeExpr as Expr;
    use blaze_comptime::{FieldDesc, IdentError, ImplForError, PrimType, StructRepr, TypeExprKind};
    use blaze_zir::lower_file;
    use edition::{BlazeEdition, Edition};

    use super::{
        AirComptimeEvaluatorHook, Alloc, ComptimeAlias, ComptimeEvalFailure, ComptimeEvalLimits,
        ComptimeStructTransform, ComptimeType, ComptimeTypeArena, ComptimeTypeArg, ComptimeTypeDef,
        ComptimeTypeError, ComptimeTypeEvalResult, ComptimeTypeEvaluatorHook, ComptimeTypeKey,
        ComptimeAliasView, ComptimeTypeResolver, ComptimeTypeTable, ConstEvalHost, ContentId, DropWith, EnumRepr,
        Extensions, Hasher, ItemIdx, ItemKey, ItemKind, LinearGuard, Name, ResolvedComptimeStruct,
        ResolvedComptimeType, ResolvedImplFor, ResolvedNominalComptimeType, SynthEnumDef,
        SynthField, SynthRepr, SynthStructDef, SynthTypeError, SynthVariant, SynthVariantFields,
        SynthVisibility, TextHead, TypeKey, TypeSynthesisError, comptime_args_digest,
        comptime_call_key, comptime_types_enabled, comptime_types_enabled_for, consteval_host,
        synthesize_partial,
    };

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn lowering_error(error: blaze_zir::ParseError) -> ComptimeTypeError {
        ComptimeTypeError::ZirLowering {
            operation: "lower_file",
            reason: TextHead::shown(&format_args!("{error:?}")),
        }
    }

    struct Bodies<'a>(&'a [(TypeKey, Expr<'a>)]);

    impl ConstEvalHost for Bodies<'_> {
        fn comptime_type_expr<'a>(&'a self, function: TypeKey) -> Option<Expr<'a>> {
            self.0.iter().find(|(key, _)| *key == function).map(|&(_, expr)| expr)
        }
    }

    #[test]
    fn identity_returns_the_original_primitive_without_an_air_definition() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let function = TypeKey::of_named("app::Identity");
        let bodies = [(function, Expr::Arg(0))];
        with alloc = alloc {
            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?, move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let byte = resolver.arena.prim(PrimType::U8)?;
            let args = [ComptimeTypeArg::Type(byte)];
            let key = consteval_host::comptime_invocation_key(function, &resolver.arena, &args);
            let result = LinearGuard::new(
                resolver.eval_type_position_call(
                    &mut Bodies(&bodies), function, &args, Default::default(),
                    Edition::Edition2024, Extensions::ALL_BLAZE, "Byte",
                )?,
                move |r: ComptimeTypeEvalResult| r.drop_with(alloc),
            );
            assert!(matches!(&*result, ComptimeTypeEvalResult::Direct(ty) if *ty == byte));
            assert_eq!(resolver.lookup_target_ty("Byte"), Some(byte));
            assert_eq!(resolver.nominal_types().lookup(key), None);
        }
        Ok(())
    }

    #[test]
    fn invocation_cannot_change_direct_type_or_switch_result_kind() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let function = TypeKey::of_named("app::Select");
        let fields = [("value", Expr::Arg(0), blaze_comptime::FieldVis::Pub)];
        let nominal = Expr::BuildStruct { repr: StructRepr::Rust, fields: &fields };
        let edition = Edition::Edition2024;
        let ext = Extensions::ALL_BLAZE;
        with alloc = alloc {
            for (first, second) in [
                (Expr::Arg(0), Expr::Arg(1)),
                (Expr::Arg(0), nominal),
                (nominal, Expr::Arg(0)),
            ] {
                let mut resolver = LinearGuard::new(
                    ComptimeTypeResolver::with_builtins()?,
                    move |r: ComptimeTypeResolver| r.drop_with(alloc),
                );
                let args = [
                    ComptimeTypeArg::Type(resolver.arena.prim(PrimType::U8)?),
                    ComptimeTypeArg::Type(resolver.arena.prim(PrimType::U32)?),
                ];
                let initial = [(function, first)];
                let _result = LinearGuard::new(
                    resolver.eval_type_position_call(
                        &mut Bodies(&initial), function, &args, Default::default(), edition, ext, "Original",
                    )?,
                    move |r: ComptimeTypeEvalResult| r.drop_with(alloc),
                );
                let changed = [(function, second)];
                let mut host = Bodies(&changed);
                let result = resolver.eval_type_position_call_result(
                    &mut AirComptimeEvaluatorHook { host: &mut host },
                    function, &args, Default::default(), edition, ext, "Changed",
                ).map(|r| r.drop_with(alloc));
                assert_eq!(result, Err(ComptimeTypeError::Synthesis(
                    TypeSynthesisError::ConflictingTypeKey { key: PrimType::U8.type_key() },
                )));
                assert_eq!(resolver.lookup_target_ty("Changed"), None);
            }
        }
        Ok(())
    }

    #[test]
    fn nominal_hit_requires_the_same_returned_type_even_for_equal_layouts() -> Result<(), ComptimeTypeError> {
        use blaze_comptime::{EnumDesc, EnumVariantDesc, StructDesc};
        let alloc = test_alloc();
        let function = TypeKey::of_named("app::Select");
        let a = TypeKey::of_named("app::A");
        let b = TypeKey::of_named("app::B");
        with alloc = alloc {
            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let fields = [FieldDesc::pub_field("value", resolver.arena.prim(PrimType::U8)?)];
            let variants = [EnumVariantDesc::unit("Ready", 0)];
            let choice = || EnumDesc::with_repr("Choice", EnumRepr::U8, &variants);
            for (first, second) in [
                (resolver.arena.struct_from(a, &[], StructDesc::rust(&fields))?,
                 resolver.arena.struct_from(b, &[], StructDesc::rust(&fields))?),
                (resolver.arena.enum_from(a, &[], choice())?,
                 resolver.arena.enum_from(b, &[], choice())?),
            ] {
                let args = [ComptimeTypeArg::Type(first), ComptimeTypeArg::Type(second)];
                let key = comptime_call_key(&resolver.arena, function, &args)
                    .map_err(ComptimeTypeError::Evaluation)?;
                let mut publish = |ty, name: &str| {
                    resolver.publish_nominal_call(key, ty, Edition::Edition2024, Extensions::ALL_BLAZE, name, None)
                        .map(|r| {
                            let hit = r.cache_hit;
                            r.drop_with(alloc);
                            hit
                        })
                };
                assert_eq!(publish(first, "Original"), Ok(false));
                assert!(matches!(publish(second, "Changed"), Err(ComptimeTypeError::Synthesis(
                    TypeSynthesisError::ConflictingTypeKey { .. },
                ))));
                assert_eq!(publish(first, "Again"), Ok(true));
                assert_eq!(resolver.lookup_target_ty("Changed"), None);
                assert_eq!(resolver.lookup_target_ty("Again"), Some(first));
            }
        }
        Ok(())
    }

    #[test]
    fn pair_type_position_is_nominal_and_portable_across_arenas() -> Result<(), ComptimeTypeError> {
        use crate::portable::{PNode, PTy, PTys};
        use crate::world::{Question, Reads};
        use blaze_comptime::FieldVis;
        let alloc = test_alloc();
        let function = TypeKey::of_named("app::Pair");
        let fields = [("first", Expr::Arg(0), FieldVis::Pub), ("second", Expr::Arg(1), FieldVis::Pub)];
        let bodies = [(function, Expr::BuildStruct { repr: StructRepr::Rust, fields: &fields })];
        let edition = Edition::Edition2024;
        let extensions = BlazeEdition::Blaze2026_11.default_extensions();
        let mut previous = None;
        with alloc = alloc {
            for alias_name in ["BytePair", "RenamedPair"] {
                let mut resolver = LinearGuard::new(
                    ComptimeTypeResolver::with_builtins()?, move |r: ComptimeTypeResolver| r.drop_with(alloc),
                );
                if previous.is_some() {
                    let _padding = resolver.arena.prim(PrimType::Bool)?;
                }
                let byte = resolver.arena.prim(PrimType::U8)?;
                let word = resolver.arena.prim(PrimType::U32)?;
                let args = [ComptimeTypeArg::Type(byte), ComptimeTypeArg::Type(word)];
                let key = comptime_call_key(&resolver.arena, function, &args).map_err(ComptimeTypeError::Evaluation)?;
                let result = LinearGuard::new(
                    resolver.eval_type_position_call(
                        &mut Bodies(&bodies), function, &args, Default::default(), edition, extensions, alias_name,
                    )?,
                    move |r: ComptimeTypeEvalResult| r.drop_with(alloc),
                );
                let ComptimeTypeEvalResult::Nominal(result) = &*result else {
                    return Err(ComptimeTypeError::ExpectedStructResult { expr: TextHead::of(alias_name) });
                };
                let ResolvedComptimeType::Struct(pair) = &result.resolved else {
                    return Err(ComptimeTypeError::ExpectedStructResult { expr: TextHead::of(alias_name) });
                };
                assert_eq!(resolver.arena.field_type(pair.ty, "first")?, byte);
                assert_eq!(resolver.arena.field_type(pair.ty, "second")?, word);
                assert_eq!(resolver.lookup_target_ty(alias_name), Some(pair.ty));
                assert_eq!(resolver.nominal_types().lookup(key), Some(result.synth_id));
                let nodes = [PNode::Adt(pair.item_key, crate::ids::List::EMPTY)];
                let alias = ComptimeAlias {
                    table: resolver.nominal_types(), key, edition, extensions,
                    definition: crate::AliasDef {
                        generics: 0, defaults: &[], ty: PTy(0), types: PTys::flat(&nodes, &[]),
                    },
                };
                let item = ItemKey(17);
                let world = crate::tests::nominal_world(item, alias, alloc);
                let mut reads = Reads::new_in(&world, alloc);
                assert!(matches!(reads.type_alias(item), Ok(Some(answer))
                    if answer.types.get(answer.ty) == nodes.first()));
                let recorded = reads.recorded(Question::TypeAlias(item));
                assert!(recorded.is_some());
                let (kept, _) = reads.finish(alloc);
                let mut body = crate::fixture::Bb::new();
                let root = body.bool();
                let view = body.view(item, root);
                assert_eq!(crate::replay(&world, &view, &kept, alloc), Ok(crate::Replay::Holds));
                let identity = (key, result.digest, pair.item_key, recorded);
                if let Some((previous_byte, previous_identity)) = previous {
                    assert_ne!(byte, previous_byte);
                    assert_eq!(identity, previous_identity);
                }
                previous = Some((byte, identity));
            }
        }
        Ok(())
    }

    #[test]
    fn air_hook_reports_direct_and_mutual_cycles_without_publishing() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let first = TypeKey::of_named("first");
        let second = TypeKey::of_named("second");
        with alloc = alloc {
            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?, move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let args = [ComptimeTypeArg::Type(resolver.arena.prim(PrimType::U32)?)];
            let key = consteval_host::comptime_invocation_key(first, &resolver.arena, &args);
            for target in [first, second] {
                let bodies = [
                    (first, Expr::Call { function: target, args: &[Expr::Arg(0)] }),
                    (second, Expr::Call { function: first, args: &[Expr::Arg(0)] }),
                ];
                let mut host = Bodies(&bodies);
                let result = resolver.eval_type_position_call(
                    &mut host, first, &args, Default::default(), Edition::Edition2024, Extensions::ALL_BLAZE, "Cycle",
                ).map(|r| r.drop_with(alloc));
                assert_eq!(result, Err(ComptimeTypeError::Evaluation(ComptimeEvalFailure::Cycle {
                    function: first, args_digest: key.comptime_args_digest,
                })));
                assert_eq!(resolver.nominal_types().lookup(key), None);
                assert_eq!(resolver.lookup_target_ty("Cycle"), None);
            }
        }
        Ok(())
    }

    #[test]
    fn air_hook_preserves_operand_and_result_error_origins() {
        use ComptimeEvalFailure as Failure;
        let alloc = test_alloc();
        let mut arena = LinearGuard::new(ComptimeTypeArena::new(), move |a: ComptimeTypeArena| a.drop_with(alloc));
        let function = TypeKey::of_named("bad_operand");
        let args = [ComptimeTypeArg::Int(1), ComptimeTypeArg::Bool(false)];
        let one = Expr::Const(ComptimeTypeArg::Int(1));
        for (expr, expected) in [
            (Expr::Add(&one, &Expr::Arg(1)), Failure::ExpectedInteger { index: 1 }),
            (Expr::If { cond: &one, then_branch: &one, else_branch: &one }, Failure::TypeMismatch { expected: "bool" }),
            (one, Failure::TypeMismatch { expected: "type" }),
            (Expr::Const(ComptimeTypeArg::Str("literal")), Failure::TypeMismatch { expected: "type" }),
        ] {
            let bodies = [(function, expr)];
            let mut host = Bodies(&bodies);
            let mut hook = AirComptimeEvaluatorHook { host: &mut host };
            assert_eq!(hook.eval_type_fn(&mut arena, function, &args, Default::default(), alloc), Err(expected));
        }
    }

    #[test]
    fn air_hook_preserves_limits_missing_bodies_and_integer_overflow() {
        use ComptimeEvalFailure as Failure;
        let alloc = test_alloc();
        let mut arena = LinearGuard::new(ComptimeTypeArena::new(), move |a: ComptimeTypeArena| a.drop_with(alloc));
        let function = TypeKey::of_named("increment");
        let one = Expr::Const(ComptimeTypeArg::Int(1));
        let bodies = [(function, Expr::Add(&Expr::Arg(0), &one))];
        let mut host = Bodies(&bodies);
        let mut hook = AirComptimeEvaluatorHook { host: &mut host };
        let missing = TypeKey::of_named("missing");
        let args = [ComptimeTypeArg::Int(i128::MAX)];
        for (key, fuel, max_depth, expected) in [
            (function, 3, 2, Failure::FuelExhausted),
            (function, 4, 1, Failure::DepthExceeded { max_depth: 1 }),
            (function, 4, 2, Failure::IntOverflow),
            (missing, 4, 2, Failure::UnknownFunction(missing)),
        ] {
            let limits = ComptimeEvalLimits { fuel, max_depth };
            assert_eq!(hook.eval_type_fn(&mut arena, key, &args, limits, alloc), Err(expected));
        }
    }

    #[test]
    fn direct_cycle_cannot_read_an_older_alias_binding() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let ext = Extensions::ALL_BLAZE;
        let edition = Edition::Edition2024;
        with alloc = alloc {
            let file = LinearGuard::new(
                lower_file(b"type A = Partial(A);", edition, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let mut resolver = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            let flag = resolver.arena.prim(PrimType::Bool)?;
            let source = resolver.arena.register_source_struct(
                "Source", TypeKey::of_named("Source"), StructRepr::Rust,
                &[FieldDesc::pub_field("flag", flag)],
            )?;
            resolver.register_alias("A", source)?;
            let cycle = ComptimeTypeError::AliasCycle { name: TextHead::of("A") };
            assert_eq!(failure(resolver.resolve_type_alias(file.view(), ItemIdx(0)).map(|r| r.drop_with(alloc))), cycle);
            assert_eq!(failure(resolver.eval_type_expr("A", "Required<Partial<A>>", edition, ext).map(|r| r.drop_with(alloc))), cycle);
            assert_eq!(resolver.lookup_target_ty("A"), Some(source));
            let valid = LinearGuard::new(
                resolver.eval_type_expr("A", "Partial<Source>", edition, ext)?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(&*valid, ResolvedComptimeType::Struct(s) if !s.cache_hit));
        }
        Ok(())
    }

    #[test]
    fn mutual_alias_cycles_fail_before_any_synthesis() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        with alloc = alloc {
            for src in [
                b"type A = B; type B = A;".as_slice(),
                b"type A = C; type B = A; type C = B;",
                b"type A = Partial<B>; type B = Required</* target */ A>;",
                b"type A = bstd :: ownership :: Borrowed<'static, B>; type B = Partial<A>;",
            ] {
                let file = LinearGuard::new(
                    lower_file(src, Edition::Edition2024, Extensions::ALL_BLAZE).map_err(lowering_error)?,
                    move |r: blaze_zir::ZirFile| r.drop_with(alloc),
                );
                let mut resolver = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                    move |r: ComptimeTypeResolver| r.drop_with(alloc));
                let aliases = ComptimeAliasView::new(file.view())?;
                for (item, name) in [(ItemIdx(0), "A"), (ItemIdx(1), "B")] {
                    let error = failure(aliases.resolve_type_expr_alias(&mut resolver, item).map(|r| r.drop_with(alloc)));
                    assert_eq!(error, ComptimeTypeError::AliasCycle { name: TextHead::of(name) });
                    assert!(resolver.lookup_target_ty(name).is_none());
                }
            }
        }
        Ok(())
    }

    #[test]
    fn ordinary_alias_chain_does_not_evaluate_dependencies() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        with alloc = alloc {
            let file = LinearGuard::new(
                lower_file(b"type A = B; type B = u32;", Edition::Edition2024, Extensions::ALL_BLAZE)
                    .map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let mut resolver = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            let aliases = ComptimeAliasView::new(file.view())?;
            let item = ItemIdx(0);
            let expected = Err(ComptimeTypeError::NotAComptimeTypeAlias { item });
            assert_eq!(aliases.resolve_type_alias(&mut resolver, item).map(|r| r.drop_with(alloc)), expected);
            assert_eq!(aliases.resolve_type_expr_alias(&mut resolver, item).map(|r| r.drop_with(alloc)), expected);
            assert!(resolver.lookup_target_ty("B").is_none());
            assert!(resolver.revision.is_none());
        }
        Ok(())
    }

    #[test]
    fn invalid_applications_fail_before_evaluating_dependencies() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        with alloc = alloc {
            let unknown = ComptimeTypeError::UnknownComptimeFn { name: TextHead::of("Bogus") };
            let invalid_lifetime = ComptimeTypeError::Synthesis(TypeSynthesisError::InvalidLifetime {
                lifetime: TextHead::of("B"),
            });
            for (src, expected) in [
                (b"type A = Bogus(B); type B = User;".as_slice(), unknown),
                (b"type A = Required<Bogus<B>>; type B = User;".as_slice(), unknown),
                (b"type A = Bogus<B>[\"field\"]; type B = User;".as_slice(), unknown),
                (b"type A = Required<C>; type C = Bogus<B>; type B = User;".as_slice(), unknown),
                (b"type A = Borrowed<B, Bogus<User>>; type B = User;".as_slice(), invalid_lifetime),
            ] {
                let file = LinearGuard::new(
                    lower_file(src, Edition::Edition2024, Extensions::ALL_BLAZE).map_err(lowering_error)?,
                    move |r: blaze_zir::ZirFile| r.drop_with(alloc),
                );
                let mut resolver = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                    move |r: ComptimeTypeResolver| r.drop_with(alloc));
                // B would resolve and be published if dependency evaluation ran.
                let flag = resolver.arena.prim(PrimType::Bool)?;
                resolver.arena.register_source_struct(
                    "User", TypeKey::of_named("User"), StructRepr::Rust,
                    &[FieldDesc::pub_field("field", flag)],
                )?;
                assert_eq!(
                    resolver.resolve_type_alias(file.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)),
                    Err(expected),
                );
                assert!(resolver.revision.is_none());
                assert!(resolver.resolved_aliases.as_slice().is_empty());
                assert!(resolver.lookup_target_ty("B").is_none());
            }
        }
        Ok(())
    }

    #[test]
    fn current_sibling_precedes_an_older_alias_binding() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let edition = Edition::Edition2024;
        let ext = Extensions::ALL_BLAZE;
        with alloc = alloc {
            let mut resolver = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            let flag = resolver.arena.prim(PrimType::Bool)?;
            let user = resolver.arena.register_source_struct(
                "User", TypeKey::of_named("User"), StructRepr::Rust,
                &[FieldDesc::pub_field("active", flag)],
            )?;
            let order = resolver.arena.register_source_struct(
                "Order", TypeKey::of_named("Order"), StructRepr::Rust,
                &[FieldDesc::pub_field("paid", flag)],
            )?;
            let first = LinearGuard::new(
                lower_file(b"type B = Partial<User>;", edition, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            resolver.resolve_type_alias(first.view(), ItemIdx(0))?.drop_with(alloc);
            for (src, expected) in [
                (b"type A = Required<B>; type B = Partial<Order>;".as_slice(), order),
                (b"type A = Required<B>; type B = Partial<User>;", user),
                (b"type A = Required<B>; type B = Partial<C>; type C = Order;", order),
            ] {
                let file = LinearGuard::new(
                    lower_file(src, edition, ext).map_err(lowering_error)?,
                    move |r: blaze_zir::ZirFile| r.drop_with(alloc),
                );
                let result = LinearGuard::new(
                    resolver.resolve_type_alias(file.view(), ItemIdx(0))?,
                    move |r: ResolvedComptimeStruct| r.drop_with(alloc),
                );
                assert!(resolver.arena.structurally_equal_fields(result.ty, expected));
            }
            let missing = LinearGuard::new(
                lower_file(b"type A = Required<B>;", edition, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            assert_eq!(
                resolver.resolve_type_expr_alias(missing.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)),
                Err(ComptimeTypeError::TargetNotReflectable { target_name: TextHead::of("B") }),
            );
        }
        Ok(())
    }

    #[test]
    fn fileless_alias_roots_share_one_revision_until_a_body_changes() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut resolver = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            let mut previous = None;
            for (source, target) in [
                (b"fn f() { type A = Partial<B>; type C = Required<B>; type B = User; }".as_slice(), "User"),
                (b"fn f() { type A = Partial<B>; type C = Required<B>; type B = Team; }", "Team"),
            ] {
                let file = LinearGuard::new(
                    lower_file(source, Edition::Edition2024, Extensions::ALL_BLAZE).map_err(lowering_error)?,
                    move |r: blaze_zir::ZirFile| r.drop_with(alloc),
                );
                let slab = LinearGuard::new(
                    file.lower_body(ItemIdx(0)).map_err(lowering_error)?,
                    move |s: blaze_zir::ZirSlab| s.drop_with(alloc),
                );
                assert!(slab.view().file_items().is_none());
                let aliases = ComptimeAliasView::new(slab.view())?;
                assert_ne!(previous, Some(aliases.key));
                previous = Some(aliases.key);
                let flag = resolver.arena.prim(PrimType::Bool)?;
                let ty = resolver.arena.register_source_struct(
                    target, TypeKey::of_named(target), StructRepr::Rust, &[FieldDesc::pub_field("active", flag)],
                )?;
                for root in [ItemIdx(0), ItemIdx(1)] {
                    aliases.resolve_type_alias(&mut resolver, root)?.drop_with(alloc);
                    assert_eq!(resolver.siblings.key, Some(aliases.key));
                    assert_eq!(resolver.lookup_target_ty("B"), Some(ty));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn qualified_call_normalizes_path_whitespace() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        with alloc = alloc {
            let src = b"type Patch = bstd :: reflect :: Partial(User); type Compact = bstd::reflect::Partial(User);";
            let file = LinearGuard::new(
                lower_file(src, Edition::Edition2024, Extensions::ALL_BLAZE).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let mut resolver = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            let flag = resolver.arena.prim(PrimType::Bool)?;
            resolver.arena.register_source_struct(
                "User", TypeKey::of_named("User"), StructRepr::Rust,
                &[FieldDesc::pub_field("active", flag)],
            )?;
            let aliases = ComptimeAliasView::new(file.view())?;
            let spaced = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(0))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            let compact = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(1))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(spaced.ty, compact.ty);
            assert_eq!(spaced.slab.file.item_name_text(0), "Patch");
        }
        Ok(())
    }

    #[test]
    fn resolver_outlives_each_alias_view() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut resolver = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            {
                let first = LinearGuard::new(
                    lower_file(b"type A = B; type B = A;", Edition::Edition2024, Extensions::ALL_BLAZE)
                        .map_err(lowering_error)?,
                    move |r: blaze_zir::ZirFile| r.drop_with(alloc),
                );
                assert_eq!(
                    resolver.resolve_type_alias(first.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)),
                    Err(ComptimeTypeError::AliasCycle { name: TextHead::of("A") }),
                );
            }
            // Same indices, but B is no longer a sibling. A stale lookup would report a cycle.
            let second = LinearGuard::new(
                lower_file(b"type A = B; type C = A;", Edition::Edition2024, Extensions::ALL_BLAZE)
                    .map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            assert_eq!(
                resolver.resolve_type_expr_alias(second.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)),
                Err(ComptimeTypeError::NotAComptimeTypeAlias { item: ItemIdx(0) }),
            );
        }
        Ok(())
    }

    struct Branch;

    impl ComptimeTypeEvaluatorHook for Branch {
        fn eval_type_fn(
            &mut self,
            arena: &mut ComptimeTypeArena,
            function: TypeKey,
            args: &[ComptimeTypeArg<'_>],
            limits: ComptimeEvalLimits,
            alloc: Alloc<'_>,
        ) -> Result<ComptimeType, ComptimeEvalFailure> {
            use blaze_comptime::{EnumDesc, EnumVariantDesc, StructDesc};
            use ComptimeEvalFailure as Failure;
            if limits.max_depth < 2 {
                return Err(Failure::DepthExceeded { max_depth: limits.max_depth });
            }
            if limits.fuel.saturating_sub(args.len()) < 3 {
                return Err(Failure::FuelExhausted);
            }
            let arg = |index: usize| args.get(index).copied().ok_or(Failure::MissingArgument { index });
            let ComptimeTypeArg::Bool(make_struct) = arg(0)? else {
                return Err(Failure::ExpectedBool { index: 0 });
            };
            let instance = TypeKey(comptime_call_key(arena, function, args)?.comptime_args_digest);
            with alloc = alloc {
                if make_struct {
                    let ComptimeTypeArg::Type(ty) = arg(1)? else {
                        return Err(Failure::ExpectedType { index: 1 });
                    };
                    let fields = [FieldDesc::pub_field("active", ty)];
                    let base = arena.struct_from(instance, &[ty], StructDesc::rust(&fields))?;
                    Ok(synthesize_partial(arena, base)?)
                } else {
                    let ComptimeTypeArg::Str(name) = arg(1)? else {
                        return Err(Failure::ExpectedString { index: 1 });
                    };
                    let ComptimeTypeArg::Int(value) = arg(2)? else {
                        return Err(Failure::ExpectedInteger { index: 2 });
                    };
                    let Ok(disc) = u16::try_from(value) else {
                        return Err(Failure::InvalidDiscriminant { index: 2, value });
                    };
                    let variants = [EnumVariantDesc::unit(name, disc)];
                    Ok(arena.enum_from(instance, &[], EnumDesc::with_repr("Choice", EnumRepr::U16, &variants))?)
                }
            }
        }
    }

    #[test]
    fn type_fn_call_retains_outer_identity_and_records_nominal_alias() -> Result<(), ComptimeTypeError> {
        use crate::portable::{PNode, PTy, PTys};
        use crate::world::{Question, Reads};
        use ComptimeTypeArg::{Bool, Int, Str, Type};
        let alloc = test_alloc();
        let edition = Edition::Edition2024;
        let extensions = Extensions::ALL_BLAZE;
        let function = TypeKey::of_named("app::choose");
        with alloc = alloc {
            let mut r = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            let flag = r.arena.prim(PrimType::Bool)?;
            let args = [Bool(true), Type(flag)];
            let key = comptime_call_key(&r.arena, function, &args).map_err(ComptimeTypeError::Evaluation)?;
            let mut hash = Hasher::new("blaze-consteval type function arguments 1");
            hash.update(&function.0).update(&[2, 1, 0]).update(&PrimType::Bool.type_key().0);
            assert_eq!(key.comptime_args_digest, hash.finish().0);
            let fields = [SynthField {
                name: "active", visibility: SynthVisibility::Pub,
                ty: ContentId(TypeKey::of_option(PrimType::Bool.type_key()).0),
            }];
            let def = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::Rust, fields: &fields });
            for (alias, hit) in [("Patch", false), ("Again", true)] {
                let result = LinearGuard::new(
                    r.eval_comptime_fn_call(&mut Branch, function, &args, Default::default(), edition, extensions, alias)?,
                    move |r: ResolvedNominalComptimeType| r.drop_with(alloc),
                );
                assert_eq!(result.cache_hit, hit);
                assert_eq!(Some(result.synth_id), r.nominal_types().lookup(key));
                assert_eq!(result.digest, def.canonicalize(key)?);
                let ResolvedComptimeType::Struct(s) = &result.resolved else { panic!("struct") };
                assert_eq!(s.slab.file.item_name_text(0), alias);
                assert_eq!(s.slab.file.item_name_text(1), "active");
                let nodes = [PNode::Adt(s.item_key, crate::ids::List::EMPTY)];
                let alias = ComptimeAlias {
                    table: r.nominal_types(), key, edition, extensions,
                    definition: crate::AliasDef {
                        generics: 0, defaults: &[], ty: PTy(0), types: PTys::flat(&nodes, &[]),
                    },
                };
                let item = ItemKey(7);
                let world = crate::tests::nominal_world(item, alias, alloc);
                let mut reads = Reads::new_in(&world, alloc);
                assert!(matches!(reads.type_alias(item), Ok(Some(answer))
                    if answer.types.get(answer.ty) == nodes.first()));
                assert!(reads.recorded(Question::TypeAlias(item)).is_some());
                let (kept, _) = reads.finish(alloc);
                let mut body = crate::fixture::Bb::new();
                let root = body.bool();
                let view = body.view(item, root);
                assert_eq!(crate::replay(&world, &view, &kept, alloc), Ok(crate::Replay::Holds));
                let mut changed = LinearGuard::new(ComptimeTypeTable::new(),
                    move |table: ComptimeTypeTable| table.drop_with(alloc));
                let changed_def = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::C, fields: &fields });
                changed.intern(key, changed_def)?;
                let edited = crate::tests::nominal_world(item, ComptimeAlias { table: &changed, ..alias }, alloc);
                assert_eq!(crate::replay(&edited, &view, &kept, alloc), Ok(crate::Replay::Moved(Question::TypeAlias(item))));
                let plain = crate::tests::nominal_world(item, ComptimeAlias { extensions: Extensions::NONE, ..alias }, alloc);
                assert_eq!(crate::replay(&plain, &view, &kept, alloc), Ok(crate::Replay::Missing(Question::TypeAlias(item))));
                let mut reads = Reads::new_in(&plain, alloc);
                assert!(matches!(reads.type_alias(item), Ok(None)));
                assert!(reads.holed());
            }
            let mut previous = None;
            for value in [1, 2] {
                let args = [Bool(false), Str("Ready"), Int(value)];
                let key = comptime_call_key(&r.arena, function, &args).map_err(ComptimeTypeError::Evaluation)?;
                let mut hash = Hasher::new("blaze-consteval type function arguments 1");
                hash.update(&function.0).update(&[2, 0, 3]).update(&5u64.to_le_bytes())
                    .update(b"Ready").update(&[1]).update(&value.to_le_bytes());
                assert_eq!(key.comptime_args_digest, hash.finish().0);
                let result = LinearGuard::new(
                    r.eval_comptime_fn_call(&mut Branch, function, &args, Default::default(), edition, extensions, "Choice")?,
                    move |r: ResolvedNominalComptimeType| r.drop_with(alloc),
                );
                assert!(matches!(&result.resolved, ResolvedComptimeType::KeyOfEnum(e) if e.variant_count == 1));
                let variants = [SynthVariant { name: "Ready", discriminant: value, fields: SynthVariantFields::Unit }];
                let def = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::U16, variants: &variants });
                assert_eq!(result.digest, def.canonicalize(key)?);
                if let Some((id, digest)) = previous {
                    assert_ne!(result.synth_id, id);
                    assert_ne!(result.digest, digest);
                }
                previous = Some((result.synth_id, result.digest));
            }
            let payload = [ContentId(PrimType::Bool.type_key().0)];
            let variants = [SynthVariant { name: "Data", discriminant: 1, fields: SynthVariantFields::Tuple(&payload) }];
            let data = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::Rust, variants: &variants });
            assert!(matches!(r.eval_comptime_def_call(function, &args, data, edition, extensions),
                Err(ComptimeTypeError::Air(SynthTypeError::ConflictingDefinition { .. }))));
            let (id, digest, hit) = r.eval_comptime_def_call(function, &[], data, edition, extensions)?;
            assert!(!hit);
            assert_eq!(r.eval_comptime_def_call(function, &[], data, edition, extensions), Ok((id, digest, true)));
        }
        Ok(())
    }

    #[test]
    fn type_fn_refuses_plain_edition_and_preserves_failure_details() -> Result<(), ComptimeTypeError> {
        use ComptimeEvalFailure as Failure;
        use ComptimeTypeArg::{Bool, Int, Str};
        let alloc = test_alloc();
        let function = TypeKey::of_named("choose");
        let edition = Edition::Edition2024;
        with alloc = alloc {
            let mut r = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            assert_eq!(failure(r.eval_comptime_fn_call(&mut Branch, function, &[], Default::default(),
                edition, Extensions::NONE, "Alias").map(|r| r.drop_with(alloc))), ComptimeTypeError::RequiresBlazeEdition);
            let args = [Bool(false), Str("Ready"), Int(-1)];
            for (args, fuel, max_depth, expected) in [
                (&args[..], 3, 3, Failure::FuelExhausted),
                (&args[..], 10, 1, Failure::DepthExceeded { max_depth: 1 }),
                (&args[..], 10, 3, Failure::InvalidDiscriminant { index: 2, value: -1 }),
                (&[Int(1)], 10, 3, Failure::ExpectedBool { index: 0 }),
                (&[Bool(true)], 10, 3, Failure::MissingArgument { index: 1 }),
                (&[Bool(true), Int(1)], 10, 3, Failure::ExpectedType { index: 1 }),
                (&[Bool(false), Int(1)], 10, 3, Failure::ExpectedString { index: 1 }),
                (&[Bool(false), Str("X"), Bool(true)], 10, 3, Failure::ExpectedInteger { index: 2 }),
            ] {
                let limits = ComptimeEvalLimits { fuel, max_depth };
                assert_eq!(failure(r.eval_comptime_fn_call(&mut Branch, function, args, limits, edition,
                    Extensions::ALL_BLAZE, "Alias").map(|r| r.drop_with(alloc))), ComptimeTypeError::Evaluation(expected));
                let key = comptime_call_key(&r.arena, function, args).map_err(ComptimeTypeError::Evaluation)?;
                assert_eq!(r.nominal_types().lookup(key), None);
            }
        }
        Ok(())
    }

    #[test]
    fn registered_generic_type_expression_uses_the_evaluator_key() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let function = TypeKey::of_named("app::Wrap");
        with alloc = alloc {
            let mut r = LinearGuard::new(ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc));
            let flag = r.arena.prim(PrimType::Bool)?;
            let user = r.arena.register_source_struct("User", TypeKey::of_named("app::User"),
                StructRepr::Rust, &[FieldDesc::pub_field("active", flag)])?;
            r.register_fn("Wrap", ComptimeStructTransform::WrapGeneric {
                fn_key: function, repr: StructRepr::Rust,
                ctor_key: TypeKey::of_named("app::Cell"), ctor_name: TextHead::of("Cell"),
            })?;
            let key = comptime_call_key(&r.arena, function, &[ComptimeTypeArg::Type(user)]).map_err(ComptimeTypeError::Evaluation)?;
            let _result = LinearGuard::new(
                r.eval_type_expr("Wrapped", "Wrap<User>", Edition::Edition2024, Extensions::ALL_BLAZE)?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );

            assert!(r.nominal_types().lookup(key).is_some());
            let _nested = LinearGuard::new(
                r.eval_type_expr("Patch", "Partial<Wrap<User>>", Edition::Edition2024, Extensions::ALL_BLAZE)?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
        }
        Ok(())
    }

    #[test]
    fn nominal_edition_gate_requires_blaze_defaults() {
        assert!(!comptime_types_enabled_for(Edition::Edition2024, Extensions::NONE));
        assert!(!comptime_types_enabled(Extensions::UNIQ));
        for edition in [BlazeEdition::Blaze2026_11, BlazeEdition::Blaze2027] {
            assert_eq!(
                comptime_types_enabled_for(Edition::Edition2024, edition.default_extensions()),
                edition.enables_comptime_type_fns(),
            );
        }
    }

    #[test]
    fn expression_lowering_matches_nominal_descriptors() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let edition = Edition::Edition2024;
        let ext = Extensions::ALL_BLAZE;
        with alloc = alloc {
            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let target = TypeKey::of_named("app::User");
            let flag = resolver.arena.prim(PrimType::Bool)?;
            resolver.arena.register_source_struct(
                "User", target, StructRepr::Rust, &[FieldDesc::pub_field("active", flag)],
            )?;
            let args = comptime_args_digest(target, &[]);
            let partial = ComptimeTypeKey {
                def_id: ContentId(blaze_comptime::partial_fn_key().0),
                comptime_args_digest: args,
            };
            let keys = ComptimeTypeKey {
                def_id: ContentId(blaze_comptime::key_of_fn_key().0),
                ..partial
            };
            let _patch = LinearGuard::new(
                resolver.eval_type_expr("Patch", "Partial<User>", edition, ext)?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );

            let id = resolver.nominal_types().lookup(partial).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            let fields = [SynthField {
                name: "active",
                ty: ContentId(TypeKey::of_option(PrimType::Bool.type_key()).0),
                visibility: SynthVisibility::Pub,
            }];
            let def = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::Rust, fields: &fields });
            assert_eq!(resolver.nominal_types().digest(id), Some(def.canonicalize(partial)?));
            let _result = LinearGuard::new(
                resolver.eval_type_expr("Keys", "KeyOf<User>", edition, ext)?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );

            let enum_id = resolver.nominal_types().lookup(keys).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            assert_ne!(id, enum_id);
            let variants = [SynthVariant {
                name: "Active", discriminant: 0, fields: SynthVariantFields::Unit,
            }];
            let en = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::U8, variants: &variants });
            assert_eq!(resolver.nominal_types().digest(enum_id), Some(en.canonicalize(keys)?));
            let again = resolver.eval_key_of("User", ext)?;
            assert_eq!(resolver.lower_comptime_type(again.ty, args, edition, ext), Ok((enum_id, true)));
        }
        Ok(())
    }

    #[test]
    fn evaluator_registration_validates_before_publishing_and_keys_both_inputs() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let edition = Edition::Edition2024;
        let ext = Extensions::ALL_BLAZE;
        with alloc = alloc {
            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let key = ComptimeTypeKey { def_id: ContentId([1; 32]), comptime_args_digest: [2; 32] };
            let field = SynthField {
                name: "x", ty: ContentId([3; 32]), visibility: SynthVisibility::Private,
            };
            let fields = [field, field];
            let bad = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::C, fields: &fields });
            assert_eq!(resolver.register_comptime_type(key, bad, edition, Extensions::NONE),
                Err(ComptimeTypeError::RequiresBlazeEdition));
            assert!(matches!(resolver.register_comptime_type(key, bad, edition, ext),
                Err(ComptimeTypeError::Air(SynthTypeError::DuplicateField { .. }))));
            let v = SynthVariant { name: "A", discriminant: 0, fields: SynthVariantFields::Unit };
            for (second, expected) in [
                (SynthVariant { discriminant: 1, ..v },
                    SynthTypeError::DuplicateVariant { first: 0, second: 1 }),
                (SynthVariant { name: "B", ..v },
                    SynthTypeError::DuplicateDiscriminant { first: 0, second: 1, discriminant: 0 }),
            ] {
                let variants = [v, second];
                let bad = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::U8, variants: &variants });
                assert_eq!(resolver.register_comptime_type(key, bad, edition, ext),
                    Err(ComptimeTypeError::Air(expected)));
            }
            assert_eq!(resolver.nominal_types().lookup(key), None);
            let variants = [v];
            let def = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::U8, variants: &variants });
            let (id, hit) = resolver.register_comptime_type(key, def, edition, ext)?;
            assert!(!hit);
            assert_eq!(resolver.register_comptime_type(key, def, edition, ext), Ok((id, true)));
            for other in [
                ComptimeTypeKey { def_id: ContentId([4; 32]), ..key },
                ComptimeTypeKey { comptime_args_digest: [5; 32], ..key },
            ] {
                let (next, hit) = resolver.register_comptime_type(other, def, edition, ext)?;
                assert!(!hit);
                assert_ne!(next, id);
            }
        }
        Ok(())
    }

    #[test]
    fn end_to_end_partial_blanket_assoc_soa_and_impl_for_expansion() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            type UserPatch = Partial(User);
            type ParticleCols = SoaColumns(Particle);
            impl<T: Reflect> HasPartial for T {
                type Patch = Partial(T);
            }
            impl User {
                pub fn count(&self) -> usize { 2 }
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.[f] }
                    pub fn set_{f.name}(&mut self, val: f.ty) { self.[f] = val; }
                }
            }
        "#;

        with alloc = alloc {
            let plain_file = LinearGuard::new(
                lower_file(b"type Plain = Fn(u32);", Edition::Edition2024, Extensions::NONE).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let file = LinearGuard::new(
                lower_file(src, Edition::Edition2024, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let view = file.view();

            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let u64_ty = resolver.arena.prim(PrimType::U64)?;
            let f32_ty = resolver.arena.prim(PrimType::F32)?;
            let bool_ty = resolver.arena.prim(PrimType::Bool)?;

            resolver
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("id", u64_ty),
                        FieldDesc::pub_field("active", bool_ty),
                    ],
                )?;
            resolver
                .arena
                .register_source_struct(
                    "Particle",
                    TypeKey::of_named("sim::Particle"),
                    StructRepr::C,
                    &[
                        FieldDesc::pub_field("x", f32_ty),
                        FieldDesc::pub_field("y", f32_ty),
                    ],
                )?;

            let aliases = ComptimeAliasView::new(view)?;
            // 1. Concrete `type UserPatch = Partial(User);`
            let patch = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(0))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert!(!patch.cache_hit);
            assert_eq!(patch.field_count, 2);
            assert_eq!(patch.slab.file.item_name_text(0), "UserPatch");
            assert_eq!(patch.slab.file.item_name_text(1), "id");
            assert_eq!(patch.slab.file.item_name_text(2), "active");
            let synth_entry = resolver.arena.get_synthesized(patch.struct_key).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            let synth_fields = resolver.arena.synthesized_fields(synth_entry);
            assert_eq!(resolver.arena.kind_of(synth_fields[0].ty), Some(TypeExprKind::OptionOf(u64_ty)));
            assert_eq!(resolver.arena.kind_of(synth_fields[1].ty), Some(TypeExprKind::OptionOf(bool_ty)));

            // 2. Blanket trait associated type `impl<T: Reflect> HasPartial for T { type Patch = Partial(T); }`
            let has_partial = ItemKey(0x1111_2222_3333_4444);
            let patch_name = Name::of("Patch");
            resolver
                .register_blanket_assoc_type(has_partial, patch_name, "Partial", true)?;
            let blanket_patch = LinearGuard::new(
                resolver
                    .resolve_blanket_assoc_type(
                        has_partial,
                        patch_name,
                        "UserHasPartialPatch",
                        "User",
                        Edition::Edition2024,
                        ext,
                    )?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            // Exact same deterministic SynthesizedStructKey & ItemKey -> cache hit!
            assert!(blanket_patch.cache_hit);
            assert_eq!(blanket_patch.struct_key, patch.struct_key);
            assert_eq!(blanket_patch.item_key, patch.item_key);
            assert_eq!(resolver.arena.cache_hits(), 1);

            // Non-Reflect target refused cleanly.
            let non_reflect = failure(resolver
                .resolve_blanket_assoc_type(
                    has_partial,
                    patch_name,
                    "OpaquePatch",
                    "Opaque",
                    Edition::Edition2024,
                    ext,
                )
                .map(|r| r.drop_with(alloc)));
            assert!(matches!(non_reflect, ComptimeTypeError::TargetNotReflectable { .. }));

            // 3. `type ParticleCols = SoaColumns(Particle);`
            let cols = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(1))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(cols.field_count, 2);
            assert_eq!(cols.slab.file.item_name_text(0), "ParticleCols");
            let cols_entry = resolver.arena.get_synthesized(cols.struct_key).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            let cols_fields = resolver.arena.synthesized_fields(cols_entry);
            assert_eq!(resolver.arena.kind_of(cols_fields[0].ty), Some(TypeExprKind::VecOf(f32_ty)));
            assert_eq!(resolver.arena.kind_of(cols_fields[1].ty), Some(TypeExprKind::VecOf(f32_ty)));

            // 4. `comptime for f in User::FIELDS { ... }` expands directly into validated ZirSlab!
            let impl_idx = view.item_kind.iter().rposition(|&k| k == ItemKind::Impl.byte())
                .ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            let impl_idx = blaze_own::blaze_int::len32(impl_idx).map_err(ComptimeTypeError::ZirItemIndex)?;
            let expanded = LinearGuard::new(
                resolver.resolve_impl_for_block(view, ItemIdx(impl_idx))?,
                move |r: ResolvedImplFor| r.drop_with(alloc),
            );
            assert_eq!(expanded.expanded_count, 4);
            assert!(expanded.slab.view().validate().is_ok());
            assert_eq!(expanded.slab.file.item_name_text(1), "id");
            assert_eq!(expanded.slab.file.item_name_text(2), "set_id");
            assert_eq!(expanded.slab.file.item_name_text(3), "active");
            assert_eq!(expanded.slab.file.item_name_text(4), "set_active");

            // 5. Unrelated qualified path `bogus::Partial(User)` is refused (never hijacks built-in).
            let bogus_err = failure(resolver
                .eval_struct_call(
                    "Bogus",
                    "bogus::Partial",
                    "User",
                    Edition::Edition2024,
                    ext,
                )
                .map(|r| r.drop_with(alloc)));
            assert!(matches!(bogus_err, ComptimeTypeError::UnknownComptimeFn { .. }));

            // 6. Plain Rust `edition = "2024"` (`Extensions::NONE`) is strictly rejected/unaffected.
            let plain_err = failure(resolver.resolve_type_alias(plain_file.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)));
            assert!(matches!(plain_err, ComptimeTypeError::RequiresBlazeEdition));
        }
        Ok(())
    }

    #[test]
    fn impl_for_expands_multiple_loops_preserves_receiver_and_catches_cross_loop_collisions() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();

        // Two non-colliding `comptime for` loops inside `impl Wrapper` iterating `User::FIELDS`.
        let src_multi = br#"
            impl Wrapper {
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.inner.[f] }
                }
                comptime for f in User::FIELDS {
                    pub fn set_{f.name}(&mut self, v: f.ty) { self.inner.[f] = v; }
                }
            }
        "#;

        // Cross-loop collision: second loop emits `{f.name}` again.
        let src_cross_col = br#"
            impl Wrapper {
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.inner.[f] }
                }
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.inner.[f] }
                }
            }
        "#;

        with alloc = alloc {
            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let u64_ty = resolver.arena.prim(PrimType::U64)?;
            resolver
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("id", u64_ty)],
                )?;

            let f_multi = LinearGuard::new(
                lower_file(src_multi, Edition::Edition2024, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let res = LinearGuard::new(
                resolver.resolve_impl_for_block(f_multi.view(), ItemIdx(0))?,
                move |r: ResolvedImplFor| r.drop_with(alloc),
            );
            assert_eq!(res.expanded_count, 2);
            assert_eq!(res.slab.file.item_name_text(0), "Wrapper");
            assert_eq!(res.slab.file.item_name_text(1), "id");
            assert_eq!(res.slab.file.item_name_text(2), "set_id");

            let f_col = LinearGuard::new(
                lower_file(src_cross_col, Edition::Edition2024, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let err = failure(resolver.resolve_impl_for_block(f_col.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)));
            assert!(matches!(
                err,
                ComptimeTypeError::ImplFor(ImplForError::CollidingMethodName {
                    method_name,
                    first_field,
                    second_field,
                }) if method_name.kept() == "id"
                    && first_field.kept() == "id"
                    && second_field.kept() == "id"
            ));
        }
        Ok(())
    }

    #[test]
    fn impl_for_rejects_colliding_and_invalid_method_names_end_to_end() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();

        // Collision with an explicit method `id` on `impl User`.
        let src_collision = br#"
            impl User {
                pub fn id(&self) -> u64 { 0 }
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.[f] }
                }
            }
        "#;

        // Invalid generated method name starting with digit (`{f.index}_get`).
        let src_invalid = br#"
            impl User {
                comptime for f in User::FIELDS {
                    pub fn {f.index}_get(&self) -> &f.ty { &self.[f] }
                }
            }
        "#;

        with alloc = alloc {
            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let u64_ty = resolver.arena.prim(PrimType::U64)?;
            resolver
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("id", u64_ty)],
                )?;

            let file_col = LinearGuard::new(
                lower_file(src_collision, Edition::Edition2024, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let err_col = failure(resolver.resolve_impl_for_block(file_col.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)));
            assert!(matches!(
                err_col,
                ComptimeTypeError::ImplFor(ImplForError::CollidingExistingMethod {
                    method_name,
                    field_name,
                }) if method_name.kept() == "id" && field_name.kept() == "id"
            ));

            let file_bad = LinearGuard::new(
                lower_file(src_invalid, Edition::Edition2024, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let err_bad = failure(resolver.resolve_impl_for_block(file_bad.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)));
            assert!(matches!(
                err_bad,
                ComptimeTypeError::ImplFor(ImplForError::InvalidGeneratedIdent {
                    reason: IdentError::InvalidStart { ch: '0' },
                    ..
                })
            ));
        }
        Ok(())
    }

    #[test]
    fn type_position_keyof_field_type_indexed_access_pick_omit_partial_and_required() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            type PublicUser = Omit<User, "password">;
            type UserPatch = Partial<User>;
            type UserId = FieldType<User, "id">;
            type UserSummary = Pick<User, "id", "email">;
            type UserFull = Required<Partial<User>>;
            type UserKeys = KeyOf<User>;
        "#;

        with alloc = alloc {
            let fresh_src = b"type LeakedCheckKeys = KeyOf<User>;";
            let fresh_file = LinearGuard::new(
                lower_file(fresh_src, Edition::Edition2024, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let file = LinearGuard::new(
                lower_file(src, Edition::Edition2024, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let view = file.view();

            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let u64_ty = resolver.arena.prim(PrimType::U64)?;
            let str_ty = resolver.arena.string()?;
            let bool_ty = resolver.arena.prim(PrimType::Bool)?;
            let opt_str_ty = resolver.arena.option_of(str_ty)?;

            let user_ty = resolver
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("id", u64_ty),
                        FieldDesc::pub_field("email", str_ty),
                        FieldDesc::private_field("password", str_ty),
                        FieldDesc::pub_field("active", bool_ty),
                    ],
                )?;

            let aliases = ComptimeAliasView::new(view)?;
            // 1. `type PublicUser = Omit<User, "password">;`
            let public_user = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(0))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(public_user.field_count, 3);
            assert_eq!(public_user.slab.file.item_name_text(0), "PublicUser");
            assert_eq!(public_user.slab.file.item_name_text(1), "id");
            assert_eq!(public_user.slab.file.item_name_text(2), "email");
            assert_eq!(public_user.slab.file.item_name_text(3), "active");

            // 2. `type UserPatch = Partial<User>;`
            let user_patch = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(1))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(user_patch.field_count, 4);
            assert_eq!(user_patch.slab.file.item_name_text(0), "UserPatch");

            // 3. `type UserId = FieldType<User, "id">;`
            let user_id = LinearGuard::new(
                aliases.resolve_type_expr_alias(&mut resolver, ItemIdx(2))?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(
                &*user_id,
                ResolvedComptimeType::FieldType(f) if f.ty == u64_ty && f.field_name.kept() == "id"
            ));

            // 4. `type UserSummary = Pick<User, "id", "email">;`
            let summary = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(3))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(summary.field_count, 2);
            assert_eq!(summary.slab.file.item_name_text(1), "id");
            assert_eq!(summary.slab.file.item_name_text(2), "email");

            // 5. `type UserFull = Required<Partial<User>>;` -> exact structural inverse of Partial!
            let full = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(4))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(full.field_count, 4);
            assert!(resolver.arena.structurally_equal_fields(full.ty, user_ty));

            // 6. `type UserKeys = KeyOf<User>;` -> compact 1-byte #[repr(u8)] enum.
            let keys = LinearGuard::new(
                aliases.resolve_type_expr_alias(&mut resolver, ItemIdx(5))?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(
                &*keys,
                ResolvedComptimeType::KeyOfEnum(en)
                    if en.repr == EnumRepr::U8 && en.variant_count == 4
            ));

            // 7. Indexed access `User["email"]`, chained `Partial<User>["email"]`, and alias
            //    chaining `UserPatch["email"]` + `Required<UserPatch>` + `Pick<User, ["id", "email"]>`.
            let indexed_email = LinearGuard::new(
                resolver
                    .eval_type_expr("UserEmail", "User[\"email\"]", Edition::Edition2024, ext)?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(
                &*indexed_email,
                ResolvedComptimeType::FieldType(f) if f.ty == str_ty
            ));

            let partial_email = LinearGuard::new(
                resolver
                    .eval_type_expr(
                        "PatchEmail",
                        "Partial<User>[\"email\"]",
                        Edition::Edition2024,
                        ext,
                    )?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(
                &*partial_email,
                ResolvedComptimeType::FieldType(f) if f.ty == opt_str_ty
            ));

            let alias_req = LinearGuard::new(
                resolver
                    .eval_required("RestoredUser", "UserPatch", Edition::Edition2024, ext)?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert!(resolver.arena.structurally_equal_fields(alias_req.ty, user_ty));

            let bracket_pick = LinearGuard::new(
                resolver
                    .eval_type_expr(
                        "BracketPick",
                        "Pick<User, [\"id\", \"email\"]>",
                        Edition::Edition2024,
                        ext,
                    )?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(
                &*bracket_pick,
                ResolvedComptimeType::Struct(s) if s.field_count == 2 && s.cache_hit
            ));

            // 8. Misspelled key `"emial"` rejected with diagnostic suggesting `"email"`.
            let typo = failure(resolver
                .eval_type_expr("BadField", "User[\"emial\"]", Edition::Edition2024, ext)
                .map(|r| r.drop_with(alloc)));
            assert!(matches!(
                typo,
                ComptimeTypeError::Synthesis(TypeSynthesisError::UnknownFieldKey {
                    suggestion: Some(hint),
                    ..
                }) if hint.kept() == "email"
            ));

            // 9. Comments inside RHS, >64-byte alias names, non-leaking failed `resolve_type_alias`,
            //    and unbalanced delimiter rejection.
            let commented = LinearGuard::new(
                resolver
                    .eval_type_expr(
                        "CommentedPublicUser",
                        "Omit<User, /* secret */ \"password\">",
                        Edition::Edition2024,
                        ext,
                    )?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(&*commented, ResolvedComptimeType::Struct(s) if s.field_count == 3));

            let long_alias =
                "VeryLongPublicUserAliasNameExceedingSixtyFourBytesToProveNoTruncationHappens";
            let long_res = LinearGuard::new(
                resolver
                    .eval_omit(long_alias, "User", &["password"], Edition::Edition2024, ext)?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            let long_email = resolver
                .eval_field_type(long_alias, "email", ext)?;
            assert_eq!(long_email.ty, str_ty);

            // `resolve_type_alias` on `type UserKeys = KeyOf<User>;` returns ExpectedStructResult
            // and must NOT register `"UserKeys"` as an alias on error.
            let non_struct_err =
                failure(resolver.resolve_type_alias(fresh_file.view(), ItemIdx(0)).map(|r| r.drop_with(alloc)));
            assert!(matches!(non_struct_err, ComptimeTypeError::ExpectedStructResult { .. }));
            assert!(resolver.lookup_target_ty("LeakedCheckKeys").is_none());

            // Malformed unbalanced delimiters return InvalidTypeExpr, not TargetNotReflectable.
            let bad_delim = failure(resolver
                .eval_type_expr(
                    "BadDelim",
                    "User)>[\"id\"]",
                    Edition::Edition2024,
                    ext,
                )
                .map(|r| r.drop_with(alloc)));
            assert!(matches!(bad_delim, ComptimeTypeError::InvalidTypeExpr { .. }));

            // 10. Plain Rust (`Extensions::NONE`) strictly rejected.
            let plain_err = failure(resolver
                .eval_type_expr(
                    "PlainOmit",
                    "Omit<User, \"password\">",
                    Edition::Edition2024,
                    Extensions::NONE,
                )
                .map(|r| r.drop_with(alloc)));
            assert!(matches!(plain_err, ComptimeTypeError::RequiresBlazeEdition));
        }
        Ok(())
    }

    #[test]
    fn type_position_borrowed_borrowed_except_and_archived_end_to_end() -> Result<(), ComptimeTypeError> {
        let alloc = test_alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            type BorrowedPacket<'a> = Borrowed<'a, Packet>;
            type HybridPacket<'a> = BorrowedExcept<'a, Packet, "host">;
            type WirePacket = Archived<Packet>;
        "#;

        with alloc = alloc {
            let file = LinearGuard::new(
                lower_file(src, Edition::Edition2024, ext).map_err(lowering_error)?,
                move |r: blaze_zir::ZirFile| r.drop_with(alloc),
            );
            let view = file.view();

            let mut resolver = LinearGuard::new(
                ComptimeTypeResolver::with_builtins()?,
                move |r: ComptimeTypeResolver| r.drop_with(alloc),
            );
            let str_owned = resolver.arena.string()?;
            let u16_ty = resolver.arena.prim(PrimType::U16)?;
            let u32_ty = resolver.arena.prim(PrimType::U32)?;
            let u64_ty = resolver.arena.prim(PrimType::U64)?;
            let vec_u32 = resolver.arena.vec_of(u32_ty)?;
            let box_u64 = resolver.arena.box_of(u64_ty)?;

            resolver
                .arena
                .register_source_struct(
                    "Packet",
                    TypeKey::of_named("net::Packet"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("host", str_owned),
                        FieldDesc::pub_field("path", str_owned),
                        FieldDesc::pub_field("ids", vec_u32),
                        FieldDesc::pub_field("payload", box_u64),
                        FieldDesc::pub_field("port", u16_ty),
                    ],
                )?;

            let prim_str = resolver.arena.prim(PrimType::Str)?;
            let ref_str = resolver.arena.ref_of(false, prim_str)?;
            let slice_u32 = resolver.arena.slice_of(u32_ty)?;
            let ref_slice_u32 = resolver.arena.ref_of(false, slice_u32)?;
            let ref_u64 = resolver.arena.ref_of(false, u64_ty)?;

            let aliases = ComptimeAliasView::new(view)?;
            // 1. `type BorrowedPacket<'a> = Borrowed<'a, Packet>;`
            let borrowed = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(0))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(borrowed.field_count, 5);
            assert_eq!(borrowed.slab.file.item_name_text(0), "BorrowedPacket");
            let b_entry = *resolver.arena.get_synthesized(borrowed.struct_key).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            let b_fields = resolver.arena.synthesized_fields(&b_entry);
            assert_eq!(b_fields[0].ty, ref_str);
            assert_eq!(b_fields[1].ty, ref_str);
            assert_eq!(b_fields[2].ty, ref_slice_u32);
            assert_eq!(b_fields[3].ty, ref_u64);
            assert_eq!(b_fields[4].ty, u16_ty);

            // 2. `type HybridPacket<'a> = BorrowedExcept<'a, Packet, "host">;`
            let hybrid = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(1))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(hybrid.field_count, 5);
            let h_entry = *resolver.arena.get_synthesized(hybrid.struct_key).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            let h_fields = resolver.arena.synthesized_fields(&h_entry);
            assert_eq!(h_fields[0].ty, str_owned);
            assert_eq!(h_fields[1].ty, ref_str);
            assert_eq!(h_fields[2].ty, ref_slice_u32);
            assert_eq!(h_fields[3].ty, ref_u64);
            assert_eq!(h_fields[4].ty, u16_ty);

            // Bracketed key-list form produces the exact same cached struct key.
            let hybrid_bracket = LinearGuard::new(
                resolver
                    .eval_type_expr(
                        "HybridPacketBracket",
                        "BorrowedExcept<'a, Packet, [\"host\"]>",
                        Edition::Edition2024,
                        ext,
                    )?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(
                &*hybrid_bracket,
                ResolvedComptimeType::Struct(s)
                    if s.field_count == 5 && s.cache_hit && s.struct_key == hybrid.struct_key
            ));

            // 3. `type WirePacket = Archived<Packet>;`
            let archived = LinearGuard::new(
                aliases.resolve_type_alias(&mut resolver, ItemIdx(2))?,
                move |r: ResolvedComptimeStruct| r.drop_with(alloc),
            );
            assert_eq!(archived.field_count, 5);
            let a_entry = *resolver.arena.get_synthesized(archived.struct_key).ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
            assert_eq!(a_entry.repr, StructRepr::Wire);
            let rel_str = resolver
                .arena
                .named(TypeKey::of_named("bstd::archive::RelStr"), "RelStr")?;
            let le_u16 = resolver
                .arena
                .named(TypeKey::of_named("bstd::archive::LeU16"), "LeU16")?;
            let le_u32 = resolver
                .arena
                .named(TypeKey::of_named("bstd::archive::LeU32"), "LeU32")?;
            let le_u64 = resolver
                .arena
                .named(TypeKey::of_named("bstd::archive::LeU64"), "LeU64")?;
            let rel_slice_u32 = resolver
                .arena
                .generic_app(TypeKey::of_named("bstd::archive::RelSlice"), "RelSlice", &[le_u32])?;
            let rel_ptr_u64 = resolver
                .arena
                .generic_app(TypeKey::of_named("bstd::archive::RelPtr"), "RelPtr", &[le_u64])?;
            let a_fields = resolver.arena.synthesized_fields(&a_entry);
            assert_eq!(a_fields[0].ty, rel_str);
            assert_eq!(a_fields[1].ty, rel_str);
            assert_eq!(a_fields[2].ty, rel_slice_u32);
            assert_eq!(a_fields[3].ty, rel_ptr_u64);
            assert_eq!(a_fields[4].ty, le_u16);

            // 4. Chained indexed access on Borrowed / BorrowedExcept / Archived.
            let archived_port = LinearGuard::new(
                resolver
                    .eval_type_expr(
                        "ArchivedPort",
                        "Archived<Packet>[\"port\"]",
                        Edition::Edition2024,
                        ext,
                    )?,
                move |r: ResolvedComptimeType| r.drop_with(alloc),
            );
            assert!(matches!(
                &*archived_port,
                ResolvedComptimeType::FieldType(f) if f.ty == le_u16
            ));

            // 5. Unknown key in BorrowedExcept refused cleanly with typo suggestion.
            let bad_key = failure(resolver
                .eval_type_expr(
                    "BadHybrid",
                    "BorrowedExcept<'a, Packet, [\"hots\"]>",
                    Edition::Edition2024,
                    ext,
                )
                .map(|r| r.drop_with(alloc)));
            assert!(matches!(
                bad_key,
                ComptimeTypeError::Synthesis(TypeSynthesisError::UnknownFieldKey {
                    suggestion: Some(hint),
                    ..
                }) if hint.kept() == "host"
            ));

            // 6. Malformed lifetime refused cleanly.
            let bad_lt = failure(resolver
                .eval_type_expr(
                    "BadLifetime",
                    "Borrowed<not_a_lifetime, Packet>",
                    Edition::Edition2024,
                    ext,
                )
                .map(|r| r.drop_with(alloc)));
            assert!(matches!(
                bad_lt,
                ComptimeTypeError::Synthesis(TypeSynthesisError::InvalidLifetime { .. })
            ));

            // 7. Plain Rust (`Extensions::NONE`) strictly rejected.
            let plain_err = failure(resolver
                .eval_type_expr(
                    "PlainArchived",
                    "Archived<Packet>",
                    Edition::Edition2024,
                    Extensions::NONE,
                )
                .map(|r| r.drop_with(alloc)));
            assert!(matches!(plain_err, ComptimeTypeError::RequiresBlazeEdition));
        }
        Ok(())
    }
}

#[cfg(test)]
mod generic_tests {
    use super::{ComptimeArg, ComptimeParam, LinearConstError, Ty, TyCx, USIZE,
        instantiate_array_ty, normalize_array_len_expr};
    use blaze_own::testing::heap;
    use blaze_ty::{ComptimeValue, PtrBytes, TargetLayout};
    use crate::{BinOp, Expr, ItemKey, fixture::Bb};
    use edition::{BlazeEdition, Edition, PackageEdition};

    #[test]
    fn evaluated_const_and_comptime_share_typed_arguments() {
        let mut cx = TyCx::new_in(heap().alloc());
        let edition = PackageEdition { syntax: Edition::Edition2024, blaze: Some(BlazeEdition::LATEST) };
        let pair = cx.tys.tuple_of(&[Ty::BOOL, Ty::BOOL]);
        for ty in [USIZE, pair] {
            let arg = ComptimeArg::Value(ComptimeValue { ty, bits: 1 });
            let old = ComptimeParam::Const(ty).check(edition, arg);
            let new = ComptimeParam::Comptime(ty).check(edition, arg);
            assert_eq!(old, Some(arg));
            assert_eq!(old, new);
            let kind = arg.to_arg_kind(&mut cx);
            assert_eq!(ComptimeArg::from_arg_kind(&cx, kind), new);
            assert_eq!(ComptimeParam::Type.check(edition, arg), None);
            assert_eq!(ComptimeParam::Comptime(Ty::CHAR).check(edition, arg), None);
            assert_eq!(ComptimeParam::Const(ty).check(PackageEdition { blaze: None, ..edition }, arg), None);
        }
        let arg = ComptimeArg::Type(pair);
        assert_eq!(ComptimeParam::Type.check(edition, arg), Some(arg));
    }

    #[test]
    fn sums_share_arrays_before_and_after_substitution() -> Result<(), crate::CheckError> {
        let alloc = heap().alloc();
        let mut b = Bb::new();
        let n = b.path(&["N"]);
        let m = b.path(&["M"]);
        let nm = b.bin(BinOp::Add, n, m);
        let mn = b.bin(BinOp::Add, m, n);
        let one = b.int_valued(None, 1);
        let two = b.int_valued(None, 2);
        let three = b.int_valued(None, 3);
        let plus_one = b.bin(BinOp::Add, n, one);
        let paren = b.e(Expr::Paren(plus_one));
        let nested = b.bin(BinOp::Add, paren, two);
        let flat = b.bin(BinOp::Add, n, three);
        let mut body = b.view(ItemKey(1), flat);
        body.blaze_edition = Some(BlazeEdition::LATEST);
        let resolve = |id| if id == n { Some(0) } else if id == m { Some(1) } else { None };
        let mut cx = TyCx::new_in(alloc);
        let def = cx.tys.def(blaze_id::ItemKey(blaze_id::ContentId([2; 32])));
        let target = TargetLayout::new(PtrBytes::B4);
        let value = |bits| Some(ComptimeArg::Value(ComptimeValue { ty: USIZE, bits }));
        for (lhs, rhs, expected) in [(nm, mn, 9), (nested, flat, 7)] {
            let a = normalize_array_len_expr(&body, lhs, resolve, alloc)?;
            let b = normalize_array_len_expr(&body, rhs, resolve, alloc)?;
            let (Some(a), Some(b)) = (a, b) else { return Err(crate::CheckError::Unported("usize sum")) };
            assert_eq!(a, b);
            let x = instantiate_array_ty(&mut cx, Ty::BOOL, def, &a, target, |_| None);
            let y = instantiate_array_ty(&mut cx, Ty::BOOL, def, &b, target, |_| None);
            assert!(matches!(x, Ok(Some(_))));
            assert_eq!(x, y);
            let concrete = cx.tys.array_n(Ty::BOOL, expected);
            for len in [&a, &b] {
                let array = instantiate_array_ty(&mut cx, Ty::BOOL, def, len, target, |i| value(4 + u128::from(i)));
                assert_eq!(array, Ok(Some(concrete)));
                assert_eq!(instantiate_array_ty(&mut cx, Ty::BOOL, def, len, target,
                    |_| value(u128::from(u32::MAX))), Err(LinearConstError::Overflow));
            }
        }
        Ok(())
    }
}
