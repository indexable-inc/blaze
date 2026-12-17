//! Comptime structural type evaluation (`comptime fn(T: Type) -> Type`) integrated with
//! `blaze-consteval`'s content-addressed [`RecordKey`] cache (Rule 21, Rule 65).
//!
//! Struct transforms probe the record index before synthesis. Explicit descriptors
//! and KeyOf validate arena metadata before consulting their records.

pub use blaze_air::consteval_host::{
    AirBodyProvider, COMPTIME_ARGS_HASH_DOMAIN, CachedComptimeType, ComptimeArgVal, ComptimeEvalError,
    ComptimeEvalLimits, ComptimeTypeExpr as AirTypeExpr, ComptimeTypeKey, ConstEvalHost,
    comptime_invocation_key, eval_comptime_type_fn, eval_comptime_type_only, hash_comptime_type_args,
};
pub use blaze_air::consteval_host::{ComptimeArgVal as ConstVal, StructTransformKind as StructTransform};
pub use blaze_typeck::comptime_types::AirComptimeEvaluatorHook as ConstevalTypeHook;
use blaze_comptime::{
    ComptimeType, ComptimeTypeArena, EnumDesc, EnumRepr, EnumVariantDesc, FieldDesc, FieldVis,
    MAX_CYCLE_DEPTH, MAX_CYCLE_VISITS, MAX_SYNTHESIZED_FIELDS,
    StructDesc, StructRepr, SynthesizedEnumKey, SynthesizedStructKey, TypeExprKind, TypeKey,
    TypeSynthesisError, archived_fn_key, borrowed_except_fn_key, borrowed_fn_key, diff_fn_key,
    key_of_fn_key, omit_fn_key, partial_fn_key, pick_fn_key, required_fn_key, soa_columns_fn_key,
    synthesize_diff, synthesize_partial, synthesize_soa_columns,
};
use blaze_own::cap::Vec;
use crate::{host_count, host_index};
use blaze_hash::cap::{Entry, Map};
use blaze_ids::Hasher;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_ty::{ComptimeArg, ComptimeValue, IntTy, LinearConstExpr, TargetLayout, Ty, UintTy};
use blaze_typeck::ItemKey;

use crate::record::RecordKey;

/// Both parameter spellings share this identity within a type arena and parameter scope.
/// Keep aggregate contents and full type keys intact beyond the scalar ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnifiedComptimeArg<'a> {
    Type(Ty),
    Value(ComptimeValue),
    /// Canonical bytes of a string, byte sequence or struct in declaration order,
    /// without padding, host addresses or uninitialized bytes.
    Bytes { ty: Ty, bytes: &'a [u8] },
    TypeKey(TypeKey),
    /// A normalized array length with parameters still to substitute.
    Linear(&'a LinearConstExpr<'a>),
}

impl From<ComptimeArg> for UnifiedComptimeArg<'_> {
    fn from(arg: ComptimeArg) -> Self {
        match arg {
            ComptimeArg::Type(ty) => Self::Type(ty),
            ComptimeArg::Value(value) => Self::Value(value),
        }
    }
}

impl<'a> UnifiedComptimeArg<'a> {
    /// AIR type handles must be resolved by their owning arena. AIR integers are signed i128.
    pub fn from_air(arg: ComptimeArgVal<'a>, resolve: impl FnOnce(ComptimeType) -> Option<Ty>) -> Option<Self> {
        Some(match arg {
            ComptimeArgVal::Type(handle) => Self::Type(resolve(handle)?),
            ComptimeArgVal::Int(n) => Self::Value(ComptimeValue {
                ty: Ty::int(IntTy::I128),
                bits: u128::from_le_bytes(n.to_le_bytes()),
            }),
            ComptimeArgVal::Bool(b) => Self::Value(ComptimeValue { ty: Ty::BOOL, bits: u128::from(b) }),
            ComptimeArgVal::Str(s) => Self::Bytes { ty: Ty::STR, bytes: s.as_bytes() },
        })
    }

    /// Project only arguments represented losslessly by the type checker's scalar API.
    pub fn to_comptime_arg(self) -> Option<ComptimeArg> {
        match self {
            Self::Type(ty) => Some(ComptimeArg::Type(ty)),
            Self::Value(value) => Some(ComptimeArg::Value(value)),
            Self::Bytes { .. } | Self::TypeKey(_) | Self::Linear(_) => None,
        }
    }

    /// Cancellation can turn a symbolic length into an ordinary usize argument.
    pub fn array_len(expr: &'a LinearConstExpr<'a>, layout: TargetLayout) -> Result<Self, ConstExprError> {
        if expr.terms().is_empty() {
            Self::eval_array_len(expr, &[], layout)
        } else {
            Ok(Self::Linear(expr))
        }
    }

    /// LinearConstExpr represents an algebraic sum. Check the concrete target usize
    /// bound after substitution, before converting the result to an unsigned value.
    pub fn eval_array_len(
        expr: &LinearConstExpr<'_>,
        bindings: &[i128],
        layout: TargetLayout,
    ) -> Result<Self, ConstExprError> {
        let n = eval_normalized_const_expr(expr, bindings)?;
        if !layout.domain_fits_uint(n, n, UintTy::Usize) {
            return Err(ConstExprError::OutOfRange { value: n, layout });
        }
        Ok(Self::Value(ComptimeValue { ty: Ty::uint(UintTy::Usize), bits: n.unsigned_abs() }))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstExprError {
    MissingBinding { param: u32 },
    Overflow,
    OutOfRange { value: i128, layout: TargetLayout },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnifiedEvalError {
    Ineligible { callee: ItemKey },
    UnsupportedArgument { index: usize },
    Length(ConstExprError),
    Alloc(blaze_own::AllocFailure),
    Evaluation(ComptimeTypeError),
}

/// Substitute bindings indexed by parameter number into the canonical sum built by
/// [`LinearConstExpr::add`], [`LinearConstExpr::sub`] and [`LinearConstExpr::scale`].
pub fn eval_normalized_const_expr(expr: &LinearConstExpr<'_>, bindings: &[i128]) -> Result<i128, ConstExprError> {
    let mut sum = expr.offset();
    for term in expr.terms() {
        let &value = bindings.get(host_index(term.param))
            .ok_or(ConstExprError::MissingBinding { param: term.param })?;
        let product = term.coeff.checked_mul(value).ok_or(ConstExprError::Overflow)?;
        sum = sum.checked_add(product).ok_or(ConstExprError::Overflow)?;
    }
    Ok(sum)
}

/// Use the interpreter's edition, effect and capability checks for a function with a body.
pub fn is_comptime_evaluator(world: &impl crate::ConstWorld, caller: ItemKey, callee: ItemKey) -> bool {
    crate::call_kind(world, caller, callee) == crate::FnKind::Const
        && world.const_unstable_denied(caller, callee).is_none()
}

/// Domain separator for [`comptime_type_record_key`].
pub const COMPTIME_TYPE_RECORD_DOMAIN: &str = "blaze-consteval comptime-type 1";

fn record_prefix(fn_key: TypeKey, arg_count: usize) -> Hasher {
    let mut h = Hasher::new(COMPTIME_TYPE_RECORD_DOMAIN);
    h.update(&fn_key.0);
    // The record format uses 64 bits for counts on both 32- and 64-bit hosts.
    h.update(&host_count(arg_count).to_le_bytes());
    h
}

/// Computes the deterministic [`RecordKey`] for a `comptime fn(T: Type) -> Type` invocation from
/// its function key and argument type keys before evaluation runs (Rule 65).
pub fn comptime_type_record_key(fn_key: TypeKey, arg_keys: &[TypeKey]) -> RecordKey {
    let mut h = record_prefix(fn_key, arg_keys.len());
    for arg in arg_keys {
        h.update(&arg.0);
    }
    RecordKey(h.finish())
}

/// Deterministic output of evaluating a `comptime fn(T: Type) -> Type` call in `blaze-consteval`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ConstTypeEvalResult {
    /// Pre-evaluation [`RecordKey`] keying this comptime type call.
    pub record_key: RecordKey,
    /// Post-validation content-addressed [`SynthesizedStructKey`] covering fields and repr.
    pub struct_key: SynthesizedStructKey,
    /// Interned comptime type handle in [`ComptimeTypeEvaluator::arena`].
    pub ty: ComptimeType,
    /// Deterministic 128-bit `TypeId` fingerprint (low 16 bytes of [`SynthesizedStructKey`]).
    pub type_id_bits: u128,
    /// Number of synthesized fields.
    pub field_count: usize,
    /// `true` iff this evaluation was served directly from the [`RecordKey`] cache.
    pub cache_hit: bool,
}

/// Borrow lowered bodies without retaining arena-local handles between evaluations.
pub struct HostBodyAdapter<'a, P: ?Sized> {
    provider: &'a P,
}

impl<'a, P: AirBodyProvider + ?Sized> HostBodyAdapter<'a, P> {
    pub const fn new(provider: &'a P) -> Self {
        Self { provider }
    }
}

impl<P: AirBodyProvider + ?Sized> ConstEvalHost for HostBodyAdapter<'_, P> {
    fn comptime_type_expr<'a>(&'a self, function: TypeKey) -> Option<AirTypeExpr<'a>> {
        self.provider.comptime_type_expr(function)
    }
}

/// A lowered type-returning body. Only the selected branch is evaluated.
#[derive(Clone, Copy)]
pub enum ComptimeTypeExpr<'a> {
    /// Invoke another lowered body under its own specialization and the shared budget.
    Call { function: TypeKey, args: &'a [ConstVal<'a>], body: &'a Self },
    Arg(usize),
    Type(ComptimeType),
    If { condition_arg: usize, yes: &'a Self, no: &'a Self },
    Struct(StructDesc<'a>),
    Enum(EnumDesc<'a>),
    /// Compute each field type from the same argument environment.
    BuildStruct { repr: StructRepr, fields: &'a [(&'a str, FieldVis, Self)] },
    /// Each pair indexes the string name and integer discriminant in the arguments.
    BuildEnum { name: &'a str, repr: EnumRepr, variants: &'a [(usize, usize)] },
    Transform(StructTransform<'a>, &'a Self),
    KeyOf(&'a Self),
    Field(&'a Self, &'a str),
}

/// One step per argument, expression, literal descriptor member, selector and reflected field.
/// Computed struct fields are charged by their expressions alone.
/// The arena separately bounds recursive layout and synthesis walks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComptimeTypeLimits {
    pub fuel: usize,
    pub max_depth: usize,
}

impl Default for ComptimeTypeLimits {
    fn default() -> Self {
        Self { fuel: MAX_CYCLE_VISITS, max_depth: MAX_CYCLE_DEPTH }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComptimeTypeError {
    Cycle { function: TypeKey, args_digest: [u8; 32] },
    Synthesis(TypeSynthesisError),
    FuelExhausted,
    DepthExceeded { max_depth: usize },
    MissingArgument { index: usize },
    ExpectedType { index: usize },
    ExpectedBool { index: usize },
    ExpectedString { index: usize },
    ExpectedInteger { index: usize },
    InvalidDiscriminant { index: usize, value: i128 },
}

impl From<TypeSynthesisError> for ComptimeTypeError {
    fn from(error: TypeSynthesisError) -> Self {
        Self::Synthesis(error)
    }
}

impl ComptimeTypeLimits {
    fn spend(&mut self, count: usize) -> Result<(), ComptimeTypeError> {
        self.fuel = self.fuel.checked_sub(count).ok_or(ComptimeTypeError::FuelExhausted)?;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstEnumEvalResult {
    pub record_key: RecordKey,
    pub enum_key: SynthesizedEnumKey,
    pub ty: ComptimeType,
    pub type_id_bits: u128,
    pub variant_count: usize,
    pub cache_hit: bool,
}

#[derive(Clone, Copy)]
struct CachedEnum {
    key: SynthesizedEnumKey,
    ty: ComptimeType,
    variants: u32,
}

impl CachedEnum {
    fn result(self, record_key: RecordKey, cache_hit: bool) -> ConstEnumEvalResult {
        ConstEnumEvalResult {
            record_key,
            enum_key: self.key,
            ty: self.ty,
            type_id_bits: self.key.type_id_u128(),
            variant_count: host_index(self.variants),
            cache_hit,
        }
    }
}

fn check_fields(count: usize) -> Result<(), TypeSynthesisError> {
    if count > MAX_SYNTHESIZED_FIELDS {
        return Err(TypeSynthesisError::TooManyFields { count, max: MAX_SYNTHESIZED_FIELDS });
    }
    Ok(())
}

fn check_variants(repr: EnumRepr, count: usize) -> Result<(), TypeSynthesisError> {
    let max = repr.max_variants();
    if count > max {
        return Err(TypeSynthesisError::TooManyVariants { count, max });
    }
    Ok(())
}

/// Accumulate borrowed fields. The arena validates names, uniqueness and types at evaluation.
pub struct ComptimeStructBuilder<'a> {
    repr: StructRepr,
    fields: Vec<FieldDesc<'a>>,
}

impl<'a> ComptimeStructBuilder<'a> {
    pub const fn new(repr: StructRepr) -> Self {
        Self { repr, fields: Vec::new() }
    }

    pub fn push_field(&mut self, field: FieldDesc<'a>) -> Result<(), TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        check_fields(self.fields.len() + 1)?;
        self.fields.try_push(field).map_err(|r| TypeSynthesisError::from(r.why))
    }

    pub fn desc(&self) -> StructDesc<'_> {
        StructDesc::with_repr(self.fields.as_slice(), self.repr)
    }
}

impl DropWith<Alloc<'_>> for ComptimeStructBuilder<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.fields.drop_with(alloc);
    }
}

/// Unit variants retain their explicit discriminants and declaration order.
pub struct ComptimeEnumBuilder<'a> {
    name: &'a str,
    repr: EnumRepr,
    variants: Vec<EnumVariantDesc<'a>>,
}

impl<'a> ComptimeEnumBuilder<'a> {
    pub const fn new(name: &'a str, repr: EnumRepr) -> Self {
        Self { name, repr, variants: Vec::new() }
    }

    pub fn push_variant(&mut self, variant: EnumVariantDesc<'a>) -> Result<(), TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        check_variants(self.repr, self.variants.len() + 1)?;
        self.variants.try_push(variant).map_err(|r| TypeSynthesisError::from(r.why))
    }

    pub fn desc(&self) -> EnumDesc<'_> {
        EnumDesc::with_repr(self.name, self.repr, self.variants.as_slice())
    }
}

impl DropWith<Alloc<'_>> for ComptimeEnumBuilder<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.variants.drop_with(alloc);
    }
}

// Keep only the interned arena identity and descriptor metadata. The record key
// lives in the index, the fingerprint follows from the struct key, and hits are per call.
#[derive(Clone, Copy)]
struct CachedStruct {
    key: SynthesizedStructKey,
    ty: ComptimeType,
    fields: u32,
}

impl CachedStruct {
    fn result(self, record_key: RecordKey) -> ConstTypeEvalResult {
        ConstTypeEvalResult {
            record_key,
            struct_key: self.key,
            ty: self.ty,
            type_id_bits: self.key.type_id_u128(),
            field_count: host_index(self.fields),
            cache_hit: false,
        }
    }
}

/// Borrow the parent frame so every return path unwinds the active invocation.
struct Invocation<'a> {
    key: ComptimeTypeKey,
    parent: Option<&'a Invocation<'a>>,
}

/// Sans-IO, zero-stored-allocator comptime type evaluator over [`ComptimeTypeArena`] with
/// [`RecordKey`]-level memoization.
pub struct ComptimeTypeEvaluator {
    pub arena: ComptimeTypeArena,
    records: Map<RecordKey, CachedStruct>,
    enum_records: Map<RecordKey, CachedEnum>,
    record_cache_hits: u64,
}

impl ComptimeTypeEvaluator {
    /// Creates an empty evaluator with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            arena: ComptimeTypeArena::new(),
            records: Map::new(),
            enum_records: Map::new(),
            record_cache_hits: 0,
        }
    }

    /// Number of [`RecordKey`] memoization hits (Rule 23: directly testable).
    #[inline]
    pub const fn record_cache_hits(&self) -> u64 {
        self.record_cache_hits
    }

    /// Number of cached comptime type evaluation records stored.
    #[inline]
    pub fn record_count(&self) -> usize {
        self.records.len() + self.enum_records.len()
    }

    /// Looks up a previously evaluated result by its pre-computed [`RecordKey`].
    #[inline]
    pub fn get_record(&self, key: RecordKey) -> Option<ConstTypeEvalResult> {
        self.records.get(&key).map(|record| record.result(key))
    }

    fn cached(&mut self, key: RecordKey, cache_hit: bool) -> Option<ConstTypeEvalResult> {
        let mut hit = self.get_record(key)?;
        if cache_hit {
            self.record_cache_hits = self.record_cache_hits.saturating_add(1);
        }
        hit.cache_hit = cache_hit;
        Some(hit)
    }

    pub fn arena(&self) -> &ComptimeTypeArena {
        &self.arena
    }

    pub fn arena_mut(&mut self) -> &mut ComptimeTypeArena {
        &mut self.arena
    }

    fn type_key(&self, handle: ComptimeType, field_index: usize) -> Result<TypeKey, TypeSynthesisError> {
        self.arena.key_of(handle).ok_or(TypeSynthesisError::UnknownTypeHandle { field_index, handle })
    }

    fn descriptor_prefix(&self, function: TypeKey, args: &[ComptimeType]) -> Result<Hasher, TypeSynthesisError> {
        let mut h = record_prefix(function, args.len());
        for (index, &arg) in args.iter().enumerate() {
            h.update(&self.type_key(arg, index)?.0);
        }
        Ok(h)
    }

    pub fn eval_partial(
        &mut self, target: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::Partial)
    }

    pub fn eval_diff(
        &mut self, target: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::Diff)
    }

    pub fn eval_soa_columns(
        &mut self, target: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::SoaColumns)
    }

    pub fn eval_required(
        &mut self, target: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::Required)
    }

    pub fn eval_archived(
        &mut self, target: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::Archived)
    }

    pub fn eval_borrowed(
        &mut self, target: ComptimeType, lifetime: &str,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::Borrowed(lifetime))
    }

    pub fn eval_borrowed_except(
        &mut self, target: ComptimeType, lifetime: &str, keys: &[&str],
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::BorrowedExcept(lifetime, keys))
    }

    pub fn eval_pick(
        &mut self, target: ComptimeType, keys: &[&str],
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::Pick(keys))
    }

    pub fn eval_omit(
        &mut self, target: ComptimeType, keys: &[&str],
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.transform(target, StructTransform::Omit(keys))
    }

    fn transform(
        &mut self, target: ComptimeType, op: StructTransform<'_>,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let target_key = self.type_key(target, 0)?;
        let (function, keys): (TypeKey, &[&str]) = match op {
            StructTransform::Partial => (partial_fn_key(), &[]),
            StructTransform::Diff => (diff_fn_key(), &[]),
            StructTransform::SoaColumns => (soa_columns_fn_key(), &[]),
            StructTransform::Required => (required_fn_key(), &[]),
            StructTransform::Archived => (archived_fn_key(), &[]),
            StructTransform::Borrowed(lifetime) => (borrowed_fn_key(lifetime), &[]),
            StructTransform::BorrowedExcept(lifetime, keys) => (borrowed_except_fn_key(lifetime), keys),
            StructTransform::Pick(keys) => (pick_fn_key(), keys),
            StructTransform::Omit(keys) => (omit_fn_key(), keys),
        };
        check_fields(keys.len())?;
        // Length-prefix each selector. Pick order is significant, including on cache hits.
        let record_key = if keys.is_empty() {
            comptime_type_record_key(function, &[target_key])
        } else {
            let mut h = Hasher::new("blaze-consteval field selection 1");
            h.update(&function.0);
            h.update(&target_key.0);
            for key in keys {
                h.update(&host_count(key.len()).to_le_bytes());
                h.update(key.as_bytes());
            }
            RecordKey(h.finish())
        };
        // A named field can acquire reflected children without changing its TypeKey.
        // Recursive transforms must still validate that the cached output agrees.
        let recursive = matches!(op, StructTransform::Archived | StructTransform::Borrowed(_)
            | StructTransform::BorrowedExcept(..));
        if !recursive {
            if let Some(hit) = self.cached(record_key, true) {
                return Ok(hit);
            }
        }
        let ty = match op {
            StructTransform::Partial => synthesize_partial(&mut self.arena, target)?,
            StructTransform::Diff => synthesize_diff(&mut self.arena, target)?,
            StructTransform::SoaColumns => synthesize_soa_columns(&mut self.arena, target)?,
            StructTransform::Required => self.arena.required(target)?,
            StructTransform::Archived => self.arena.archived(target)?,
            StructTransform::Borrowed(lifetime) => self.arena.borrowed(target, lifetime)?,
            StructTransform::BorrowedExcept(lifetime, keys) => self.arena.borrowed_except(target, lifetime, keys)?,
            StructTransform::Pick(keys) => self.arena.pick(target, keys)?,
            StructTransform::Omit(keys) => self.arena.omit(target, keys)?,
        };
        if recursive {
            if let Some(mut hit) = self.get_record(record_key) {
                if hit.ty != ty {
                    return Err(TypeSynthesisError::ConflictingTypeKey { key: hit.struct_key.as_type_key() });
                }
                self.record_cache_hits = self.record_cache_hits.saturating_add(1);
                hit.cache_hit = true;
                return Ok(hit);
            }
        }
        self.record_synthesized(record_key, ty)
    }

    pub fn eval_struct_builder(
        &mut self, function: TypeKey, args: &[ComptimeType], builder: &ComptimeStructBuilder<'_>,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.eval_struct_from(function, args, builder.desc())
    }

    pub fn eval_struct_desc(
        &mut self, desc: StructDesc<'_>,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.eval_struct_from(TypeKey::of_named("blaze::comptime::struct_from"), &[], desc)
    }

    pub fn eval_struct_desc_with_key(
        &mut self, function: TypeKey, args: &[ComptimeType], desc: StructDesc<'_>,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.eval_struct_from(function, args, desc)
    }

    pub fn eval_enum_builder(
        &mut self, function: TypeKey, args: &[ComptimeType], builder: &ComptimeEnumBuilder<'_>,
    ) -> Result<ConstEnumEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.eval_enum_desc_with_key(function, args, builder.desc())
    }

    pub fn eval_enum_desc(
        &mut self, desc: EnumDesc<'_>,
    ) -> Result<ConstEnumEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        self.eval_enum_desc_with_key(TypeKey::of_named("blaze::comptime::enum_from"), &[], desc)
    }

    pub fn eval_enum_desc_with_key(
        &mut self, function: TypeKey, args: &[ComptimeType], desc: EnumDesc<'_>,
    ) -> Result<ConstEnumEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        check_variants(desc.repr, desc.variants.len())?;
        let h = self.descriptor_prefix(function, args)?;
        let ty = self.arena.enum_from(function, args, desc)?;
        self.record_enum(h, ty, true)
    }

    pub fn eval_key_of(
        &mut self, target: ComptimeType,
    ) -> Result<ConstEnumEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let h = self.descriptor_prefix(key_of_fn_key(), &[target])?;
        // Revalidate offsets even on hits. Named field types can gain layout information.
        let ty = self.arena.synthesize_key_of(target)?;
        self.record_enum(h, ty, false)
    }

    pub fn get_enum_record(&self, key: RecordKey) -> Option<ConstEnumEvalResult> {
        self.enum_records.get(&key).map(|record| record.result(key, false))
    }

    fn record_enum(
        &mut self, mut h: Hasher, ty: ComptimeType, explicit: bool,
    ) -> Result<ConstEnumEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let entry = self.arena.get_synthesized_enum_by_ty(ty)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: ty })?;
        if explicit {
            h.update(&entry.key.0);
        }
        let key = RecordKey(h.finish());
        let record = CachedEnum { key: entry.key, ty, variants: entry.variants_len };
        match self.enum_records.try_entry(key).map_err(|r| TypeSynthesisError::from(r.why))? {
            Entry::Vacant(slot) => {
                slot.insert(record);
                Ok(record.result(key, false))
            }
            Entry::Occupied(slot) => {
                let old = *slot.get();
                if old.key != record.key || old.ty != ty {
                    return Err(TypeSynthesisError::ConflictingTypeKey { key: record.key.as_type_key() });
                }
                self.record_cache_hits = self.record_cache_hits.saturating_add(1);
                Ok(old.result(key, true))
            }
        }
    }

    /// Invoke a resolved type function using its caller's bindings and target.
    /// The resolver maps type-checker types into this evaluator's arena.
    pub fn eval_unified_type_fn<'a>(
        &mut self, world: &impl crate::ConstWorld, caller: ItemKey, callee: ItemKey,
        function: TypeKey, args: &[UnifiedComptimeArg<'a>], bindings: &[i128],
        layout: TargetLayout, mut resolve: impl FnMut(Ty) -> Option<ComptimeType>,
        body: ComptimeTypeExpr<'a>, limits: ComptimeTypeLimits,
    ) -> Result<ConstVal<'a>, UnifiedEvalError> using alloc: Alloc<'_> {
        if !is_comptime_evaluator(world, caller, callee) {
            return Err(UnifiedEvalError::Ineligible { callee });
        }
        if args.len() > limits.fuel {
            return Err(UnifiedEvalError::Evaluation(ComptimeTypeError::FuelExhausted));
        }
        let mut values = LinearGuard::new(Vec::new(), move |v: Vec<ConstVal<'a>>| v.drop_with(alloc));
        for (index, &arg) in args.iter().enumerate() {
            let unsupported = UnifiedEvalError::UnsupportedArgument { index };
            let concrete = if let UnifiedComptimeArg::Linear(expr) = arg {
                UnifiedComptimeArg::eval_array_len(expr, bindings, layout).map_err(UnifiedEvalError::Length)?
            } else {
                arg
            };
            let value = match concrete {
                UnifiedComptimeArg::Type(ty) => ConstVal::Type(resolve(ty).ok_or(unsupported)?),
                UnifiedComptimeArg::Value(ComptimeValue { ty, bits }) if ty == Ty::BOOL && bits <= 1 =>
                    ConstVal::Bool(bits == 1),
                UnifiedComptimeArg::Value(ComptimeValue { ty, bits }) if ty == Ty::int(IntTy::I128) =>
                    ConstVal::Int(i128::from_le_bytes(bits.to_le_bytes())),
                UnifiedComptimeArg::Value(ComptimeValue { ty, bits }) if ty == Ty::uint(UintTy::Usize) => {
                    let value = i128::try_from(bits).map_err(|_| unsupported)?;
                    if !layout.domain_fits_uint(value, value, UintTy::Usize) {
                        return Err(UnifiedEvalError::Length(ConstExprError::OutOfRange { value, layout }));
                    }
                    ConstVal::Int(value)
                }
                UnifiedComptimeArg::Bytes { ty, bytes } if ty == Ty::STR =>
                    ConstVal::Str(core::str::from_utf8(bytes).map_err(|_| unsupported)?),
                UnifiedComptimeArg::Bytes { .. } | UnifiedComptimeArg::Value(_)
                | UnifiedComptimeArg::TypeKey(_) | UnifiedComptimeArg::Linear(_) => return Err(unsupported),
            };
            values.try_push(value).map_err(|err| UnifiedEvalError::Alloc(err.why))?;
        }
        self.eval_type_fn(function, values.as_slice(), body, limits).map_err(UnifiedEvalError::Evaluation)
    }

    /// Evaluate a lowered function with a shared budget. Specialize descriptor identities
    /// by argument content, never by arena-local handle numbers.
    pub fn eval_type_fn<'a>(
        &mut self, function: TypeKey, args: &[ConstVal<'a>], body: ComptimeTypeExpr<'a>,
        mut limits: ComptimeTypeLimits,
    ) -> Result<ConstVal<'a>, ComptimeTypeError> using alloc: Alloc<'_> {
        limits.max_depth = limits.max_depth.min(MAX_CYCLE_DEPTH);
        self.invoke(function, args, body, &mut limits, 0, None).map(ConstVal::Type)
    }

    fn invoke(
        &mut self, function: TypeKey, args: &[ConstVal<'_>], body: ComptimeTypeExpr<'_>,
        limits: &mut ComptimeTypeLimits, depth: usize, parent: Option<&Invocation<'_>>,
    ) -> Result<ComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        limits.spend(args.len())?;
        for (index, &arg) in args.iter().enumerate() {
            if let ConstVal::Type(ty) = arg {
                self.type_key(ty, index)?;
            }
        }
        let key = comptime_invocation_key(function, &self.arena, args);
        let mut ancestor = parent;
        while let Some(frame) = ancestor {
            if frame.key == key {
                return Err(ComptimeTypeError::Cycle { function, args_digest: key.comptime_args_digest });
            }
            ancestor = frame.parent;
        }
        self.eval_expr(&Invocation { key, parent }, args, body, limits, depth)
    }

    fn eval_expr(
        &mut self, frame: &Invocation<'_>, args: &[ConstVal<'_>], body: ComptimeTypeExpr<'_>,
        limits: &mut ComptimeTypeLimits, depth: usize,
    ) -> Result<ComptimeType, ComptimeTypeError> using alloc: Alloc<'_> {
        if depth >= limits.max_depth {
            return Err(ComptimeTypeError::DepthExceeded { max_depth: limits.max_depth });
        }
        limits.spend(1)?;
        let arg = |index: usize| args.get(index).copied().ok_or(ComptimeTypeError::MissingArgument { index });
        let instance = TypeKey(frame.key.comptime_args_digest);
        match body {
            ComptimeTypeExpr::Call { function, args, body } => {
                self.invoke(function, args, *body, limits, depth + 1, Some(frame))
            }
            ComptimeTypeExpr::Arg(index) => {
                let ConstVal::Type(ty) = arg(index)? else {
                    return Err(ComptimeTypeError::ExpectedType { index });
                };
                Ok(ty)
            }
            ComptimeTypeExpr::Type(ty) => {
                self.type_key(ty, 0)?;
                Ok(ty)
            }
            ComptimeTypeExpr::If { condition_arg, yes, no } => {
                let ConstVal::Bool(test) = arg(condition_arg)? else {
                    return Err(ComptimeTypeError::ExpectedBool { index: condition_arg });
                };
                self.eval_expr(frame, args, if test { *yes } else { *no }, limits, depth + 1)
            }
            ComptimeTypeExpr::Struct(desc) => {
                limits.spend(desc.fields.len())?;
                Ok(self.eval_struct_from(instance, &[], desc)?.ty)
            }
            ComptimeTypeExpr::Enum(desc) => {
                limits.spend(desc.variants.len())?;
                Ok(self.eval_enum_desc_with_key(instance, &[], desc)?.ty)
            }
            ComptimeTypeExpr::BuildStruct { repr, fields } => {
                check_fields(fields.len())?;
                let mut builder = LinearGuard::new(ComptimeStructBuilder::new(repr), move |b| b.drop_with(alloc));
                for &(name, vis, field) in fields {
                    let ty = self.eval_expr(frame, args, field, limits, depth + 1)?;
                    builder.push_field(FieldDesc::new(name, ty, vis))?;
                }
                Ok(self.eval_struct_builder(instance, &[], &builder)?.ty)
            }
            ComptimeTypeExpr::BuildEnum { name, repr, variants } => {
                check_variants(repr, variants.len())?;
                limits.spend(variants.len())?;
                let mut builder = LinearGuard::new(ComptimeEnumBuilder::new(name, repr), move |b| b.drop_with(alloc));
                for &(name_index, index) in variants {
                    let ConstVal::Str(name) = arg(name_index)? else {
                        return Err(ComptimeTypeError::ExpectedString { index: name_index });
                    };
                    let ConstVal::Int(value) = arg(index)? else {
                        return Err(ComptimeTypeError::ExpectedInteger { index });
                    };
                    let Ok(tag) = u16::try_from(value) else {
                        return Err(ComptimeTypeError::InvalidDiscriminant { index, value });
                    };
                    if tag > repr.max_discriminant() {
                        return Err(ComptimeTypeError::InvalidDiscriminant { index, value });
                    }
                    builder.push_variant(EnumVariantDesc::unit(name, tag))?;
                }
                Ok(self.eval_enum_builder(instance, &[], &builder)?.ty)
            }
            ComptimeTypeExpr::Transform(op, inner) => {
                let ty = self.eval_expr(frame, args, *inner, limits, depth + 1)?;
                limits.spend(self.arena.fields_of(ty).map_or(0, |fields| fields.len()))?;
                if let StructTransform::Pick(keys) | StructTransform::Omit(keys)
                    | StructTransform::BorrowedExcept(_, keys) = op
                {
                    limits.spend(keys.len())?;
                }
                Ok(self.transform(ty, op)?.ty)
            }
            ComptimeTypeExpr::KeyOf(inner) => {
                let ty = self.eval_expr(frame, args, *inner, limits, depth + 1)?;
                limits.spend(self.arena.fields_of(ty).map_or(0, |fields| fields.len()))?;
                Ok(self.eval_key_of(ty)?.ty)
            }
            ComptimeTypeExpr::Field(inner, name) => {
                let ty = self.eval_expr(frame, args, *inner, limits, depth + 1)?;
                limits.spend(self.arena.fields_of(ty).map_or(0, |fields| fields.len()))?;
                Ok(self.arena.field_type(ty, name)?)
            }
        }
    }

    /// Evaluates an explicit `Type::struct_from(desc)` call directly under `(fn_key, arg_types)`.
    ///
    /// Derives the [`RecordKey`] from `(fn_key, arg_types, synth_key)` so distinct descriptors
    /// under the same `(fn_key, arg_types)` never share a record key or alias in [`Self::get_record`].
    pub fn eval_struct_from(
        &mut self,
        fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: StructDesc<'_>,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let mut h = self.descriptor_prefix(fn_key, arg_types)?;
        let hits_before = self.arena.cache_hits();
        let synth_ty = self.arena.struct_from(fn_key, arg_types, desc)?;
        let cache_hit = self.arena.cache_hits() > hits_before;

        let Some(TypeExprKind::Synthesized(key)) = self.arena.kind_of(synth_ty) else {
            return Err(TypeSynthesisError::NotAStruct { ty: synth_ty });
        };
        h.update(&key.0);
        let rec_key = RecordKey(h.finish());
        if let Some(hit) = self.cached(rec_key, cache_hit) {
            return Ok(hit);
        }
        self.record_synthesized(rec_key, synth_ty)
    }

    fn record_synthesized(
        &mut self,
        record_key: RecordKey,
        synth_ty: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let entry = self
            .arena
            .get_synthesized_by_ty(synth_ty)
            .ok_or(TypeSynthesisError::NotAStruct { ty: synth_ty })?;
        let record = CachedStruct { key: entry.key, ty: synth_ty, fields: entry.fields_len };
        match self.records.try_entry(record_key).map_err(|r| TypeSynthesisError::from(r.why))? {
            Entry::Vacant(slot) => {
                slot.insert(record);
            }
            Entry::Occupied(_) => return Err(TypeSynthesisError::ConflictingTypeKey { key: record.key.as_type_key() }),
        }
        Ok(record.result(record_key))
    }
}

impl Default for ComptimeTypeEvaluator {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl DropWith<Alloc<'_>> for ComptimeTypeEvaluator {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.arena.drop_with(alloc);
        self.records.drop_with(alloc);
        self.enum_records.drop_with(alloc);
    }
}

#[cfg(test)]
mod tests {
    use super::{ConstExprError, UnifiedComptimeArg, UnifiedEvalError, eval_normalized_const_expr, is_comptime_evaluator};
    use super::{
        AirBodyProvider, AirTypeExpr, CachedComptimeType, ComptimeEnumBuilder, ComptimeEvalLimits,
        ComptimeStructBuilder, ComptimeType, ComptimeTypeArena, ComptimeTypeError,
        ComptimeTypeEvaluator, ComptimeTypeExpr, ComptimeTypeKey, ComptimeTypeLimits,
        ConstEnumEvalResult, ConstEvalHost, ConstTypeEvalResult, ConstVal, ConstevalTypeHook,
        DropWith, EnumDesc, EnumRepr, EnumVariantDesc, FieldDesc, FieldVis, Hasher, HostBodyAdapter,
        LinearGuard, MAX_SYNTHESIZED_FIELDS, RecordKey, StructDesc, StructRepr, StructTransform,
        TypeKey, TypeSynthesisError, comptime_invocation_key, comptime_type_record_key,
        hash_comptime_type_args, key_of_fn_key,
    };
    use blaze_comptime::PrimType;
    use blaze_typeck::comptime_types::{
        self as tc, ComptimeEvalFailure as Failure, ComptimeTypeEvaluatorHook,
    };
    use blaze_zir::{Edition, Extensions};
    use blaze_ty::{
        ComptimeArg, ComptimeValue, IntTy, LinearConstError, LinearConstExpr, PtrBytes, TargetLayout,
        Ty, TyCx, UintTy,
    };

    #[test]
    fn const_and_comptime_share_typed_arguments() {
        let mut cx = TyCx::new_in(blaze_own::testing::heap().alloc());
        let handle = ComptimeType(37);
        let resolve = |ty: ComptimeType| (ty == handle).then_some(Ty::CHAR);
        for (air, typed) in [
            (ConstVal::Type(handle), ComptimeArg::Type(Ty::CHAR)),
            (ConstVal::Int(-1), ComptimeArg::Value(ComptimeValue { ty: Ty::int(IntTy::I128), bits: u128::MAX })),
            (ConstVal::Bool(true), ComptimeArg::Value(ComptimeValue { ty: Ty::BOOL, bits: 1 })),
        ] {
            let arg = typed.to_arg_kind(&mut cx);
            let legacy = ComptimeArg::from_arg_kind(&cx, arg).map(UnifiedComptimeArg::from);
            assert_eq!(UnifiedComptimeArg::from_air(air, resolve), legacy);
            assert_eq!(legacy.and_then(UnifiedComptimeArg::to_comptime_arg), Some(typed));
        }
        assert_eq!(UnifiedComptimeArg::from_air(ConstVal::Type(handle), |_| None), None);
        let ch = ComptimeArg::Value(ComptimeValue { ty: Ty::CHAR, bits: u128::from(u32::from('λ')) });
        assert_eq!(UnifiedComptimeArg::from(ch).to_comptime_arg(), Some(ch));
        let bytes = "λ".as_bytes();
        let text = UnifiedComptimeArg::Bytes { ty: Ty::STR, bytes };
        assert_eq!(UnifiedComptimeArg::from_air(ConstVal::Str("λ"), resolve), Some(text));
        let pair = cx.tys.tuple_of(&[Ty::uint(UintTy::U8), Ty::uint(UintTy::U8)]);
        let fields = UnifiedComptimeArg::Bytes { ty: pair, bytes };
        assert_ne!(fields, text);
        assert_eq!(fields.to_comptime_arg(), None);
        assert_eq!(UnifiedComptimeArg::TypeKey(TypeKey::of_named("app::Pair")).to_comptime_arg(), None);
    }

    #[test]
    fn normalized_lengths_share_identity_and_substitute() -> Result<(), LinearConstError> {
        let alloc = blaze_own::testing::heap().alloc();
        let n = LinearConstExpr::param(0, alloc)?;
        let m = LinearConstExpr::param(1, alloc)?;
        let c = |value| LinearConstExpr::constant(value, alloc);
        let layout = TargetLayout::new(PtrBytes::B4);
        let sum = n.add(&m)?;
        assert_eq!(UnifiedComptimeArg::array_len(&sum, layout), UnifiedComptimeArg::array_len(&m.add(&n)?, layout));
        assert_eq!(n.add(&c(1))?.add(&c(2))?, n.add(&c(3))?);
        let seven = UnifiedComptimeArg::from(ComptimeArg::Value(ComptimeValue { ty: Ty::uint(UintTy::Usize), bits: 7 }));
        assert_eq!(UnifiedComptimeArg::eval_array_len(&sum, &[2, 5], layout), Ok(seven));
        assert_eq!(UnifiedComptimeArg::array_len(&n.sub(&n)?.add(&c(7))?, layout), Ok(seven));
        assert_eq!(eval_normalized_const_expr(&m.sub(&n)?.scale(3)?, &[2, 5]), Ok(9));
        assert_eq!(eval_normalized_const_expr(&sum, &[2]), Err(ConstExprError::MissingBinding { param: 1 }));
        assert_eq!(eval_normalized_const_expr(&sum, &[i128::MAX, 1]), Err(ConstExprError::Overflow));
        assert_eq!(eval_normalized_const_expr(&n.scale(2)?, &[i128::MAX]), Err(ConstExprError::Overflow));
        let wide = TargetLayout::new(PtrBytes::B8);
        let large = 1_i128 << 32;
        for value in [-1, large] {
            assert_eq!(UnifiedComptimeArg::eval_array_len(&n, &[value], layout),
                Err(ConstExprError::OutOfRange { value, layout }));
        }
        assert_eq!(UnifiedComptimeArg::array_len(&c(large), wide),
            Ok(UnifiedComptimeArg::Value(ComptimeValue { ty: Ty::uint(UintTy::Usize), bits: 1_u128 << 32 })));
        Ok(())
    }

    #[test]
    fn unified_type_calls_check_purity_and_target_overflow() -> Result<(), LinearConstError> {
        let mut world = crate::fixture::World::new();
        let caller = world.konst("N", "u32", "7");
        let plain = world.plain_fn("plain", &[], "u32", "{ 7 }");
        let marked = world.const_fn("marked", &[], "u32", "{ 7 }");
        let alloc = blaze_own::testing::heap().alloc();
        let expr = LinearConstExpr::param(0, alloc)?.add(&LinearConstExpr::constant(1, alloc))?;
        let args = [UnifiedComptimeArg::Linear(&expr)];
        let narrow = TargetLayout::new(PtrBytes::B4);
        let wide = TargetLayout::new(PtrBytes::B8);
        let value = i128::from(u32::MAX) + 1;
        with alloc = alloc {
            let mut eval = LinearGuard::new(ComptimeTypeEvaluator::new(), move |e: ComptimeTypeEvaluator| e.drop_with(alloc));
            let function = TypeKey::of_named("app::Sized");
            let body = ComptimeTypeExpr::Struct(StructDesc::rust(&[]));
            let limits = ComptimeTypeLimits::default();
            let mut call = |callee, layout| eval.eval_unified_type_fn(
                &world, caller, callee, function, &args, &[i128::from(u32::MAX)], layout, |_| None, body, limits,
            );
            assert_eq!(call(plain, wide), Err(UnifiedEvalError::Ineligible { callee: plain }));
            assert_eq!(call(marked, narrow), Err(UnifiedEvalError::Length(
                ConstExprError::OutOfRange { value, layout: narrow },
            )));
            let result = call(marked, wide);
            assert!(matches!(result, Ok(ConstVal::Type(_))));
            assert_eq!(result, eval.eval_type_fn(function, &[ConstVal::Int(value)], body, limits)
                .map_err(UnifiedEvalError::Evaluation));
        }
        Ok(())
    }

    #[test]
    fn generic_evaluators_share_the_interpreter_purity_gate() {
        use blaze_air::const_eval_seam::ConstUsingCaps;
        use blaze_ty::effect_ty::EffectRow;
        use blaze_typeck::BlazeEdition;
        use crate::fixture::World;

        let mut world = World::new();
        let caller = world.konst("N", "u32", "7");
        let plain = world.plain_fn("size", &[], "u32", "{ 7 }");
        let marked = world.const_fn("read", &[], "u32", "{ 7 }");
        world.fn_effects(plain, EffectRow::PURE, ConstUsingCaps::EMPTY);
        assert!(!is_comptime_evaluator(&world, caller, plain));
        world.blaze_edition(BlazeEdition::Blaze2026_11);
        assert!(is_comptime_evaluator(&world, caller, plain));
        world.fn_effects(plain, EffectRow::PURE, ConstUsingCaps::ALLOC);
        assert!(is_comptime_evaluator(&world, caller, plain));
        world.set_const_unstable(plain, "const_size", None);
        assert!(!is_comptime_evaluator(&world, caller, plain));
        world.allow_const_fn_unstable(caller, "const_size");
        assert!(is_comptime_evaluator(&world, caller, plain));
        for callee in [plain, marked] {
            world.fn_effects(callee, EffectRow::PURE, ConstUsingCaps::FS);
            assert!(!is_comptime_evaluator(&world, caller, callee));
        }
    }

    struct Bodies<'a>(&'a [(TypeKey, AirTypeExpr<'a>)]);

    impl AirBodyProvider for Bodies<'_> {
        fn comptime_type_expr<'a>(&'a self, function: TypeKey) -> Option<AirTypeExpr<'a>> {
            self.0.iter().find(|(key, _)| *key == function).map(|&(_, body)| body)
        }
    }

    #[test]
    fn pair_is_nominal_in_the_resolver_arena() -> Result<(), tc::ComptimeTypeError> {
        let alloc = blaze_own::testing::heap().alloc();
        let function = TypeKey::of_named("app::Pair");
        let fields = [("first", AirTypeExpr::Arg(0), FieldVis::Pub), ("second", AirTypeExpr::Arg(1), FieldVis::Pub)];
        let rows = [(function, AirTypeExpr::BuildStruct { repr: StructRepr::Rust, fields: &fields })];
        let bodies = Bodies(&rows);
        let mut host = HostBodyAdapter::new(&bodies);
        let mut hook = ConstevalTypeHook { host: &mut host };
        with alloc = alloc {
            let mut resolver = LinearGuard::new(tc::ComptimeTypeResolver::with_builtins()?,
                move |r: tc::ComptimeTypeResolver| r.drop_with(alloc));
            let byte = resolver.arena.prim(PrimType::U8)?;
            let word = resolver.arena.prim(PrimType::U32)?;
            let args = [ConstVal::Type(byte), ConstVal::Type(word)];
            let key = comptime_invocation_key(function, &resolver.arena, &args);
            for (alias, hit) in [("Pair", false), ("PairAgain", true)] {
                let result = LinearGuard::new(resolver.eval_comptime_fn_call(
                    &mut hook, function, &args, Default::default(), Edition::Edition2024, Extensions::ALL_BLAZE, alias,
                )?, move |r: tc::ResolvedNominalComptimeType| r.drop_with(alloc));
                assert_eq!(result.cache_hit, hit);
                assert_eq!(resolver.nominal_types().lookup(key), Some(result.synth_id));
                let tc::ResolvedComptimeType::Struct(pair) = &result.resolved else { panic!("expected Pair") };
                assert_eq!(pair.field_count, 2);
                assert_eq!(resolver.arena.field_type(pair.ty, "first")?, byte);
                assert_eq!(resolver.arena.field_type(pair.ty, "second")?, word);
            }
            Ok(())
        }
    }

    #[test]
    fn hook_reports_direct_and_mutual_cycles_and_independent_limits() {
        let alloc = blaze_own::testing::heap().alloc();
        let a = TypeKey::of_named("app::A");
        let b = TypeKey::of_named("app::B");
        let mut arena = LinearGuard::new(ComptimeTypeArena::new(), move |a: ComptimeTypeArena| a.drop_with(alloc));
        let key = comptime_invocation_key(a, &arena, &[]);
        for callee in [a, b] {
            let rows = [
                (a, AirTypeExpr::Call { function: callee, args: &[] }),
                (b, AirTypeExpr::Call { function: a, args: &[] }),
            ];
            let bodies = Bodies(&rows);
            let mut host = HostBodyAdapter::new(&bodies);
            let mut hook = ConstevalTypeHook { host: &mut host };
            assert_eq!(hook.eval_type_fn(&mut arena, a, &[], Default::default(), alloc),
                Err(Failure::Cycle { function: a, args_digest: key.comptime_args_digest }));
        }
        let rows = [(a, AirTypeExpr::Call { function: b, args: &[] }), (b, AirTypeExpr::Arg(0))];
        let bodies = Bodies(&rows);
        let mut host = HostBodyAdapter::new(&bodies);
        let mut hook = ConstevalTypeHook { host: &mut host };
        for (fuel, max_depth, error) in [
            (1, 2, Failure::FuelExhausted), (2, 1, Failure::DepthExceeded { max_depth: 1 }),
            (2, 2, Failure::MissingArgument { index: 0 }),
        ] {
            let limits = ComptimeEvalLimits { fuel, max_depth };
            assert_eq!(hook.eval_type_fn(&mut arena, a, &[], limits, alloc), Err(error));
        }
    }

    #[test]
    fn hook_preserves_air_failures_and_rejects_scalar_results() {
        use AirTypeExpr::{Add, Arg, BuildEnum, BuildStruct, Const, Eq, If};
        let alloc = blaze_own::testing::heap().alloc();
        let function = TypeKey::of_named("app::invalid");
        let missing = TypeKey::of_named("app::missing");
        let one = Const(ConstVal::Int(1));
        let max = Const(ConstVal::Int(i128::MAX));
        let args = [ConstVal::Bool(false), ConstVal::Int(1), ConstVal::Bool(true)];
        let fields = [("x", Arg(2), FieldVis::Pub)];
        let mut arena = LinearGuard::new(ComptimeTypeArena::new(), move |a: ComptimeTypeArena| a.drop_with(alloc));
        for (body, error) in [
            (AirTypeExpr::Call { function: missing, args: &[] }, Failure::UnknownFunction(missing)),
            (Add(&max, &one), Failure::IntOverflow),
            (If { cond: &one, then_branch: &one, else_branch: &one }, Failure::TypeMismatch { expected: "bool" }),
            (If { cond: &Arg(1), then_branch: &one, else_branch: &one }, Failure::ExpectedBool { index: 1 }),
            (Add(&one, &Arg(2)), Failure::ExpectedInteger { index: 2 }),
            (Eq(&Const(ConstVal::Str("x")), &Arg(1)), Failure::ExpectedString { index: 1 }),
            (BuildStruct { repr: StructRepr::C, fields: &fields }, Failure::ExpectedType { index: 2 }),
            (BuildEnum { repr: EnumRepr::U8, variants: &[("A", None, &[Arg(1)])] },
                Failure::UnsupportedEnumPayload),
            (BuildEnum { repr: EnumRepr::U8, variants: &[("A", Some(256), &[])] },
                Failure::InvalidNonArgDiscriminant { value: 256 }),
            (Arg(3), Failure::MissingArgument { index: 3 }),
            (one, Failure::TypeMismatch { expected: "type" }),
            (Arg(2), Failure::ExpectedType { index: 2 }),
        ] {
            let rows = [(function, body)];
            let bodies = Bodies(&rows);
            let mut host = HostBodyAdapter::new(&bodies);
            let mut hook = ConstevalTypeHook { host: &mut host };
            assert_eq!(hook.eval_type_fn(&mut arena, function, &args, Default::default(), alloc), Err(error));
        }
        let rows = [(function, Const(ConstVal::Str("literal")))];
        let bodies = Bodies(&rows);
        let mut host = HostBodyAdapter::new(&bodies);
        let mut hook = ConstevalTypeHook { host: &mut host };
        let matching = [ConstVal::Str("literal")];
        for inputs in [args.as_slice(), matching.as_slice()] {
            assert_eq!(hook.eval_type_fn(&mut arena, function, inputs, Default::default(), alloc),
                Err(Failure::TypeMismatch { expected: "type" }));
        }
    }

    #[test]
    fn hook_rechecks_cached_struct_identity_and_charges_the_same_fuel() -> Result<(), ComptimeTypeError> {
        struct Host<'a> {
            bodies: Bodies<'a>,
            record: Option<(ComptimeTypeKey, CachedComptimeType)>,
        }

        impl ConstEvalHost for Host<'_> {
            fn comptime_type_expr<'a>(&'a self, function: TypeKey) -> Option<AirTypeExpr<'a>> {
                self.bodies.comptime_type_expr(function)
            }

            fn lookup_comptime_type_record(&self, key: ComptimeTypeKey) -> Option<CachedComptimeType> {
                self.record.filter(|(stored, _)| *stored == key).map(|(_, entry)| entry)
            }

            fn record_comptime_type(&mut self, key: ComptimeTypeKey, entry: CachedComptimeType) {
                self.record = Some((key, entry));
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let function = TypeKey::of_named("app::Wrap");
        let fields = [("value", AirTypeExpr::Arg(0), FieldVis::Pub)];
        let rows = [(function, AirTypeExpr::BuildStruct { repr: StructRepr::C, fields: &fields })];
        let mut host = Host { bodies: Bodies(&rows), record: None };
        let local_fields = [("value", FieldVis::Pub, ComptimeTypeExpr::Arg(0))];
        let body = ComptimeTypeExpr::BuildStruct { repr: StructRepr::C, fields: &local_fields };
        with alloc = alloc {
            let mut eval = LinearGuard::new(ComptimeTypeEvaluator::new(), move |e: ComptimeTypeEvaluator| e.drop_with(alloc));
            let byte = eval.arena.prim(PrimType::U8)?;
            let args = [ConstVal::Type(byte)];
            // One caller argument, one struct expression and one field expression.
            let exact = ComptimeEvalLimits { fuel: 3, max_depth: 2 };
            let short = ComptimeEvalLimits { fuel: 2, ..exact };
            let local = ComptimeTypeLimits { fuel: exact.fuel, max_depth: exact.max_depth };
            assert_eq!(eval.eval_type_fn(function, &args, body, ComptimeTypeLimits { fuel: 2, ..local }),
                Err(ComptimeTypeError::FuelExhausted));
            let mut hook = ConstevalTypeHook { host: &mut host };
            assert_eq!(hook.eval_type_fn(&mut eval.arena, function, &args, short, alloc), Err(Failure::FuelExhausted));
            let Ok(wrapped) = hook.eval_type_fn(&mut eval.arena, function, &args, exact, alloc) else {
                panic!("expected a struct at the exact fuel limit");
            };
            assert_eq!(eval.eval_type_fn(function, &args, body, local)?, ConstVal::Type(wrapped));
            assert_eq!(hook.eval_type_fn(&mut eval.arena, function, &args, short, alloc), Err(Failure::FuelExhausted));
            let hits = eval.arena.cache_hits();
            assert_eq!(hook.eval_type_fn(&mut eval.arena, function, &args, exact, alloc), Ok(wrapped));
            assert_eq!(eval.arena.cache_hits(), hits);
            let key = comptime_invocation_key(function, &eval.arena, &args);
            let Some(entry) = host.lookup_comptime_type_record(key) else {
                panic!("missing cached struct");
            };
            assert_eq!(entry.ty(), wrapped);
            assert_eq!(entry.result_key(), eval.type_key(wrapped, 0)?);
            assert_eq!(entry.fuel_cost(), 2);
            assert_eq!(entry.depth_cost(), 2);

            let mut other = LinearGuard::new(ComptimeTypeArena::new(), move |a: ComptimeTypeArena| a.drop_with(alloc));
            let other_byte = other.prim(PrimType::U8)?;
            assert_eq!(other.prim(PrimType::U32)?, wrapped);
            let other_args = [ConstVal::Type(other_byte)];
            let mut hook = ConstevalTypeHook { host: &mut host };
            let Ok(fresh) = hook.eval_type_fn(&mut other, function, &other_args, exact, alloc) else {
                panic!("expected recomputation in the second arena");
            };
            assert_ne!(fresh, wrapped);
            assert_eq!(other.field_type(fresh, "value")?, other_byte);
            let Some(updated) = host.lookup_comptime_type_record(key) else {
                panic!("missing recomputed struct");
            };
            assert_eq!(updated.ty(), fresh);
            assert_eq!(updated.result_key(), entry.result_key());
            assert_eq!(updated.fuel_cost(), entry.fuel_cost());
            assert_eq!(updated.depth_cost(), entry.depth_cost());
            assert_eq!(updated.body_digest(), entry.body_digest());
            Ok(())
        }
    }

    #[test]
    fn canonical_keys_agree_across_arenas_and_distinguish_specializations() -> Result<(), ComptimeTypeError> {
        let alloc = blaze_own::testing::heap().alloc();
        let function = TypeKey::of_named("app::select");
        with alloc = alloc {
            let mut eval = LinearGuard::new(ComptimeTypeEvaluator::new(), move |e: ComptimeTypeEvaluator| e.drop_with(alloc));
            let mut other = LinearGuard::new(ComptimeTypeArena::new(), move |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = eval.arena.prim(PrimType::U8)?;
            let _word = other.prim(PrimType::U32)?;
            let other_byte = other.prim(PrimType::U8)?;
            assert_ne!(byte, other_byte);
            let args_for = |ty| [ConstVal::Type(ty), ConstVal::Int(-7), ConstVal::Bool(true), ConstVal::Str("λ")];
            let args = args_for(byte);
            let other_args = args_for(other_byte);
            let key = comptime_invocation_key(function, &eval.arena, &args);
            assert_eq!(tc::comptime_call_key(&other, function, &other_args), Ok(key));
            assert_eq!(hash_comptime_type_args(&eval.arena, &args),
                blaze_air::consteval_host::hash_comptime_type_args(&other, &other_args));
            let leaf = ComptimeTypeExpr::Arg(0);
            let cycle = ComptimeTypeExpr::Call { function, args: &args, body: &leaf };
            assert_eq!(eval.eval_type_fn(function, &args, cycle, Default::default()),
                Err(ComptimeTypeError::Cycle { function, args_digest: key.comptime_args_digest }));
            let distinct = ComptimeTypeExpr::Call { function, args: &[ConstVal::Type(byte)], body: &leaf };
            assert_eq!(eval.eval_type_fn(function, &args, distinct, Default::default())?, ConstVal::Type(byte));
            Ok(())
        }
    }

    #[test]
    fn indexed_records_preserve_key_bytes_and_hit_accounting_across_growth() -> Result<(), TypeSynthesisError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let a = eval.arena.prim(PrimType::U64)?;
            let b = eval.arena.prim(PrimType::F32)?;
            let keys = [eval.type_key(a, 0)?, eval.type_key(b, 1)?];
            let fields = [FieldDesc::pub_field("value", a)];
            let desc = StructDesc::rust(&fields);
            // An arena hit alone (e.g. after a failed record allocation) is a record miss.
            let seeded = eval.arena.struct_from(TypeKey([0; 32]), &[a, b], desc)?;
            for i in 0..32_u8 {
                let f = TypeKey([i; 32]);
                let mut expected = Hasher::new("blaze-consteval comptime-type 1");
                expected.update(&f.0);
                expected.update(&2_u64.to_le_bytes());
                expected.update(&keys[0].0);
                expected.update(&keys[1].0);
                assert_eq!(comptime_type_record_key(f, &keys), RecordKey(expected.finish()));
                let first = eval.eval_struct_from(f, &[a, b], desc)?;
                expected.update(&first.struct_key.0);
                assert_eq!(first.record_key, RecordKey(expected.finish()));
                assert!(!first.cache_hit);
                if i == 0 {
                    assert_eq!(first.ty, seeded);
                }
            }
            assert_eq!(eval.record_cache_hits(), 0);
            assert_eq!(eval.arena.cache_hits(), 1);
            assert_eq!(eval.arena.cache_misses(), 32);
            for i in 0..32_u8 {
                let hit = eval.eval_struct_from(TypeKey([i; 32]), &[a, b], desc)?;
                assert!(hit.cache_hit);
                assert_eq!(
                    eval.get_record(hit.record_key),
                    Some(ConstTypeEvalResult { cache_hit: false, ..hit }),
                );
            }
            let bad = ComptimeType(u32::MAX);
            assert_eq!(
                eval.eval_struct_from(TypeKey([0; 32]), &[a, bad], desc),
                Err(TypeSynthesisError::UnknownTypeHandle { field_index: 1, handle: bad }),
            );
            assert_eq!(eval.record_count(), 32);
            assert_eq!(eval.record_cache_hits(), 32);
            assert_eq!(eval.arena.cache_hits(), 33);
            assert_eq!(eval.arena.cache_misses(), 32);
            eval.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn consteval_caches_partial_and_soa_columns_by_record_key() -> Result<(), TypeSynthesisError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let u64_ty = eval.arena.prim(PrimType::U64)?;
            let f32_ty = eval.arena.prim(PrimType::F32)?;
            let user_ty = eval
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("id", u64_ty),
                        FieldDesc::pub_field("score", f32_ty),
                    ],
                )?;

            let first = eval.eval_partial(user_ty)?;
            assert!(!first.cache_hit);
            assert_eq!(first.field_count, 2);
            assert_eq!(eval.record_cache_hits(), 0);

            // Second call hits RecordKey cache directly (Rule 23).
            let second = eval.eval_partial(user_ty)?;
            assert!(second.cache_hit);
            assert_eq!(second.record_key, first.record_key);
            assert_eq!(second.struct_key, first.struct_key);
            assert_eq!(second.type_id_bits, first.type_id_bits);
            assert_eq!(eval.record_cache_hits(), 1);

            // SoaColumns(User) produces a distinct RecordKey & SynthesizedStructKey.
            let soa = eval.eval_soa_columns(user_ty)?;
            assert!(!soa.cache_hit);
            assert_ne!(soa.record_key, first.record_key);
            assert_ne!(soa.struct_key, first.struct_key);
            assert_eq!(soa.field_count, 2);

            // Distinct explicit `StructDesc`s under the same `(fn_key, &[])` get distinct RecordKeys.
            let custom_fn = TypeKey::of_named("app::MakeStruct");
            let s1 = eval
                .eval_struct_from(
                    custom_fn,
                    &[],
                    StructDesc::rust(&[FieldDesc::pub_field("a", u64_ty)]),
                )?;
            let s2 = eval
                .eval_struct_from(
                    custom_fn,
                    &[],
                    StructDesc::rust(&[FieldDesc::pub_field("b", f32_ty)]),
                )?;
            assert_ne!(s1.record_key, s2.record_key);
            assert_ne!(s1.struct_key, s2.struct_key);
            assert_eq!(eval.get_record(s1.record_key), Some(s1));
            assert_eq!(eval.get_record(s2.record_key), Some(s2));

            eval.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn builders_share_descriptor_records_and_preserve_discriminants() -> Result<(), TypeSynthesisError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let f = TypeKey::of_named("app::Build");
            let byte = eval.arena_mut().prim(PrimType::U8)?;
            let mut fields = ComptimeStructBuilder::new(StructRepr::C);
            fields.push_field(FieldDesc::pub_field("tag", byte))?;
            let s = eval.eval_struct_builder(f, &[byte], &fields)?;
            let hit = eval.eval_struct_desc_with_key(f, &[byte], fields.desc())?;
            assert_eq!(hit, ConstTypeEvalResult { cache_hit: true, ..s });

            let mut variants = ComptimeEnumBuilder::new("Tag", EnumRepr::U8);
            variants.push_variant(EnumVariantDesc::unit("Start", 3))?;
            variants.push_variant(EnumVariantDesc::unit("Stop", 7))?;
            let e = eval.eval_enum_builder(f, &[byte], &variants)?;
            assert!(!e.cache_hit);
            assert_eq!(e.variant_count, 2);
            assert_ne!(e.record_key, s.record_key);
            assert_eq!(eval.get_enum_record(e.record_key), Some(e));
            let again = eval.eval_enum_desc_with_key(f, &[byte], variants.desc())?;
            assert_eq!(again, ConstEnumEvalResult { cache_hit: true, ..e });
            let Some(entry) = eval.arena().get_synthesized_enum(e.enum_key) else {
                panic!("missing synthesized enum");
            };
            assert_eq!(eval.arena().synthesized_enum_variants(entry).last().map(|v| v.discriminant), Some(7));
            assert_eq!(eval.record_cache_hits(), 2);
            assert_eq!(eval.record_count(), 2);
            fields.drop_with(alloc);
            variants.drop_with(alloc);
            eval.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn enum_records_depend_on_content_across_arenas() -> Result<(), TypeSynthesisError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut left = ComptimeTypeEvaluator::new();
            let mut right = ComptimeTypeEvaluator::new();
            let f = TypeKey::of_named("app::State");
            let a = left.arena.prim(PrimType::U8)?;
            right.arena.prim(PrimType::Bool)?;
            let b = right.arena.prim(PrimType::U8)?;
            assert_ne!(a, b);
            let variants = [EnumVariantDesc::unit("Ready", 3)];
            let desc = EnumDesc::repr_u8("State", &variants);
            let first = left.eval_enum_desc_with_key(f, &[a], desc)?;
            let second = right.eval_enum_desc_with_key(f, &[b], desc)?;
            assert_eq!(first.record_key, second.record_key);
            assert_eq!(first.enum_key, second.enum_key);
            let changed = [EnumVariantDesc::unit("Ready", 4)];
            let third = right.eval_enum_desc_with_key(f, &[b], EnumDesc::repr_u8("State", &changed))?;
            assert_ne!(first.record_key, third.record_key);
            left.drop_with(alloc);
            right.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn late_reflection_cannot_reuse_stale_field_offsets() -> Result<(), TypeSynthesisError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let key = TypeKey::of_named("app::Inner");
            let inner = eval.arena.named(key, "Inner")?;
            let byte = eval.arena.prim(PrimType::U8)?;
            let fields = [FieldDesc::pub_field("inner", inner), FieldDesc::pub_field("tail", byte)];
            let outer = eval.eval_struct_desc(StructDesc::with_repr(&fields, StructRepr::C))?.ty;
            let keys = eval.eval_key_of(outer)?;
            eval.arena.register_source_struct("Inner", key, StructRepr::C,
                &[FieldDesc::pub_field("value", byte)])?;
            assert_eq!(eval.eval_key_of(outer),
                Err(TypeSynthesisError::ConflictingTypeKey { key: keys.enum_key.as_type_key() }));
            assert_eq!(eval.record_cache_hits(), 0);
            eval.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn invalid_descriptors_never_publish_records() -> Result<(), TypeSynthesisError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let byte = eval.arena.prim(PrimType::U8)?;
            let field = FieldDesc::pub_field("tag", byte);
            assert!(matches!(eval.eval_struct_desc(StructDesc::rust(&[field, field])),
                Err(TypeSynthesisError::DuplicateField { first_index: 0, duplicate_index: 1, .. })));
            assert!(matches!(eval.eval_struct_desc(StructDesc::rust(&[FieldDesc::pub_field("fn", byte)])),
                Err(TypeSynthesisError::InvalidFieldName { .. })));
            let a = EnumVariantDesc::unit("Start", 1);
            let b = EnumVariantDesc::unit("Start", 2);
            assert!(matches!(eval.eval_enum_desc(EnumDesc::repr_u8("Tag", &[a, b])),
                Err(TypeSynthesisError::DuplicateVariant { first_index: 0, duplicate_index: 1, .. })));
            assert!(matches!(eval.eval_enum_desc(EnumDesc::repr_u8("Tag", &[a, EnumVariantDesc::unit("End", 1)])),
                Err(TypeSynthesisError::DuplicateDiscriminant { .. })));
            assert!(matches!(eval.eval_enum_desc(EnumDesc::repr_u8("Tag", &[EnumVariantDesc::unit("bad!", 0)])),
                Err(TypeSynthesisError::InvalidVariantName { .. })));
            assert!(matches!(eval.eval_struct_desc(StructDesc::rust(&[field; MAX_SYNTHESIZED_FIELDS + 1])),
                Err(TypeSynthesisError::TooManyFields { .. })));
            let variants = [a; EnumRepr::U8.max_variants() + 1];
            assert!(matches!(eval.eval_enum_desc(EnumDesc::repr_u8("Tag", &variants)),
                Err(TypeSynthesisError::TooManyVariants { count: 257, max: 256 })));
            // Wider representations reach name validation with the same 257 variants.
            for repr in [EnumRepr::U16, EnumRepr::U32, EnumRepr::Rust] {
                assert!(matches!(eval.eval_enum_desc(EnumDesc::with_repr("Tag", repr, &variants)),
                    Err(TypeSynthesisError::DuplicateVariant { .. })));
            }
            assert_eq!(eval.record_count(), 0);
            eval.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn type_functions_charge_nested_work_even_on_cache_hits() -> Result<(), ComptimeTypeError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let f = TypeKey::of_named("app::Patch");
            let byte = eval.arena.prim(PrimType::U8)?;
            let fields = [FieldDesc::pub_field("id", byte)];
            let source = eval.eval_struct_desc(StructDesc::rust(&fields))?.ty;
            let args = [ConstVal::Type(source)];
            let body = ComptimeTypeExpr::Transform(StructTransform::Partial, &ComptimeTypeExpr::Arg(0));
            let mut limits = ComptimeTypeLimits { fuel: 4, max_depth: 2 };
            let result = eval.eval_type_fn(f, &args, body, limits)?;
            assert_eq!(result, ConstVal::Type(eval.eval_partial(source)?.ty));
            limits.fuel = 3;
            assert_eq!(eval.eval_type_fn(f, &args, body, limits), Err(ComptimeTypeError::FuelExhausted));
            limits.fuel = 4;
            limits.max_depth = 1;
            assert_eq!(eval.eval_type_fn(f, &args, body, limits),
                Err(ComptimeTypeError::DepthExceeded { max_depth: 1 }));
            eval.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn type_function_selects_only_the_live_descriptor_and_keys_scalar_arguments() -> Result<(), ComptimeTypeError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let f = TypeKey::of_named("app::Choose");
            let variants = [EnumVariantDesc::unit("Ready", 0)];
            let yes = ComptimeTypeExpr::Enum(EnumDesc::repr_u8("State", &variants));
            let no = ComptimeTypeExpr::Struct(StructDesc::rust(&[]));
            let body = ComptimeTypeExpr::If { condition_arg: 0, yes: &yes, no: &no };
            let mut args = [ConstVal::Bool(true), ConstVal::Int(1), ConstVal::Str("a")];
            let limits = ComptimeTypeLimits::default();
            let first = eval.eval_type_fn(f, &args, body, limits)?;
            assert_eq!(eval.record_count(), 1);
            assert_eq!(eval.eval_type_fn(f, &args, body, limits), Ok(first));
            assert_eq!(eval.record_cache_hits(), 1);
            args[1] = ConstVal::Int(2);
            assert_ne!(eval.eval_type_fn(f, &args, body, limits)?, first);
            args[0] = ConstVal::Bool(false);
            assert_ne!(eval.eval_type_fn(f, &args, body, limits)?, first);
            assert_eq!(eval.arena.synthesized_enum_count(), 2);
            assert_eq!(eval.arena.synthesized_count(), 1);
            eval.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn nested_builder_expressions_resolve_type_name_and_tag_arguments() -> Result<(), ComptimeTypeError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let f = TypeKey::of_named("app::Message");
            let byte = eval.arena.prim(PrimType::U8)?;
            let args = [ConstVal::Type(byte), ConstVal::Str("Data"), ConstVal::Int(255)];
            let tag = ComptimeTypeExpr::BuildEnum {
                name: "Tag", repr: EnumRepr::U8, variants: &[(1, 2)],
            };
            let fields = [
                ("payload", FieldVis::Pub, ComptimeTypeExpr::Arg(0)),
                ("tag", FieldVis::Private, tag),
            ];
            let body = ComptimeTypeExpr::BuildStruct { repr: StructRepr::Rust, fields: &fields };
            let limits = ComptimeTypeLimits::default();
            let ConstVal::Type(message) = eval.eval_type_fn(f, &args, body, limits)? else {
                panic!("expected a type");
            };
            assert_eq!(eval.arena.field_type(message, "payload"), Ok(byte));
            let ty = eval.arena.field_type(message, "tag")?;
            let Some(entry) = eval.arena.get_synthesized_enum_by_ty(ty) else {
                panic!("missing synthesized enum");
            };
            let [variant] = eval.arena.synthesized_enum_variants(entry) else {
                panic!("expected one tag variant");
            };
            assert_eq!(eval.arena.str_at(variant.name), "Data");
            assert_eq!(variant.discriminant, 255);
            for value in [-1, 256] {
                let invalid = [ConstVal::Type(byte), ConstVal::Str("Data"), ConstVal::Int(value)];
                assert_eq!(eval.eval_type_fn(f, &invalid, body, limits),
                    Err(ComptimeTypeError::InvalidDiscriminant { index: 2, value }));
            }
            assert_eq!(eval.record_count(), 2);
            eval.drop_with(alloc);
        }
        Ok(())
    }

    #[test]
    fn builtin_records_distinguish_order_lifetime_and_operation() -> Result<(), TypeSynthesisError> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let byte = eval.arena.prim(PrimType::U8)?;
            let fields = [FieldDesc::pub_field("id", byte), FieldDesc::pub_field("tag", byte)];
            let ty = eval.eval_struct_desc(StructDesc::rust(&fields))?.ty;
            let pick = eval.eval_pick(ty, &["id", "tag"])?;
            assert_ne!(pick.record_key, eval.eval_pick(ty, &["tag", "id"])?.record_key);
            assert!(eval.eval_pick(ty, &["id", "tag"])?.cache_hit);
            assert_eq!(eval.eval_omit(ty, &["id"])?.field_count, 1);
            assert!(eval.eval_omit(ty, &["id"])?.cache_hit);
            let borrowed = eval.eval_borrowed(ty, "'a")?;
            assert_ne!(borrowed.record_key, eval.eval_borrowed(ty, "'b")?.record_key);
            assert!(eval.eval_borrowed(ty, "'a")?.cache_hit);
            assert!(!eval.eval_borrowed_except(ty, "'a", &["tag"])?.cache_hit);
            assert!(eval.eval_borrowed_except(ty, "'a", &["tag"])?.cache_hit);
            assert!(!eval.eval_archived(ty)?.cache_hit);
            assert!(eval.eval_archived(ty)?.cache_hit);
            let partial = eval.eval_partial(ty)?;
            let required = eval.eval_required(partial.ty)?;
            assert!(eval.arena.structurally_equal_fields(ty, required.ty));
            assert!(eval.eval_required(partial.ty)?.cache_hit);
            let keys = eval.eval_key_of(ty)?;
            assert_eq!(keys.variant_count, 2);
            assert_eq!(keys.record_key, comptime_type_record_key(key_of_fn_key(), &[eval.type_key(ty, 0)?]));
            assert!(eval.eval_key_of(ty)?.cache_hit);
            eval.drop_with(alloc);
        }
        Ok(())
    }
}
