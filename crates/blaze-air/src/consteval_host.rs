//! Borrowed comptime bodies, canonical invocation identities and bounded evaluation.
//! Cache records bind the invocation, transitive bodies, reflected schemas, arena result and measured costs.

use blaze_comptime::{
    ComptimeType, ComptimeTypeArena, EnumDesc, EnumRepr, EnumVariantDesc, FieldDesc, FieldVis,
    MAX_CYCLE_DEPTH, MAX_CYCLE_VISITS, MAX_SYNTHESIZED_FIELDS, StructDesc, StructRepr, TypeKey,
    SynthesizedEnumKey, SynthesizedStructKey, TypeSynthesisError,
    synthesize_archived, synthesize_borrowed, synthesize_borrowed_except,
    synthesize_diff, synthesize_omit, synthesize_partial, synthesize_pick, synthesize_required,
    synthesize_soa_columns,
};
use blaze_ids::{ContentId, Hasher};
use blaze_own::blaze_int::Cast;
use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

pub use crate::comptime_type::ComptimeTypeKey;

pub trait AirBodyProvider {
    fn air_body_bytes(&self, _item: ContentId) -> Option<&[u8]> {
        None
    }

    fn comptime_type_expr<'a>(&'a self, function: TypeKey) -> Option<ComptimeTypeExpr<'a>>;
}

const MAX_CACHED_SYNTH_DEPS: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SynthKind {
    Struct,
    Enum,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SynthDep {
    kind: SynthKind,
    key: TypeKey,
    schema_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct SynthDeps([Option<SynthDep>; MAX_CACHED_SYNTH_DEPS]);

impl SynthDeps {
    fn insert(&mut self, dep: SynthDep) -> Option<()> {
        for slot in &mut self.0 {
            if let Some(existing) = slot {
                if existing.kind == dep.kind && existing.key == dep.key {
                    return (existing.schema_digest == dep.schema_digest).then_some(());
                }
            } else {
                *slot = Some(dep);
                return Some(());
            }
        }
        None
    }

    fn merge(mut self, child: Self) -> Option<Self> {
        for dep in child.0.into_iter().flatten() {
            self.insert(dep)?;
        }
        Some(self)
    }

    fn matches(&self, host: &impl ConstEvalHost, arena: &ComptimeTypeArena) -> Result<bool, Error>
    using alloc: Alloc<'_> {
        for dep in self.0.iter().flatten() {
            let ty = match dep.kind {
                SynthKind::Struct => arena.get_synthesized(SynthesizedStructKey(dep.key.0)).map(|s| s.ty),
                SynthKind::Enum => arena.get_synthesized_enum(SynthesizedEnumKey(dep.key.0)).map(|e| e.ty),
            };
            let Some(ty) = ty else { return Ok(false) };
            if body_digest::compute(host, arena, body_digest::Root::ResultSchema(ty))? != Some(dep.schema_digest) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CachedComptimeType {
    invocation: ComptimeTypeKey,
    ty: ComptimeType,
    result_key: TypeKey,
    result_schema_digest: [u8; 32],
    // A hit skips synthesis, so even intermediate types must already match.
    synth_deps: SynthDeps,
    body_digest: [u8; 32],
    /// Includes all nested invocations, even when served from cache.
    fuel_cost: usize,
    /// Peak expression nesting relative to entry, counting the body itself.
    depth_cost: usize,
}

impl CachedComptimeType {
    pub const fn ty(&self) -> ComptimeType {
        self.ty
    }

    pub const fn result_key(&self) -> TypeKey {
        self.result_key
    }

    pub const fn result_schema_digest(&self) -> [u8; 32] {
        self.result_schema_digest
    }

    /// Includes the reflected schemas reachable from type arguments and body constants.
    pub const fn body_digest(&self) -> [u8; 32] {
        self.body_digest
    }

    pub const fn fuel_cost(&self) -> usize {
        self.fuel_cost
    }

    pub const fn depth_cost(&self) -> usize {
        self.depth_cost
    }
}

pub trait ConstEvalHost {
    fn pointer_bits(&self) -> u8 {
        64
    }

    fn comptime_type_expr<'a>(&'a self, function: TypeKey) -> Option<ComptimeTypeExpr<'a>>;

    fn resolve_type_key(&self, _arena: &ComptimeTypeArena, _key: TypeKey) -> Option<ComptimeType> {
        None
    }

    fn lookup_comptime_type_record(&self, _key: ComptimeTypeKey) -> Option<CachedComptimeType> {
        None
    }

    fn record_comptime_type(&mut self, _key: ComptimeTypeKey, _entry: CachedComptimeType) {}
}

pub const COMPTIME_ARGS_HASH_DOMAIN: &str = "blaze-consteval type function arguments 1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComptimeArgVal<'a> {
    Type(ComptimeType),
    Int(i128),
    Bool(bool),
    Str(&'a str),
}

fn encode_args(mut h: Hasher, arena: &ComptimeTypeArena, args: &[ComptimeArgVal<'_>]) -> [u8; 32] {
    for &arg in args {
        match arg {
            ComptimeArgVal::Type(ty) => {
                if let Some(key) = arena.key_of(ty) {
                    h.update(&[0]).update(&key.0);
                } else {
                    // Disjoint from all valid tags. Evaluation rejects stale handles before lookup.
                    h.update(&[4]).update(&ty.0.to_le_bytes());
                }
            }
            ComptimeArgVal::Int(n) => {
                h.update(&[1]).update(&n.to_le_bytes());
            }
            ComptimeArgVal::Bool(b) => {
                h.update(&[2, u8::from(b)]);
            }
            ComptimeArgVal::Str(s) => {
                let len = Cast::<usize, u64>::widen(s.len());
                h.update(&[3]).update(&len.to_le_bytes()).update(s.as_bytes());
            }
        }
    }
    h.finish().0
}

/// Argument-only digest. Invocation records additionally prefix the function bytes.
/// Only handles from this arena yield portable digests. Evaluation rejects unknown handles.
#[blaze::pure]
pub fn hash_comptime_type_args(arena: &ComptimeTypeArena, args: &[ComptimeArgVal<'_>]) -> [u8; 32] {
    encode_args(Hasher::new(COMPTIME_ARGS_HASH_DOMAIN), arena, args)
}

#[blaze::pure]
pub fn comptime_invocation_key(
    function: TypeKey, arena: &ComptimeTypeArena, args: &[ComptimeArgVal<'_>],
) -> ComptimeTypeKey {
    let mut h = Hasher::new(COMPTIME_ARGS_HASH_DOMAIN);
    h.update(&function.0);
    ComptimeTypeKey { def_id: ContentId(function.0), comptime_args_digest: encode_args(h, arena, args) }
}

#[derive(Clone, Copy, Debug)]
pub enum StructTransformKind<'a> {
    Partial,
    Required,
    Diff,
    SoaColumns,
    Archived,
    Borrowed(&'a str),
    BorrowedExcept(&'a str, &'a [&'a str]),
    Pick(&'a [&'a str]),
    Omit(&'a [&'a str]),
}

#[derive(Clone, Copy, Debug)]
pub enum ComptimeTypeExpr<'a> {
    Arg(usize),
    /// A raw type handle is local to the current arena. Use ConstType for portable bodies.
    Const(ComptimeArgVal<'a>),
    /// Resolve an already interned type by its canonical key in the active arena.
    ConstType(TypeKey),
    Transform { kind: StructTransformKind<'a>, inner: &'a Self },
    BuildStruct { repr: StructRepr, fields: &'a [(&'a str, Self, FieldVis)] },
    BuildEnum { repr: EnumRepr, variants: &'a [(&'a str, Option<i128>, &'a [Self])] },
    Call { function: TypeKey, args: &'a [Self] },
    If { cond: &'a Self, then_branch: &'a Self, else_branch: &'a Self },
    Eq(&'a Self, &'a Self),
    Add(&'a Self, &'a Self),
    Sub(&'a Self, &'a Self),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComptimeEvalLimits {
    /// One unit per expression, enum variant, reflected field and transform selector.
    pub fuel: usize,
    /// Maximum expression nesting, capped at the arena's recursion limit.
    pub max_depth: usize,
}

impl ComptimeEvalLimits {
    pub const DEFAULT: Self = Self { fuel: MAX_CYCLE_VISITS, max_depth: MAX_CYCLE_DEPTH };
}

impl Default for ComptimeEvalLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComptimeEvalError {
    FuelExhausted,
    DepthExceeded,
    Cycle { function: TypeKey, args_digest: [u8; 32] },
    ArgOutOfBounds { index: usize, count: usize },
    TypeMismatch { expected: &'static str, arg_index: Option<usize> },
    UnsupportedEnumPayload,
    InvalidDiscriminant { arg_index: Option<usize>, value: i128 },
    UnknownFunction(TypeKey),
    IntOverflow,
    Synthesis(TypeSynthesisError),
    Alloc,
}

impl From<TypeSynthesisError> for ComptimeEvalError {
    fn from(error: TypeSynthesisError) -> Self {
        Self::Synthesis(error)
    }
}

use ComptimeArgVal as Value;
use ComptimeEvalError as Error;
use ComptimeTypeExpr as Expr;

fn resolve_const_type(
    host: &impl ConstEvalHost, arena: &ComptimeTypeArena, key: TypeKey,
) -> Option<ComptimeType> {
    arena.get_synthesized(SynthesizedStructKey(key.0)).map(|e| e.ty)
        .or_else(|| arena.get_synthesized_enum(SynthesizedEnumKey(key.0)).map(|e| e.ty))
        .or_else(|| host.resolve_type_key(arena, key).filter(|&ty| arena.key_of(ty) == Some(key)))
}

impl Expr<'_> {
    fn arg_index(self) -> Option<usize> {
        if let Self::Arg(index) = self { Some(index) } else { None }
    }

    fn mismatch(self, expected: &'static str) -> Error {
        Error::TypeMismatch { expected, arg_index: self.arg_index() }
    }
}

impl Value<'_> {
    fn kind(self) -> &'static str {
        match self {
            Self::Type(_) => "type",
            Self::Bool(_) => "bool",
            Self::Int(_) => "integer",
            Self::Str(_) => "string",
        }
    }

    fn ty(self, arg_index: Option<usize>) -> Result<ComptimeType, Error> {
        let Self::Type(ty) = self else { return Err(Error::TypeMismatch { expected: "type", arg_index }) };
        Ok(ty)
    }

    fn validate(self, arena: &ComptimeTypeArena, field_index: usize) -> Result<(), Error> {
        if let Self::Type(handle) = self {
            if arena.key_of(handle).is_none() {
                return Err(TypeSynthesisError::UnknownTypeHandle { field_index, handle }.into());
            }
        }
        Ok(())
    }
}

mod body_digest {
    use blaze_comptime::{ComptimeType, TypeExprKind as Kind};
    use blaze_own::cap::BTreeSet;
    use super::{
        Alloc, Cast, ComptimeTypeArena, ConstEvalHost, DropWith, Error, Expr, Hasher,
        LinearGuard, MAX_CYCLE_DEPTH, MAX_CYCLE_VISITS, StructTransformKind as Transform,
        TypeKey, Value, hash_comptime_type_args, resolve_const_type,
    };

    pub(super) enum Root<'a> {
        Body(TypeKey, Expr<'a>, &'a [Value<'a>]),
        ResultSchema(ComptimeType),
    }

    // Expand each definition at its first call in AST order. Later references
    // (including back edges) need only their function key. Never hash a partial
    // traversal, even when the missing definition is in a lazy branch.
    pub(super) fn compute(
        host: &impl ConstEvalHost, arena: &ComptimeTypeArena, root: Root<'_>,
    ) -> Result<Option<[u8; 32]>, Error> using alloc: Alloc<'_> {
        let mut seen = LinearGuard::new(BTreeSet::new(), move |s: BTreeSet<TypeKey>| s.drop_with(alloc));
        let mut types = LinearGuard::new(BTreeSet::new(), move |s: BTreeSet<ComptimeType>| s.drop_with(alloc));
        let hash = match &root {
            Root::Body(function, ..) => {
                let _first = seen.try_insert(*function).map_err(|_| Error::Alloc)?;
                let mut hash = Hasher::new("blaze-air transitive comptime type body and schemas 2");
                hash.update(&function.0);
                hash
            }
            Root::ResultSchema(_) => Hasher::new("blaze-air comptime type result schema 1"),
        };
        let mut walk = Walk {
            host, arena, seen: &mut seen, types: &mut types, remaining: MAX_CYCLE_VISITS, hash,
        };
        let outcome = match root {
            Root::Body(_, body, args) => walk.inputs(args, body),
            Root::ResultSchema(ty) => walk.schema(ty, 0),
        };
        match outcome {
            Ok(()) => Ok(Some(walk.hash.finish().0)),
            Err(Stop::Incomplete) => Ok(None),
            Err(Stop::Alloc) => Err(Error::Alloc),
        }
    }

    enum Stop {
        Incomplete,
        Alloc,
    }

    struct Walk<'a, H> {
        host: &'a H,
        arena: &'a ComptimeTypeArena,
        seen: &'a mut BTreeSet<TypeKey>,
        types: &'a mut BTreeSet<ComptimeType>,
        remaining: usize,
        hash: Hasher,
    }

    impl<H: ConstEvalHost> Walk<'_, H> {
        fn number(&mut self, n: usize) {
            self.hash.update(&Cast::<usize, u64>::widen(n).to_le_bytes());
        }

        fn text(&mut self, s: &str) {
            self.number(s.len());
            self.hash.update(s.as_bytes());
        }

        fn charge(&mut self, n: usize) -> Result<(), Stop> {
            self.remaining = self.remaining.checked_sub(n).ok_or(Stop::Incomplete)?;
            Ok(())
        }

        fn inputs(&mut self, args: &[Value<'_>], body: Expr<'_>) -> Result<(), Stop> using alloc: Alloc<'_> {
            self.charge(args.len())?;
            self.number(args.len());
            for &arg in args {
                if let Value::Type(ty) = arg {
                    self.hash.update(&[1]);
                    self.schema(ty, 0)?;
                } else {
                    self.hash.update(&[0]);
                }
            }
            self.expr(body, 0)
        }

        // Handles are local to this walk. Encode only canonical keys and declaration-order
        // metadata, expanding shared nodes and recursive back edges just once.
        fn schema(&mut self, ty: ComptimeType, depth: usize) -> Result<(), Stop> using alloc: Alloc<'_> {
            if depth >= MAX_CYCLE_DEPTH {
                return Err(Stop::Incomplete);
            }
            self.charge(1)?;
            let arena = self.arena;
            let key = arena.key_of(ty).ok_or(Stop::Incomplete)?;
            let first = self.types.try_insert(ty).map_err(|_| Stop::Alloc)?;
            self.hash.update(&key.0).update(&[u8::from(first)]);
            if !first {
                return Ok(());
            }
            let next = depth + 1;
            match arena.kind_of(ty).ok_or(Stop::Incomplete)? {
                Kind::Primitive(prim) => {
                    self.hash.update(&[0]);
                    self.text(prim.as_str());
                }
                Kind::Named { name, .. } => {
                    self.hash.update(&[1]);
                    self.text(arena.str_at(name));
                }
                Kind::OptionOf(inner) => {
                    self.hash.update(&[2]);
                    self.schema(inner, next)?;
                }
                Kind::SliceOf(inner) => {
                    self.hash.update(&[3]);
                    self.schema(inner, next)?;
                }
                Kind::VecOf(inner) => {
                    self.hash.update(&[4]);
                    self.schema(inner, next)?;
                }
                Kind::RefOf { mutable, inner } => {
                    self.hash.update(&[5, u8::from(mutable)]);
                    self.schema(inner, next)?;
                }
                Kind::ArrayOf { elem, len } => {
                    self.hash.update(&[6]).update(&len.to_le_bytes());
                    self.schema(elem, next)?;
                }
                Kind::GenericApp { ctor_key, ctor_name, args_start, args_len } => {
                    self.hash.update(&[7]).update(&ctor_key.0);
                    self.text(arena.str_at(ctor_name));
                    let args = arena.generic_args_of(args_start, args_len);
                    self.number(args.len());
                    for &arg in args {
                        self.schema(arg, next)?;
                    }
                }
                Kind::Synthesized(_) => { self.hash.update(&[8]); }
                Kind::PendingSelf(_) => { self.hash.update(&[9]); }
            }
            match (arena.struct_repr_of(ty), arena.fields_of(ty)) {
                (Some(repr), Some(fields)) => {
                    self.hash.update(&[1]);
                    self.text(repr.as_str());
                    self.number(fields.len());
                    for field in fields {
                        self.text(arena.str_at(field.name));
                        self.text(field.vis.as_str());
                        self.text(arena.field_doc(field));
                        self.schema(field.ty, next)?;
                    }
                }
                (None, None) => { self.hash.update(&[0]); }
                (Some(_), None) | (None, Some(_)) => return Err(Stop::Incomplete),
            }
            if let Some(entry) = arena.get_synthesized_enum_by_ty(ty) {
                self.hash.update(&[1, entry.repr.as_u8(), u8::from(entry.source_struct.is_some())]);
                if let Some(source) = entry.source_struct {
                    self.schema(source, next)?;
                }
                let variants = arena.synthesized_enum_variants(entry);
                self.charge(variants.len())?;
                self.number(variants.len());
                for variant in variants {
                    self.hash.update(&[u8::from(variant.field_ty.is_some())]);
                    if let Some(field) = variant.field_ty {
                        self.schema(field, next)?;
                    }
                }
            } else {
                self.hash.update(&[0]);
            }
            Ok(())
        }

        fn transform(&mut self, kind: Transform<'_>) -> Result<(), Stop> {
            let (tag, lifetime, names): (u8, &str, &[&str]) = match kind {
                Transform::Partial => (0, "", &[]),
                Transform::Required => (1, "", &[]),
                Transform::Diff => (2, "", &[]),
                Transform::SoaColumns => (3, "", &[]),
                Transform::Archived => (4, "", &[]),
                Transform::Borrowed(lt) => (5, lt, &[]),
                Transform::BorrowedExcept(lt, keys) => (6, lt, keys),
                Transform::Pick(keys) => (7, "", keys),
                Transform::Omit(keys) => (8, "", keys),
            };
            self.hash.update(&[tag]);
            self.text(lifetime);
            self.charge(names.len())?;
            self.number(names.len());
            for name in names {
                self.text(name);
            }
            Ok(())
        }

        fn expr(&mut self, expr: Expr<'_>, depth: usize) -> Result<(), Stop> using alloc: Alloc<'_> {
            if depth >= MAX_CYCLE_DEPTH {
                return Err(Stop::Incomplete);
            }
            self.charge(1)?;
            let next = depth + 1;
            match expr {
                Expr::Arg(index) => {
                    self.hash.update(&[0]);
                    self.number(index);
                }
                Expr::Const(value) => {
                    self.hash.update(&[1]).update(&hash_comptime_type_args(self.arena, &[value]));
                    if let Value::Type(ty) = value {
                        self.schema(ty, next)?;
                    }
                }
                Expr::ConstType(key) => {
                    let ty = resolve_const_type(self.host, self.arena, key).ok_or(Stop::Incomplete)?;
                    self.hash.update(&[2]);
                    self.schema(ty, next)?;
                }
                Expr::Transform { kind, inner } => {
                    self.hash.update(&[3]);
                    self.transform(kind)?;
                    self.expr(*inner, next)?;
                }
                Expr::BuildStruct { repr, fields } => {
                    self.hash.update(&[4]);
                    self.text(repr.as_str());
                    self.number(fields.len());
                    for &(name, field, vis) in fields {
                        self.text(name);
                        self.text(vis.as_str());
                        self.expr(field, next)?;
                    }
                }
                Expr::BuildEnum { repr, variants } => {
                    self.hash.update(&[5, repr.as_u8()]);
                    self.charge(variants.len())?;
                    self.number(variants.len());
                    for &(name, tag, payload) in variants {
                        self.text(name);
                        self.hash.update(&[u8::from(tag.is_some())]);
                        if let Some(n) = tag {
                            self.hash.update(&n.to_le_bytes());
                        }
                        self.number(payload.len());
                        for &field in payload {
                            self.expr(field, next)?;
                        }
                    }
                }
                Expr::Call { function, args } => {
                    self.hash.update(&[6]).update(&function.0);
                    self.number(args.len());
                    for &arg in args {
                        self.expr(arg, next)?;
                    }
                    let first = self.seen.try_insert(function).map_err(|_| Stop::Alloc)?;
                    self.hash.update(&[u8::from(first)]);
                    if first {
                        let host = self.host;
                        let body = host.comptime_type_expr(function).ok_or(Stop::Incomplete)?;
                        self.expr(body, next)?;
                    }
                }
                Expr::If { cond, then_branch, else_branch } => {
                    self.hash.update(&[7]);
                    self.expr(*cond, next)?;
                    self.expr(*then_branch, next)?;
                    self.expr(*else_branch, next)?;
                }
                Expr::Eq(a, b) => self.binary(8, a, b, next)?,
                Expr::Add(a, b) => self.binary(9, a, b, next)?,
                Expr::Sub(a, b) => self.binary(10, a, b, next)?,
            }
            Ok(())
        }

        fn binary(&mut self, tag: u8, a: &Expr<'_>, b: &Expr<'_>, depth: usize) -> Result<(), Stop>
        using alloc: Alloc<'_> {
            self.hash.update(&[tag]);
            self.expr(*a, depth)?;
            self.expr(*b, depth)
        }
    }
}

struct Eval<'s, 'h, H> {
    host: &'h H,
    arena: &'s mut ComptimeTypeArena,
    active: &'s mut Vec<ComptimeTypeKey>,
    completed: &'s mut BTreeMap<ComptimeTypeKey, CachedComptimeType>,
    limits: ComptimeEvalLimits,
    peak_depth: usize,
    // None disables publication for this invocation and its callers only.
    synth_deps: Option<SynthDeps>,
}

impl<'h, H: ConstEvalHost> Eval<'_, 'h, H> {
    fn record_synthesis(&mut self, kind: SynthKind, ty: ComptimeType) -> Result<(), Error>
    using alloc: Alloc<'_> {
        use body_digest::Root;
        if let Some(deps) = &mut self.synth_deps {
            if let Some(key) = self.arena.key_of(ty)
                && let Some(schema_digest) = body_digest::compute(self.host, self.arena, Root::ResultSchema(ty))?
                && deps.insert(SynthDep { kind, key, schema_digest }).is_some()
            {
                return Ok(());
            }
            self.synth_deps = None;
        }
        Ok(())
    }

    fn spend(&mut self, n: usize) -> Result<(), Error> {
        self.limits.fuel = self.limits.fuel.checked_sub(n).ok_or(Error::FuelExhausted)?;
        Ok(())
    }

    fn call(
        &mut self, function: TypeKey, args: &[Value<'h>], depth: usize,
    ) -> Result<(Value<'h>, Option<usize>), Error> using alloc: Alloc<'_> {
        for (index, &arg) in args.iter().enumerate() {
            arg.validate(self.arena, index)?;
        }
        let key = comptime_invocation_key(function, self.arena, args);
        if self.active.as_slice().contains(&key) {
            return Err(Error::Cycle { function, args_digest: key.comptime_args_digest });
        }
        let host: &'h H = self.host;
        let body = host.comptime_type_expr(function).ok_or(Error::UnknownFunction(function))?;
        use body_digest::Root;
        let digest = body_digest::compute(host, self.arena, Root::Body(function, body, args))?;
        if let Some(cached) = self.completed.get(&key).copied()
            .or_else(|| self.host.lookup_comptime_type_record(key))
            .filter(|entry| {
                entry.invocation == key && Some(entry.body_digest) == digest
                    && self.arena.key_of(entry.ty) == Some(entry.result_key)
                    && entry.fuel_cost > 0 && entry.depth_cost > 0
            })
            && body_digest::compute(host, self.arena, Root::ResultSchema(cached.ty))?
                == Some(cached.result_schema_digest)
            && cached.synth_deps.matches(host, self.arena)?
        {
            let remaining_depth = self.limits.max_depth.saturating_sub(depth);
            match (cached.fuel_cost <= self.limits.fuel, cached.depth_cost <= remaining_depth) {
                (true, true) => {
                    self.spend(cached.fuel_cost)?;
                    self.synth_deps = self.synth_deps.and_then(|deps| deps.merge(cached.synth_deps));
                    self.peak_depth = self.peak_depth.max(depth + cached.depth_cost);
                    return Ok((Value::Type(cached.ty), body.arg_index()));
                }
                (false, true) => return Err(Error::FuelExhausted),
                (true, false) => return Err(Error::DepthExceeded),
                // Aggregate costs cannot tell which limit the body reaches first.
                (false, false) => {}
            }
        }
        self.active.try_push(key).map_err(|_| Error::Alloc)?;
        let initial_fuel = self.limits.fuel;
        // Measure this subtree independently of earlier, possibly deeper siblings.
        let parent_peak = core::mem::replace(&mut self.peak_depth, depth);
        let parent_deps = self.synth_deps.replace(SynthDeps::default());
        let result = self.expr(TypeKey(key.comptime_args_digest), args, body, depth);
        let child_deps = self.synth_deps;
        self.synth_deps = parent_deps.and_then(|deps| deps.merge(child_deps?));
        let depth_cost = self.peak_depth - depth;
        self.peak_depth = self.peak_depth.max(parent_peak);
        let _finished = self.active.pop();
        let value = result?;
        if let (Value::Type(ty), Some(body_digest), Some(synth_deps)) = (value, digest, child_deps) {
            if let Some(result_key) = self.arena.key_of(ty)
                && let Some(result_schema_digest) = body_digest::compute(host, self.arena, Root::ResultSchema(ty))?
            {
                let entry = CachedComptimeType {
                    invocation: key, ty, result_key, result_schema_digest, synth_deps, body_digest,
                    fuel_cost: initial_fuel - self.limits.fuel, depth_cost,
                };
                let _previous = self.completed.try_insert(key, entry).map_err(|_| Error::Alloc)?;
            }
        }
        Ok((value, body.arg_index()))
    }

    fn expr(
        &mut self, instance: TypeKey, args: &[Value<'h>], body: Expr<'h>, depth: usize,
    ) -> Result<Value<'h>, Error> using alloc: Alloc<'_> {
        if depth >= self.limits.max_depth {
            return Err(Error::DepthExceeded);
        }
        self.spend(1)?;
        let next = depth + 1;
        self.peak_depth = self.peak_depth.max(next);
        match body {
            Expr::Arg(index) => args.get(index).copied().ok_or(Error::ArgOutOfBounds { index, count: args.len() }),
            Expr::Const(value) => {
                value.validate(self.arena, 0)?;
                Ok(value)
            }
            Expr::ConstType(key) => resolve_const_type(self.host, self.arena, key)
                .map(Value::Type)
                .ok_or(body.mismatch("interned type")),
            Expr::If { cond, then_branch, else_branch } => {
                let Value::Bool(test) = self.expr(instance, args, *cond, next)? else {
                    return Err(cond.mismatch("bool"));
                };
                self.expr(instance, args, if test { *then_branch } else { *else_branch }, next)
            }
            Expr::Eq(a, b) => {
                let lhs = self.expr(instance, args, *a, next)?;
                let rhs = self.expr(instance, args, *b, next)?;
                if core::mem::discriminant(&lhs) != core::mem::discriminant(&rhs) {
                    if a.arg_index().is_some() && b.arg_index().is_none() {
                        return Err(a.mismatch(rhs.kind()));
                    }
                    return Err(b.mismatch(lhs.kind()));
                }
                Ok(Value::Bool(lhs == rhs))
            }
            Expr::Add(a, b) | Expr::Sub(a, b) => {
                let Value::Int(lhs) = self.expr(instance, args, *a, next)? else {
                    return Err(a.mismatch("integer"));
                };
                let Value::Int(rhs) = self.expr(instance, args, *b, next)? else {
                    return Err(b.mismatch("integer"));
                };
                let result = if matches!(body, Expr::Add(..)) {
                    lhs.checked_add(rhs)
                } else {
                    lhs.checked_sub(rhs)
                };
                Ok(Value::Int(result.ok_or(Error::IntOverflow)?))
            }
            Expr::Call { function, args: inputs } => {
                let mut values = LinearGuard::new(Vec::new(), move |v: Vec<Value<'h>>| v.drop_with(alloc));
                for &input in inputs {
                    let value = self.expr(instance, args, input, next)?;
                    values.try_push(value).map_err(|_| Error::Alloc)?;
                }
                let (value, _) = self.call(function, values.as_slice(), next)?;
                Ok(value)
            }
            Expr::BuildStruct { repr, fields } => {
                if fields.len() > MAX_SYNTHESIZED_FIELDS {
                    return Err(TypeSynthesisError::TooManyFields {
                        count: fields.len(), max: MAX_SYNTHESIZED_FIELDS,
                    }.into());
                }
                let mut rows = LinearGuard::new(Vec::new(), move |v: Vec<FieldDesc<'h>>| v.drop_with(alloc));
                for &(name, field, vis) in fields {
                    let ty = self.expr(instance, args, field, next)?.ty(field.arg_index())?;
                    rows.try_push(FieldDesc::new(name, ty, vis)).map_err(|_| Error::Alloc)?;
                }
                let desc = StructDesc::with_repr(rows.as_slice(), repr);
                let ty = self.arena.struct_from(instance, &[], desc)?;
                self.record_synthesis(SynthKind::Struct, ty)?;
                Ok(Value::Type(ty))
            }
            Expr::BuildEnum { repr, variants } => {
                let max = repr.max_variants();
                if variants.len() > max {
                    return Err(TypeSynthesisError::TooManyVariants { count: variants.len(), max }.into());
                }
                self.spend(variants.len())?;
                let mut rows = LinearGuard::new(Vec::new(), move |v: Vec<EnumVariantDesc<'h>>| v.drop_with(alloc));
                let mut implicit = 0i128;
                for &(name, explicit, payload) in variants {
                    // EnumVariantDesc currently represents unit variants only.
                    if !payload.is_empty() {
                        return Err(Error::UnsupportedEnumPayload);
                    }
                    // Tags are literals or implicit successors, never argument expressions.
                    let value = explicit.unwrap_or(implicit);
                    let invalid = Error::InvalidDiscriminant { arg_index: None, value };
                    let tag = u16::try_from(value).map_err(|_| invalid)?;
                    if tag > repr.max_discriminant() {
                        return Err(invalid);
                    }
                    rows.try_push(EnumVariantDesc::unit(name, tag)).map_err(|_| Error::Alloc)?;
                    implicit = i128::from(tag) + 1;
                }
                let desc = EnumDesc::with_repr("ComptimeEnum", repr, rows.as_slice());
                let ty = self.arena.enum_from(instance, &[], desc)?;
                self.record_synthesis(SynthKind::Enum, ty)?;
                Ok(Value::Type(ty))
            }
            Expr::Transform { kind, inner } => {
                use StructTransformKind as T;
                let ty = self.expr(instance, args, *inner, next)?.ty(inner.arg_index())?;
                self.spend(self.arena.fields_of(ty).map_or(0, |fields| fields.len()))?;
                if let T::Pick(keys) | T::Omit(keys) | T::BorrowedExcept(_, keys) = kind {
                    self.spend(keys.len())?;
                }
                let start = self.arena.synthesized_structs().len();
                let output = match kind {
                    T::Partial => synthesize_partial(self.arena, ty),
                    T::Required => synthesize_required(self.arena, ty),
                    T::Diff => synthesize_diff(self.arena, ty),
                    T::SoaColumns => synthesize_soa_columns(self.arena, ty),
                    T::Archived => synthesize_archived(self.arena, ty),
                    T::Borrowed(lt) => synthesize_borrowed(self.arena, ty, lt),
                    T::BorrowedExcept(lt, keys) => synthesize_borrowed_except(self.arena, ty, lt, keys),
                    T::Pick(keys) => synthesize_pick(self.arena, ty, keys),
                    T::Omit(keys) => synthesize_omit(self.arena, ty, keys),
                }?;
                // Recursive transforms may also materialize nested structs.
                let end = self.arena.synthesized_structs().len();
                for index in start..end {
                    let Some(entry) = self.arena.synthesized_structs().get(index) else {
                        self.synth_deps = None;
                        break;
                    };
                    let nested = entry.ty;
                    if nested != output {
                        self.record_synthesis(SynthKind::Struct, nested)?;
                    }
                }
                self.record_synthesis(SynthKind::Struct, output)?;
                Ok(Value::Type(output))
            }
        }
    }
}

/// Evaluate under one shared body borrow, then publish completed types after releasing it.
/// String results must be backed by a caller argument. Host literals can be used internally.
pub fn eval_comptime_type_fn<'a>(
    host: &mut impl ConstEvalHost, arena: &mut ComptimeTypeArena, function: TypeKey,
    args: &[ComptimeArgVal<'a>], limits: ComptimeEvalLimits,
) -> Result<ComptimeArgVal<'a>, ComptimeEvalError> using alloc: Alloc<'_> {
    evaluate(host, arena, function, args, limits, |value, _| match value {
        Value::Type(ty) => Ok(Value::Type(ty)),
        Value::Int(n) => Ok(Value::Int(n)),
        Value::Bool(b) => Ok(Value::Bool(b)),
        Value::Str(text) => args.iter().copied().find(|arg| *arg == Value::Str(text))
            .ok_or(Error::TypeMismatch { expected: "caller-backed string", arg_index: None }),
    })
}

/// In type position no scalar can escape, even a string equal to a caller argument.
pub fn eval_comptime_type_only(
    host: &mut impl ConstEvalHost, arena: &mut ComptimeTypeArena, function: TypeKey,
    args: &[ComptimeArgVal<'_>], limits: ComptimeEvalLimits,
) -> Result<ComptimeType, ComptimeEvalError> using alloc: Alloc<'_> {
    evaluate(host, arena, function, args, limits, |value, index| value.ty(index))
}

// Finish under the body borrow. The output cannot borrow a host literal.
fn evaluate<R>(
    host: &mut impl ConstEvalHost, arena: &mut ComptimeTypeArena, function: TypeKey,
    args: &[ComptimeArgVal<'_>], limits: ComptimeEvalLimits,
    finish: impl for<'v> FnOnce(Value<'v>, Option<usize>) -> Result<R, Error>,
) -> Result<R, Error> using alloc: Alloc<'_> {
    let mut active = LinearGuard::new(Vec::new(), move |v: Vec<ComptimeTypeKey>| v.drop_with(alloc));
    let mut completed = LinearGuard::new(BTreeMap::new(), move |m: BTreeMap<ComptimeTypeKey, CachedComptimeType>| {
        m.drop_with(alloc);
    });
    let limits = ComptimeEvalLimits { max_depth: limits.max_depth.min(MAX_CYCLE_DEPTH), ..limits };
    let mut eval = Eval {
        host: &*host, arena, active: &mut active, completed: &mut completed, limits, peak_depth: 0,
        synth_deps: Some(SynthDeps::default()),
    };
    let (value, index) = eval.call(function, args, 0)?;
    let result = finish(value, index)?;
    for (&key, &entry) in completed.iter() {
        host.record_comptime_type(key, entry);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::{
        CachedComptimeType, ComptimeEvalLimits, ComptimeType, ComptimeTypeArena, ComptimeTypeKey,
        ConstEvalHost, ContentId, DropWith, EnumRepr, Error, Expr, FieldDesc, FieldVis, Hasher,
        LinearGuard, MAX_CACHED_SYNTH_DEPS, MAX_CYCLE_VISITS, StructDesc, StructRepr,
        StructTransformKind, TypeKey, TypeSynthesisError, Value, comptime_invocation_key,
        eval_comptime_type_fn, eval_comptime_type_only, hash_comptime_type_args,
    };
    use blaze_comptime::PrimType;
    use blaze_own::testing::heap;

    const A: TypeKey = TypeKey([1; 32]);
    const B: TypeKey = TypeKey([2; 32]);
    const DEFAULT: ComptimeEvalLimits = ComptimeEvalLimits::DEFAULT;

    #[derive(Default)]
    struct Host<'a> {
        bodies: &'a [(TypeKey, Expr<'a>)],
        constant: Option<ComptimeType>,
        record: Option<(ComptimeTypeKey, CachedComptimeType)>,
        nested_record: Option<(ComptimeTypeKey, CachedComptimeType)>,
        writes: usize,
    }

    impl ConstEvalHost for Host<'_> {
        fn resolve_type_key(&self, arena: &ComptimeTypeArena, key: TypeKey) -> Option<ComptimeType> {
            self.constant.filter(|&ty| arena.key_of(ty) == Some(key))
        }

        fn comptime_type_expr<'a>(&'a self, function: TypeKey) -> Option<Expr<'a>> {
            self.bodies.iter().find(|(key, _)| *key == function).map(|&(_, body)| body)
        }

        fn lookup_comptime_type_record(&self, key: ComptimeTypeKey) -> Option<CachedComptimeType> {
            self.record.filter(|(cached, _)| *cached == key)
                .or_else(|| self.nested_record.filter(|(cached, _)| *cached == key))
                .map(|(_, entry)| entry)
        }

        fn record_comptime_type(&mut self, key: ComptimeTypeKey, entry: CachedComptimeType) {
            self.writes += 1;
            if key.def_id == ContentId(A.0) {
                self.record = Some((key, entry));
            } else {
                self.nested_record = Some((key, entry));
            }
        }
    }

    #[test]
    fn pair_and_nested_call_publish_reusable_records() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = arena.prim(PrimType::U8)?;
            let word = arena.prim(PrimType::U32)?;
            let args = [Value::Type(byte), Value::Type(word)];
            let fields = [("first", Expr::Arg(0), FieldVis::Pub), ("second", Expr::Arg(1), FieldVis::Private)];
            let pair = Expr::BuildStruct { repr: StructRepr::C, fields: &fields };
            let call = Expr::Call { function: A, args: &[Expr::Arg(0), Expr::Arg(1)] };
            let bodies = [(A, pair), (B, call)];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            let value = eval_comptime_type_fn(&mut host, &mut arena, A, &args, DEFAULT)?;
            let ty = value.ty(None)?;
            let Some([first, second]) = arena.fields_of(ty) else { panic!("expected two Pair fields") };
            assert_eq!((first.ty, first.vis), (byte, FieldVis::Pub));
            assert_eq!((second.ty, second.vis), (word, FieldVis::Private));
            let Some((key, entry)) = host.record else { panic!("missing pair record") };
            assert_eq!(key, comptime_invocation_key(A, &arena, &args));
            assert_eq!(entry.ty(), ty);
            assert_eq!(Some(entry.result_key()), arena.key_of(ty));
            assert_eq!((entry.fuel_cost(), entry.depth_cost()), (3, 2));
            for (fuel, max_depth, expected) in [
                (2, 2, Err(Error::FuelExhausted)),
                (3, 1, Err(Error::DepthExceeded)),
                (3, 2, Ok(value)),
            ] {
                let limits = ComptimeEvalLimits { fuel, max_depth };
                assert_eq!(eval_comptime_type_fn(&mut host, &mut arena, A, &args, limits), expected);
            }
            let short = ComptimeEvalLimits { fuel: 6, max_depth: 2 };
            assert_eq!(eval_comptime_type_fn(&mut host, &mut arena, B, &args, short), Err(Error::DepthExceeded));
            let exact = ComptimeEvalLimits { fuel: 6, max_depth: 3 };
            assert_eq!(eval_comptime_type_fn(&mut host, &mut arena, B, &args, exact)?, value);
            let Some((key, parent)) = host.nested_record else { panic!("missing parent record") };
            assert_eq!(key, comptime_invocation_key(B, &arena, &args));
            assert_eq!((parent.ty(), parent.result_key()), (ty, entry.result_key()));
            assert_eq!((parent.fuel_cost(), parent.depth_cost()), (6, 3));
            // Both budgets are insufficient. Fuel can run out on the first input,
            // or the depth check can win on entry to the first field.
            for (fuel, expected) in [(1, Error::FuelExhausted), (4, Error::DepthExceeded)] {
                let limits = ComptimeEvalLimits { fuel, max_depth: 2 };
                let mut cold = Host { bodies: &bodies, ..Host::default() };
                let replay = eval_comptime_type_fn(&mut cold, &mut arena, B, &args, limits);
                assert_eq!(replay, Err(expected));
                assert_eq!(eval_comptime_type_fn(&mut host, &mut arena, B, &args, limits), replay);
            }
            host.bodies = &[];
            assert_eq!(eval_comptime_type_fn(&mut host, &mut arena, A, &args, DEFAULT), Err(Error::UnknownFunction(A)));
            assert_eq!(host.writes, 2);

            let mut nested = Host { bodies: &bodies, ..Host::default() };
            assert_eq!(eval_comptime_type_fn(&mut nested, &mut arena, B, &args, DEFAULT)?, value);
            assert_eq!(nested.writes, 2);
            assert_eq!(nested.record, host.record);
            assert_eq!(nested.nested_record, host.nested_record);

            // A repeated nested call must hit the pending map before host publication.
            let same = Expr::Eq(&call, &call);
            let repeated = [(A, pair), (B, same)];
            let mut local = Host { bodies: &repeated, ..Host::default() };
            // Equality costs one plus two calls at six units each, including the hit.
            let short = ComptimeEvalLimits { fuel: 12, ..DEFAULT };
            assert_eq!(eval_comptime_type_fn(&mut local, &mut arena, B, &args, short), Err(Error::FuelExhausted));
            assert_eq!(local.writes, 0);
            let exact = ComptimeEvalLimits { fuel: 13, max_depth: 4 };
            assert_eq!(eval_comptime_type_fn(&mut local, &mut arena, B, &args, exact)?, Value::Bool(true));
            assert_eq!(local.writes, 1);

            let pick = Expr::Transform { kind: StructTransformKind::Pick(&["second"]), inner: &call };
            let transformed = [(A, pair), (B, pick)];
            let mut transform = Host { bodies: &transformed, ..Host::default() };
            let picked = eval_comptime_type_fn(&mut transform, &mut arena, B, &args, DEFAULT)?.ty(None)?;
            assert_eq!(arena.field_type(picked, "second")?, word);
            assert_eq!(arena.fields_of(picked).map(|rows| rows.len()), Some(1));
        }
        Ok(())
    }

    #[test]
    fn late_reflection_invalidates_archived_arguments_and_constants() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let inner_key = TypeKey::of_named("app::Inner");
            let outer_key = TypeKey::of_named("app::Outer");
            let inner = arena.named(inner_key, "Inner")?;
            let outer = arena.register_source_struct(
                "Outer", outer_key, StructRepr::C, &[FieldDesc::pub_field("child", inner)],
            )?;
            let args = [Value::Type(outer)];
            let roots = [Expr::Arg(0), Expr::ConstType(outer_key), Expr::Const(Value::Type(outer))];
            let bodies = roots.each_ref().map(|root| {
                [(A, Expr::Transform { kind: StructTransformKind::Archived, inner: root })]
            });
            let mut cases = bodies.each_ref().map(|body| Host {
                bodies: body, constant: Some(outer), ..Host::default()
            });
            // Constants get no type argument that could independently invalidate their record.
            let inputs: [&[Value<'_>]; 3] = [&args, &[], &[]];
            for (host, input) in cases.iter_mut().zip(inputs) {
                let old = eval_comptime_type_only(host, &mut arena, A, input, DEFAULT)?;
                assert_eq!(arena.field_type(old, "child")?, inner);
                assert_eq!(eval_comptime_type_only(host, &mut arena, A, input, DEFAULT)?, old);
                assert_eq!(host.writes, 1);
            }

            let byte = arena.prim(PrimType::U8)?;
            let registered = arena.register_source_struct(
                "Inner", inner_key, StructRepr::C, &[FieldDesc::pub_field("value", byte)],
            )?;
            assert_eq!(registered, inner);
            assert_eq!(arena.key_of(inner), Some(inner_key));
            for (host, input) in cases.iter_mut().zip(inputs) {
                let new = eval_comptime_type_only(host, &mut arena, A, input, DEFAULT)?;
                let child = arena.field_type(new, "child")?;
                assert_ne!(child, inner);
                assert_eq!(arena.struct_repr_of(child), Some(StructRepr::Wire));
                assert_eq!(arena.field_type(child, "value")?, byte);
                assert_eq!(host.writes, 2);
            }
        }
        Ok(())
    }

    #[test]
    fn edits_invalidate_both_callee_and_parent_records() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = arena.prim(PrimType::U8)?;
            let word = arena.prim(PrimType::U32)?;
            let args = [Value::Type(byte), Value::Type(word)];
            let call = Expr::Call { function: B, args: &[Expr::Arg(0), Expr::Arg(1)] };
            let original = [(A, call), (B, Expr::Arg(0))];
            let edited = [(A, call), (B, Expr::Arg(1))];
            let removed = [(A, call)];
            let mut host = Host { bodies: &original, ..Host::default() };
            assert_eq!(eval_comptime_type_only(&mut host, &mut arena, A, &args, DEFAULT)?, byte);
            let before = host.record.map(|(_, entry)| entry.body_digest());
            assert_eq!(host.writes, 2);
            host.bodies = &edited;
            assert_eq!(eval_comptime_type_only(&mut host, &mut arena, A, &args, DEFAULT)?, word);
            assert_eq!(host.writes, 4);
            assert_ne!(before, host.record.map(|(_, entry)| entry.body_digest()));
            host.bodies = &removed;
            assert_eq!(
                eval_comptime_type_only(&mut host, &mut arena, A, &args, DEFAULT),
                Err(Error::UnknownFunction(B)),
            );
            assert_eq!(host.writes, 4);
        }
        Ok(())
    }

    #[test]
    fn recursive_digest_terminates_and_missing_lazy_callee_disables_reuse() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = arena.prim(PrimType::U8)?;
            let args = [Value::Type(byte)];
            let call = Expr::Call { function: B, args: &[Expr::Arg(0)] };
            let body = Expr::If {
                cond: &Expr::Const(Value::Bool(true)), then_branch: &Expr::Arg(0), else_branch: &call,
            };
            let recursive = [(A, body), (B, Expr::Call { function: A, args: &[Expr::Arg(0)] })];
            let missing = [(A, body)];
            let mut host = Host { bodies: &recursive, ..Host::default() };
            for _ in 0..2 {
                assert_eq!(eval_comptime_type_only(&mut host, &mut arena, A, &args, DEFAULT)?, byte);
            }
            assert_eq!(host.writes, 1);
            host.bodies = &missing;
            // The untaken branch is needed only for cache validation.
            assert_eq!(eval_comptime_type_only(&mut host, &mut arena, A, &args, DEFAULT)?, byte);
            assert_eq!(host.writes, 1);
        }
        Ok(())
    }

    #[test]
    fn cache_rejects_same_result_key_with_conflicting_field_docs() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut first = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let mut second = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let args = [Value::Type(first.prim(PrimType::U8)?)];
            let fields = [("value", Expr::Arg(0), FieldVis::Pub)];
            let bodies = [(A, Expr::BuildStruct { repr: StructRepr::C, fields: &fields })];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            let ty = eval_comptime_type_only(&mut host, &mut first, A, &args, DEFAULT)?;
            assert_eq!(eval_comptime_type_only(&mut host, &mut first, A, &args, DEFAULT)?, ty);
            assert_eq!(host.writes, 1);
            let Some((key, entry)) = host.record else { panic!("missing struct record") };

            let byte = second.prim(PrimType::U8)?;
            let rows = [FieldDesc::pub_field("value", byte)];
            let desc = StructDesc::with_repr(&rows, StructRepr::C);
            let other = second.struct_from_with_docs(TypeKey(key.comptime_args_digest), &[], desc, &["changed"])?;
            assert_eq!(other, ty);
            assert_eq!(second.key_of(other), Some(entry.result_key()));
            let mut cold = Host { bodies: &bodies, ..Host::default() };
            let expected = eval_comptime_type_only(&mut cold, &mut second, A, &args, DEFAULT);
            assert_eq!(expected, Err(Error::Synthesis(TypeSynthesisError::ConflictingTypeKey { key: entry.result_key() })));
            assert_eq!(eval_comptime_type_only(&mut host, &mut second, A, &args, DEFAULT), expected);
        }
        Ok(())
    }

    #[test]
    fn unrelated_growth_preserves_hits_but_conflicting_intermediate_structs_miss() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut first = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let mut second = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = first.prim(PrimType::U8)?;
            let args = [Value::Type(byte)];
            let fields = [("value", Expr::Arg(0), FieldVis::Pub)];
            let built = Expr::BuildStruct { repr: StructRepr::C, fields: &fields };
            let call = Expr::Call { function: B, args: &[Expr::Arg(0)] };
            let bodies = [(B, built), (A, Expr::If {
                cond: &Expr::Eq(&call, &Expr::Arg(0)), then_branch: &call, else_branch: &Expr::Arg(0),
            })];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            assert_eq!(eval_comptime_type_only(&mut host, &mut first, A, &args, DEFAULT)?, byte);
            assert_eq!(host.writes, 2);
            let word = first.prim(PrimType::U32)?;
            let extra = [FieldDesc::pub_field("unrelated", word)];
            let _other = first.struct_from(B, &[], StructDesc::with_repr(&extra, StructRepr::C))?;
            for len in (0u64..).take(MAX_CYCLE_VISITS + 1) {
                let _array = first.array_of(byte, len)?;
            }
            let hits = first.cache_hits();
            assert_eq!(eval_comptime_type_only(&mut host, &mut first, A, &args, DEFAULT)?, byte);
            assert_eq!(host.writes, 2);
            assert_eq!(first.cache_hits(), hits);

            assert_eq!(second.prim(PrimType::U8)?, byte);
            let instance = TypeKey(comptime_invocation_key(B, &second, &args).comptime_args_digest);
            let rows = [FieldDesc::pub_field("value", byte)];
            let desc = StructDesc::with_repr(&rows, StructRepr::C);
            let other = second.struct_from_with_docs(instance, &[], desc, &["changed"])?;
            let mut cold = Host { bodies: &bodies, ..Host::default() };
            let expected = eval_comptime_type_only(&mut cold, &mut second, A, &args, DEFAULT);
            assert!(matches!(expected, Err(Error::Synthesis(TypeSynthesisError::ConflictingTypeKey { key }))
                if Some(key) == second.key_of(other)));
            assert_eq!(eval_comptime_type_only(&mut host, &mut second, A, &args, DEFAULT), expected);
        }
        Ok(())
    }

    #[test]
    fn synthesis_overflow_skips_publication_even_when_types_already_exist() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let names = ["One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight"];
            assert_eq!(names.len(), MAX_CACHED_SYNTH_DEPS);
            let payload: &[Expr<'_>] = &[];
            let variants = names.map(|name| [(name, None, payload)]);
            let fields = variants.each_ref().map(|row| {
                let [(name, _, _)] = row;
                let kind = Expr::BuildEnum { repr: EnumRepr::U8, variants: row };
                (*name, kind, FieldVis::Pub)
            });
            let bodies = [(A, Expr::BuildStruct { repr: StructRepr::C, fields: &fields })];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            let ty = eval_comptime_type_only(&mut host, &mut arena, A, &[], DEFAULT)?;
            assert_eq!(arena.synthesized_enum_count(), MAX_CACHED_SYNTH_DEPS);
            assert_eq!(eval_comptime_type_only(&mut host, &mut arena, A, &[], DEFAULT)?, ty);
            assert_eq!(host.writes, 0);
        }
        Ok(())
    }

    #[test]
    fn cache_record_cannot_be_relabelled_for_other_arguments() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = arena.prim(PrimType::U8)?;
            let word = arena.prim(PrimType::U32)?;
            let bodies = [(A, Expr::Arg(0))];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            assert_eq!(eval_comptime_type_only(&mut host, &mut arena, A, &[Value::Type(byte)], DEFAULT)?, byte);
            let args = [Value::Type(word)];
            let key = comptime_invocation_key(A, &arena, &args);
            host.record = host.record.map(|(_, entry)| (key, entry));
            assert_eq!(eval_comptime_type_only(&mut host, &mut arena, A, &args, DEFAULT)?, word);
            assert_eq!(host.writes, 2);
        }
        Ok(())
    }

    #[test]
    fn type_constants_resolve_by_key_in_the_active_arena() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut first = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let mut second = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = first.prim(PrimType::U8)?;
            let word = second.prim(PrimType::U32)?;
            assert_eq!(byte, word);
            let key = PrimType::U8.type_key();
            let invalid = ComptimeType(u32::MAX);
            let bodies = [(A, Expr::ConstType(key)), (B, Expr::Const(Value::Type(invalid)))];
            let mut host = Host { bodies: &bodies, constant: Some(byte), ..Host::default() };
            assert_eq!(eval_comptime_type_only(&mut host, &mut first, A, &[], DEFAULT)?, byte);
            assert_eq!(
                eval_comptime_type_only(&mut host, &mut second, A, &[], DEFAULT),
                Err(Error::TypeMismatch { expected: "interned type", arg_index: None }),
            );
            for len in (0u64..).take(MAX_CYCLE_VISITS + 1) {
                let _array = second.array_of(word, len)?;
            }
            let other_byte = second.prim(PrimType::U8)?;
            host.constant = Some(other_byte);
            assert_ne!(other_byte, word);
            assert_eq!(eval_comptime_type_only(&mut host, &mut second, A, &[], DEFAULT)?, other_byte);
            assert_eq!(
                eval_comptime_type_only(&mut host, &mut second, B, &[], DEFAULT),
                Err(Error::Synthesis(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: invalid })),
            );
        }
        Ok(())
    }

    #[test]
    fn type_only_rejects_strings_before_checking_caller_storage() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let bodies = [(A, Expr::Const(Value::Str("literal"))), (B, Expr::Arg(1))];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            let args = [Value::Bool(true), Value::Str("literal")];
            for inputs in [args.as_slice(), &[]] {
                assert_eq!(
                    eval_comptime_type_only(&mut host, &mut arena, A, inputs, DEFAULT),
                    Err(Error::TypeMismatch { expected: "type", arg_index: None }),
                );
            }
            assert_eq!(
                eval_comptime_type_only(&mut host, &mut arena, B, &args, DEFAULT),
                Err(Error::TypeMismatch { expected: "type", arg_index: Some(1) }),
            );
            assert_eq!(host.writes, 0);
        }
    }

    #[test]
    fn mismatched_arena_slot_is_recomputed() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut first = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let mut second = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = first.prim(PrimType::U8)?;
            let word = second.prim(PrimType::U32)?;
            let other_byte = second.prim(PrimType::U8)?;
            assert_eq!(byte.0, 0);
            assert_eq!(word, byte);
            assert_ne!(other_byte, word);
            let bodies = [(A, Expr::Arg(0))];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            for (arena, expected) in [(&mut *first, byte), (&mut *second, other_byte)] {
                let args = [Value::Type(expected)];
                assert_eq!(eval_comptime_type_fn(&mut host, arena, A, &args, DEFAULT)?, Value::Type(expected));
            }
            assert_eq!(host.writes, 2);
            assert_eq!(host.record.map(|(_, entry)| entry.ty()), Some(other_byte));
        }
        Ok(())
    }

    #[test]
    fn mismatches_identify_only_direct_arguments() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let args = [Value::Int(0), Value::Bool(false), Value::Int(2)];
            let one = Expr::Const(Value::Int(1));
            let flag = Expr::Const(Value::Bool(true));
            let fields = [("bad", Expr::Arg(2), FieldVis::Pub)];
            for (body, expected, arg_index) in [
                (Expr::If { cond: &Expr::Arg(2), then_branch: &one, else_branch: &one }, "bool", Some(2)),
                (Expr::Eq(&Expr::Arg(1), &one), "integer", Some(1)),
                (Expr::Eq(&Expr::Arg(1), &Expr::Arg(2)), "bool", Some(2)),
                (Expr::Add(&Expr::Arg(1), &one), "integer", Some(1)),
                (Expr::Sub(&one, &Expr::Arg(1)), "integer", Some(1)),
                (Expr::Sub(&one, &flag), "integer", None),
                (Expr::Transform { kind: StructTransformKind::Partial, inner: &Expr::Arg(2) }, "type", Some(2)),
                (Expr::BuildStruct { repr: StructRepr::C, fields: &fields }, "type", Some(2)),
            ] {
                let bodies = [(A, body)];
                let mut host = Host { bodies: &bodies, ..Host::default() };
                assert_eq!(
                    eval_comptime_type_fn(&mut host, &mut arena, A, &args, DEFAULT),
                    Err(Error::TypeMismatch { expected, arg_index }),
                );
            }
        }
    }

    #[test]
    fn enum_payload_and_out_of_range_tags_have_distinct_errors() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let invalid = |value| Error::InvalidDiscriminant { arg_index: None, value };
            for (body, expected) in [
                (Expr::BuildEnum { repr: EnumRepr::U8, variants: &[("A", Some(-1), &[])] }, invalid(-1)),
                (Expr::BuildEnum { repr: EnumRepr::U8, variants: &[("A", Some(256), &[])] }, invalid(256)),
                (Expr::BuildEnum { repr: EnumRepr::U16, variants: &[("A", Some(65536), &[])] }, invalid(65536)),
                (Expr::BuildEnum {
                    repr: EnumRepr::U8, variants: &[("A", Some(255), &[]), ("B", None, &[])],
                }, invalid(256)),
                (Expr::BuildEnum {
                    repr: EnumRepr::U8, variants: &[("A", None, &[Expr::Arg(1)])],
                }, Error::UnsupportedEnumPayload),
            ] {
                let bodies = [(A, body)];
                let mut host = Host { bodies: &bodies, ..Host::default() };
                assert_eq!(eval_comptime_type_fn(&mut host, &mut arena, A, &[], DEFAULT), Err(expected));
            }
        }
    }

    #[test]
    fn enum_implicit_discriminant_follows_explicit_tag() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let body = Expr::BuildEnum {
                repr: EnumRepr::U8,
                variants: &[("Start", Some(7), &[]), ("Stop", None, &[])],
            };
            let bodies = [(A, body)];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            let ty = eval_comptime_type_fn(&mut host, &mut arena, A, &[], DEFAULT)?.ty(None)?;
            let Some(entry) = arena.get_synthesized_enum_by_ty(ty) else { panic!("missing enum") };
            let [start, stop] = arena.synthesized_enum_variants(entry) else { panic!("expected two variants") };
            assert_eq!((start.discriminant, stop.discriminant), (7, 8));
        }
        Ok(())
    }

    #[test]
    fn conditional_is_lazy_and_arithmetic_is_checked() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let one = Expr::Const(Value::Int(1));
            let add = Expr::Add(&Expr::Arg(0), &one);
            let cond = Expr::Eq(&add, &Expr::Const(Value::Int(42)));
            let then_branch = Expr::Sub(&add, &one);
            let bodies = [(A, Expr::If { cond: &cond, then_branch: &then_branch, else_branch: &Expr::Arg(1) })];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            for (n, expected) in [
                (41, Ok(Value::Int(41))),
                (0, Err(Error::ArgOutOfBounds { index: 1, count: 1 })),
                (i128::MAX, Err(Error::IntOverflow)),
            ] {
                assert_eq!(eval_comptime_type_fn(&mut host, &mut arena, A, &[Value::Int(n)], DEFAULT), expected);
            }
            assert_eq!(host.writes, 0);
        }
    }

    #[test]
    fn direct_and_mutual_cycles_report_the_repeated_invocation() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let args = [Value::Type(arena.prim(PrimType::U32)?)];
            let key = comptime_invocation_key(A, &arena, &args);
            for target in [A, B] {
                let bodies = [
                    (A, Expr::Call { function: target, args: &[Expr::Arg(0)] }),
                    (B, Expr::Call { function: A, args: &[Expr::Arg(0)] }),
                ];
                let mut host = Host { bodies: &bodies, ..Host::default() };
                let limits = ComptimeEvalLimits { fuel: 4, ..DEFAULT };
                assert_eq!(
                    eval_comptime_type_fn(&mut host, &mut arena, A, &args, limits),
                    Err(Error::Cycle { function: A, args_digest: key.comptime_args_digest }),
                );
                assert_eq!(host.writes, 0);
            }
        }
        Ok(())
    }

    #[test]
    fn independent_fuel_and_depth_limits() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let bodies = [(A, Expr::Call { function: B, args: &[] }), (B, Expr::Const(Value::Bool(true)))];
            let mut host = Host { bodies: &bodies, ..Host::default() };
            for (fuel, max_depth, expected) in [
                (1, 2, Err(Error::FuelExhausted)),
                (2, 1, Err(Error::DepthExceeded)),
                (2, 2, Ok(Value::Bool(true))),
            ] {
                let limits = ComptimeEvalLimits { fuel, max_depth };
                assert_eq!(eval_comptime_type_fn(&mut host, &mut arena, A, &[], limits), expected);
            }
        }
    }

    #[test]
    fn canonical_digest_uses_type_keys_and_utf8_byte_lengths() -> Result<(), Error> {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut arena = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let mut other = LinearGuard::new(ComptimeTypeArena::new(), |a: ComptimeTypeArena| a.drop_with(alloc));
            let byte = arena.prim(PrimType::U8)?;
            let _word = other.prim(PrimType::U32)?;
            let second = other.prim(PrimType::U8)?;
            assert_ne!(byte, second);
            let args = |ty| [Value::Type(ty), Value::Int(-9), Value::Bool(true), Value::Str("é")];
            let expected = |prefix: &[u8]| {
                let mut h = Hasher::new("blaze-consteval type function arguments 1");
                h.update(prefix).update(&[0]).update(&PrimType::U8.type_key().0);
                h.update(&[1]).update(&(-9i128).to_le_bytes());
                h.update(&[2, 1, 3]).update(&2u64.to_le_bytes()).update(&[0xc3, 0xa9]);
                h.finish().0
            };
            assert_eq!(hash_comptime_type_args(&arena, &args(byte)), expected(&[]));
            assert_eq!(hash_comptime_type_args(&other, &args(second)), expected(&[]));
            let key = ComptimeTypeKey { def_id: ContentId(A.0), comptime_args_digest: expected(&A.0) };
            assert_eq!(comptime_invocation_key(A, &arena, &args(byte)), key);
            assert_eq!(comptime_invocation_key(A, &other, &args(second)), key);
            let other_key = comptime_invocation_key(B, &arena, &args(byte));
            assert_ne!(other_key.comptime_args_digest, key.comptime_args_digest);
        }
        Ok(())
    }
}
