//! blaze's constant evaluator (docs/plan/design/consteval.md): the values the language
//! requires at compile time (`const` items, `static` initialisers, array lengths and const
//! generic arguments, enum discriminants, inline `const` blocks) and the `const fn` calls in
//! them.
//!
//! It interprets the checker's typed body form ([`Typed`]: a [`BodyView`] and its
//! [`Checked`] record) with an explicit work stack, no recursion on the input, a step bound, a
//! memory bound and a call-depth bound ([`Limits`]). Memory has provenance ([`mem`]): an
//! address is an allocation and an offset. A value leaves as a record of bytes and relocations
//! ([`ConstRecord`]), keyed from text before the work ([`RecordKey`]).
//!
//! Every entry point is a pure function of its inputs that returns its result or the record
//! it lacks ([`Outcome::Need`]; docs/plan/design/bottom.md, section 2): the driver gets it
//! and enters again from the top. [`Settle`] is the sans-IO loop a driver runs for that, which
//! names a cycle between constants.
//!
//! The seams:
//! - the checker: [`eval_len`] (an array length or a const generic argument) and
//!   [`eval_discriminant`];
//! - the code builder and the statics' data: [`value_of`] (a const, a static, an inline const).

#![no_std]
#![feature(allocator_api)]
#![forbid(unsafe_code)]

extern crate alloc;

/// The integer and float rules for constant evaluation on bits.
pub mod arith;
pub mod code_id;
pub mod comptime_types;
pub mod const_requires;
mod drop_ask;
mod error;
pub mod layout;
mod lit;
mod machine;
pub mod mem;
mod record;
mod soft;

/// A world, bodies and a store written by hand, for the tests and `examples/cost.rs`.
#[cfg(any(test, feature = "testing"))]
pub mod fixture;
#[cfg(test)]
mod tests;

use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_typeck::{
    AdjustKind, BodyView, Checked, Def, ExprId, Fetch, ItemKey, List, PTy, PTys, PatId, PortableTys, Range, UnionPat,
};

pub use crate::comptime_types::{
    AirBodyProvider, CachedComptimeType, ConstEvalHost, ConstevalTypeHook, HostBodyAdapter,
    COMPTIME_TYPE_RECORD_DOMAIN, ComptimeEnumBuilder, ComptimeStructBuilder, ComptimeTypeError,
    ComptimeTypeEvaluator, ComptimeTypeExpr, ComptimeTypeLimits, ConstEnumEvalResult,
    ConstTypeEvalResult, ConstVal, StructTransform,
    comptime_type_record_key,
};
pub use error::{At, ConstError, Op, PanicPart, Refusal};
pub use layout::{IntRepr, Layout, LayoutCx, LayoutFacts, Layouts, Missing, PtrBytes, ReprAttrs, TagWrite, TargetLayout, ValidRange};
pub use lit::LitError;
pub use machine::{Answer, Codes, Need, NeedKind, Outcome, Settle, eval_discriminant, eval_len, value_of};
pub use record::{ConstFn, ConstRecord, ConstTypeId, ConstVtable, DataAlloc, DataRecord, DataReloc, DataTarget, RecordKey, TypeIdTarget, frt_hash};

pub(crate) fn call_kind(world: &impl ConstWorld, caller: ItemKey, item: ItemKey) -> FnKind {
    let kind = world.fn_kind(item);
    if matches!(kind, FnKind::Const | FnKind::NotConst) && world.const_purity_denied(caller, item) {
        FnKind::NotConst
    } else if kind == FnKind::NotConst && world.is_pure_consteval(caller, item) {
        FnKind::Const
    } else {
        kind
    }
}

/// The written text of every literal of a body, read where the literal was written: the item's
/// own text or a macro expansion's (`ZirBodyView::text_at` of the literal's range). A
/// body's ranges are item-relative sites (rule 71), and a literal made by an expansion has the
/// macro call as its site, so a literal's value is never read at its range: only here.
#[derive(Clone, Copy, Debug, Default)]
pub struct Lits<'b> {
    /// The literals' texts, each at a range of this buffer.
    pub text: &'b str,
    /// Each literal expression, sorted, and its text's range in `text`.
    pub exprs: (&'b [ExprId], &'b [Range]),
    /// Each literal pattern (`Pat::Lit`, `Pat::NegLit`: the minus included), sorted.
    pub pats: (&'b [PatId], &'b [Range]),
}

impl<'b> Lits<'b> {
    /// The written text of literal expression `e`.
    pub fn expr(&self, e: ExprId) -> Option<&'b str> {
        let i = self.exprs.0.binary_search(&e).ok()?;
        let r = self.exprs.1.get(i)?;
        self.text.get(usize::try_from(r.start).ok()?..usize::try_from(r.end).ok()?)
    }

    /// The written text of literal pattern `p`, a leading minus included.
    pub fn pat(&self, p: PatId) -> Option<&'b str> {
        let i = self.pats.0.binary_search(&p).ok()?;
        let r = self.pats.1.get(i)?;
        self.text.get(usize::try_from(r.start).ok()?..usize::try_from(r.end).ok()?)
    }
}

/// One checked body as the evaluator reads it: the body form, its item's text, its literals'
/// texts ([`Lits`]), the text's hash (the body's part of every key that reads it), and the
/// columns of its check. Borrowed, never copied.
#[derive(Clone, Copy, Debug)]
pub struct Typed<'b> {
    pub body: BodyView<'b>,
    /// The item's text: `body`'s ranges are offsets into it.
    pub text: &'b str,
    /// Every literal's written text.
    pub lits: Lits<'b>,
    /// The content hash of the body's text.
    pub hash: ContentId,
    pub types: PTys<'b>,
    /// One per expression: its type before adjustments.
    pub expr_ty: &'b [PTy],
    /// One per pattern.
    pub pat_ty: &'b [PTy],
    /// One per pattern: a binding's type.
    pub local_ty: &'b [PTy],
    /// Adjustments, sorted by expression, each expression's in order: expression, step, the
    /// type it gives.
    pub adjusts: (&'b [ExprId], &'b [AdjustKind], &'b [PTy]),
    /// The resolved callee of each call: expression, fn item, its generic arguments.
    pub callees: (&'b [ExprId], &'b [ItemKey], &'b [List]),
    /// Each named field access: expression, variant, field index.
    pub fields: (&'b [ExprId], &'b [u32], &'b [u32]),
    /// What each value path and struct expression resolved to, sorted.
    pub expr_defs: (&'b [ExprId], &'b [Def]),
    /// What each path, tuple-struct and struct pattern resolved to, sorted.
    pub pat_defs: (&'b [PatId], &'b [Def]),
    /// The generic arguments each constant value path is read at, sorted by expression (a
    /// list of `types`; blaze-typeck `Checked::const_args`): `[Self, trait args..]` for
    /// `Self::NAME`, `T::NAME` or `<T as Tr>::NAME`, the impl's for an inherent impl's.
    pub const_args: (&'b [ExprId], &'b [List]),
    /// Constant pattern arguments in `types`, sorted by pattern, including range bounds.
    pub pat_const_args: (&'b [PatId], &'b [List]),
    /// Each field a base-less struct expression `S { a: 1, .. }` takes from its default
    /// (RFC 3681; blaze-typeck `Checked::default_fields`), sorted by expression then field:
    /// the expression, the field's index in its variant, the default's key (a constant over
    /// the ADT's generics, read at the expression's type's arguments).
    pub default_fields: (&'b [ExprId], &'b [u32], &'b [ItemKey]),
    /// Each field a struct or record update `{ a: 1, ..base }` takes from its base, sorted by
    /// expression then field: the expression, the field's index, its type.
    pub fru_fields: (&'b [ExprId], &'b [u32], &'b [PTy]),
    /// Structural union pattern bindings (`UnionPat::Variant` / `UnionPat::Residual`), sorted by
    /// pattern id.
    pub union_pats: (&'b [PatId], &'b [UnionPat]),
    /// An expression whose rows in `adjusts` are skipped during evaluation (e.g. a `const { .. }`
    /// block or promoted autoref/index base whose adjustments belong to its enclosing expression
    /// in the owner's body, so one immutable `Checked` is shared across all roots of the owner).
    pub skip_adjusts: Option<ExprId>,
}

impl<'b> Typed<'b> {
    /// The body `body`, checked as `checked`, of the item whose text is `text`.
    pub fn new(body: BodyView<'b>, checked: &'b Checked<'_>, text: &'b str, lits: Lits<'b>, hash: ContentId) -> Typed<'b> {
        Typed {
            body,
            text,
            lits,
            hash,
            types: checked.types.view(),
            expr_ty: &checked.expr_ty,
            pat_ty: &checked.pat_ty,
            local_ty: &checked.local_ty,
            adjusts: (checked.adjusts.column::<0>(), checked.adjusts.column::<1>(), checked.adjusts.column::<2>()),
            callees: (checked.callees.column::<0>(), checked.callees.column::<1>(), checked.callees.column::<2>()),
            fields: (checked.fields.column::<0>(), checked.fields.column::<1>(), checked.fields.column::<2>()),
            expr_defs: (checked.expr_defs.column::<0>(), checked.expr_defs.column::<1>()),
            pat_defs: (checked.pat_defs.column::<0>(), checked.pat_defs.column::<1>()),
            const_args: (checked.const_args.column::<0>(), checked.const_args.column::<1>()),
            pat_const_args: (checked.pat_const_args.column::<0>(), checked.pat_const_args.column::<1>()),
            default_fields: (checked.default_fields.column::<0>(), checked.default_fields.column::<1>(), checked.default_fields.column::<2>()),
            fru_fields: (checked.fru_fields.column::<0>(), checked.fru_fields.column::<1>(), checked.fru_fields.column::<2>()),
            union_pats: (checked.union_pats.column::<0>(), checked.union_pats.column::<1>()),
            skip_adjusts: None,
        }
    }

    /// A row found by key must exist in every parallel payload column.
    fn columns_valid(&self) -> bool {
        self.adjusts.0.len() == self.adjusts.1.len() && self.adjusts.0.len() == self.adjusts.2.len()
            && self.callees.0.len() == self.callees.1.len() && self.callees.0.len() == self.callees.2.len()
            && self.fields.0.len() == self.fields.1.len() && self.fields.0.len() == self.fields.2.len()
            && self.expr_defs.0.len() == self.expr_defs.1.len()
            && self.pat_defs.0.len() == self.pat_defs.1.len()
            && self.const_args.0.len() == self.const_args.1.len()
            && self.pat_const_args.0.len() == self.pat_const_args.1.len()
            && self.default_fields.0.len() == self.default_fields.1.len() && self.default_fields.0.len() == self.default_fields.2.len()
            && self.fru_fields.0.len() == self.fru_fields.1.len() && self.fru_fields.0.len() == self.fru_fields.2.len()
            && self.union_pats.0.len() == self.union_pats.1.len()
    }

    /// The index range of `e`'s rows in `self.adjusts`, empty when `self.skip_adjusts == Some(e)`.
    #[inline]
    pub fn adjust_rows(&self, e: ExprId) -> core::ops::Range<usize> {
        if self.skip_adjusts == Some(e) {
            return 0..0;
        }
        let col = self.adjusts.0;
        let lo = col.partition_point(|&k| k < e);
        let hi = col.partition_point(|&k| k <= e);
        lo..hi
    }
}

/// What calling a fn item does in a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    /// A `const fn` with a body: interpreted.
    Const,
    /// Unmarked. Refused unless [`ConstWorld::is_pure_consteval`] authorizes the call.
    NotConst,
    /// A `#[rustc_intrinsic]` fn whose name blaze's one intrinsic table does not hold: refused
    /// as such (`Refusal::UnknownIntrinsic`), a reason the unit's kept code keeps.
    UnknownIntrinsic,
    /// A tuple struct's or variant's constructor.
    Ctor { adt: ItemKey, variant: u32 },
    /// An intrinsic the evaluator computes itself.
    Intrinsic(Intrinsic),
    /// A panic entry of core (`panic`, `panic_str`, `panic_display`, `panic_fmt` and the
    /// `panic_const_*` of the overflow checks): the constant fails with the arguments as the
    /// message's parts.
    Panic,
    /// The world does not hold `Fact`, which the call's kind needs: refused as
    /// `Refusal::FnFact`, a pending refusal (code holding it is compiled again once the world
    /// answers). Never `NotConst`: "not const" is said only of a head read without `const`.
    Missing(Fact),
}

/// A fact about a called fn that the world does not hold (yet): [`FnKind::Missing`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fact {
    /// The callee's written text: the world holds none for it, so its head was not read.
    Text,
    /// The crate the callee is in, or that crate's edition or cfg.
    Crate,
    /// The callee's head is written and did not lower.
    Head,
    /// A `#[rustc_intrinsic]` callee's name.
    IntrinsicName,
    /// An impl's fn's signature, made on use: not made yet.
    Signature,
    /// A trait's fn: its trait's members, not made yet.
    TraitMembers,
    /// The callee's signature was refused by the front end (a gap of its own there).
    SignatureRefused,
    /// The callee's container: neither an impl nor a trait the world keys.
    Container,
    /// The callee is a member that is not a fn (a constant, a type) called as one.
    NotAFn,
    /// The callee has no origin the world knows: no item, no member, no row.
    Origin,
}

impl core::fmt::Display for Fact {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Fact::Text => "its head was not read: no text is held for it",
            Fact::Crate => "its head was not read: its crate, or the crate's edition or cfg, is not known",
            Fact::Head => "its head is written and did not lower",
            Fact::IntrinsicName => "it is a `#[rustc_intrinsic]` and no name is held for it",
            Fact::Signature => "it is an impl's fn whose signature is not made",
            Fact::TraitMembers => "it is a trait's fn whose trait's members are not made",
            Fact::SignatureRefused => "its signature was refused",
            Fact::Container => "it is a member of neither an impl nor a trait",
            Fact::NotAFn => "it is a member that is not a fn",
            Fact::Origin => "it has no library item, no member origin and no signature row",
        })
    }
}

/// The intrinsics, by blaze's one table (`blaze_build::intrinsics`, rule 30): a world answers
/// `FnKind::Intrinsic(Which::named(name)?)`. The evaluator computes the layout queries,
/// `transmute` of plain data (a pointer's bytes stay a pointer), the integer intrinsics
/// (`unchecked_*` overflow refused as `Overflow`), `offset` within its allocation,
/// `discriminant_value`, the hints, `ptr_metadata`, `aggregate_raw_ptr`,
/// `ptr_guaranteed_cmp` (2, "unknown", unless certain) and `const_eval_select` (its const
/// fn); any other row is refused by its name.
pub use blaze_build::intrinsics::Which as Intrinsic;

/// The result of looking up a method on a function lang trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnTraitMethod {
    Found(ItemKey),
    Absent,
    /// The trait exists, but its members have not been loaded yet.
    Pending { trait_: ItemKey },
}

/// Everything the evaluator reads from outside the body. Implemented by the driver over the
/// item layer's and the checker's records; by [`fixture::World`] in the tests.
pub trait ConstWorld: LayoutFacts {
    /// The checked body of `item`: a const, a static, a `const fn`, an inline const, or an
    /// explicit discriminant's expression. `Missing`: not checked yet (the evaluation returns
    /// `Need`); `None`: the item has no body.
    fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>>;
    /// Called on the first execution of a body in this evaluation, including
    /// when a previous evaluation compiled its code.
    fn entered_body(&self, _item: ItemKey) {}
    /// What a call of fn item `item` does.
    fn fn_kind(&self, item: ItemKey) -> FnKind;
    /// In explicit-effect editions, reject impure rows or host authority even for `const fn`.
    fn const_purity_denied(&self, _caller: ItemKey, _callee: ItemKey) -> bool {
        false
    }
    /// Known `Option` ADT key. Worlds without this lang item fall back to a shape check.
    fn option_adt(&self) -> Option<ItemKey> {
        None
    }
    /// Known `Result` ADT key. Worlds without this lang item fall back to a shape check.
    fn result_adt(&self) -> Option<ItemKey> {
        None
    }
    /// In explicit-effect editions, a pure callee with no host authority
    /// (`using ()` or `using alloc`) is evaluable without a `const fn` qualifier.
    fn is_pure_consteval(&self, _caller: ItemKey, _callee: ItemKey) -> bool {
        false
    }
    /// Resolve a precondition to its predicate body, never by spelling.
    fn requires_predicate(&self, _callee: ItemKey, _pred_expr: ExprId) -> Option<const_requires::RequiresPredicate<'_>> {
        None
    }
    /// Checks `#[rustc_const_unstable]` stability when `caller` calls `callee` in const-eval.
    /// Returns `Some(feature)` when `callee` is `#[rustc_const_unstable(feature = ..)]` and
    /// `caller` does not enable that feature (via `#![feature(..)]`,
    /// `#[rustc_allow_const_fn_unstable(..)]`, or `staged_api`). Mirrors `World::const_call`
    /// in `blaze-typeck` so check-time and eval-time enforce the exact same stability gate.
    fn const_unstable_denied(&self, _caller: ItemKey, _callee: ItemKey) -> Option<blaze_typeck::Name> {
        None
    }
    /// The item that runs for an associated fn or const at ground arguments `args` (impl
    /// selection: `blaze_typeck::resolve_instance`); an inherent item resolves to itself.
    fn resolve(&self, item: ItemKey, args: List, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Option<(ItemKey, List)> {
        let _ = (ground, scratch);
        Some((item, args))
    }
    /// Local identity for record keys, function pointers and vtables.
    fn code_id(&self, item: ItemKey) -> ContentId;
    /// The resolved function head before substituting the reflected instance's
    /// arguments. Closures instead carry their signature in `LayoutFacts::closure`.
    /// A world without a signature for this item must return `None`.
    fn code_signature(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>>;
    /// Implementation and dependencies of the reflected item. Worlds without
    /// dependency information must refuse reflection, even for a known symbol.
    /// Include the defining units of nominal arguments supplied by the caller.
    fn transitive_code_id(
        &self, _item: ItemKey, _dependencies: &[ItemKey],
    ) -> Result<ContentId, blaze_build::code_hash::FnCodeHashError> {
        Err(blaze_build::code_hash::FnCodeHashError::MissingWorld)
    }
    /// Whether `item` is a `static` (or `static mut`): its record is then the static's own
    /// memory, and the allocations written through it are marked so (`DataAlloc::mutable`).
    fn is_static(&self, item: ItemKey) -> bool;
    /// The record of value `key`, if it has been made.
    fn record(&self, key: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>>;
    /// The body of variant `variant`'s explicit discriminant (`A = expr`), if it has one.
    fn explicit_discriminant(&self, adt: ItemKey, variant: u32) -> Option<ItemKey>;

    /// Whether ground ADT type `ty` (of `ground`) has a `Drop` impl: its `drop` fn, as
    /// `blaze_build::Adts::drop_impl` answers the builder (one solver call). Read by the
    /// `needs_drop` intrinsic (drop_ask.rs). `None`, the default: this world does not answer,
    /// and `needs_drop` of a type reaching an ADT is refused naming the ADT
    /// ([`Refusal::Missing`]); never a guessed "no impl".
    fn drop_impl(&self, ty: PTy, ground: &mut PortableTys<'_>) -> Option<Result<Option<ItemKey>, blaze_build::BuildError>> {
        let _ = (ty, ground);
        None
    }

    /// Whether ground type `concrete` implements `trait_` at trait arguments `args` (excluding
    /// `Self`, which is `concrete`), as `type_id_vtable` asks (blaze-typeck `select_impl`).
    /// `None`, the default: this world does not answer (`Refusal::Missing`); never a guessed `false`.
    fn implements_trait(&self, concrete: PTy, trait_: ItemKey, args: List, ground: &mut PortableTys<'_>) -> Option<Result<bool, blaze_build::BuildError>> {
        let _ = (concrete, trait_, args, ground);
        None
    }

    /// core's `ManuallyDrop` ADT (`#[lang = "manually_drop"]`), whose value is never dropped:
    /// `Some(None)` when the library declares none. `None`, the default: not answered, refused
    /// as [`ConstWorld::drop_impl`]'s default is.
    fn manually_drop(&self) -> Option<Option<ItemKey>> {
        None
    }

    /// The trait method `which` names (`Fn::call`, `FnMut::call_mut`, `FnOnce::call_once`), as
    /// `blaze_build::Adts::fn_trait_method` answers the builder (rule 30: the same item). A
    /// closure coerced to a fn pointer in a constant points to `FnOnce::call_once` at
    /// `[closure, (args..)]`, the instance blaze-build's `closure_fn_addr` builds.
    /// An absent method refuses the coercion. A pending lookup names the trait to load.
    fn fn_trait_method(&self, _which: blaze_build::FnTrait) -> FnTraitMethod {
        FnTraitMethod::Absent
    }

    /// The `Deref::deref` (`Mutbl::Not`) or `DerefMut::deref_mut` (`Mutbl::Mut`) trait method, as
    /// `blaze_build::Adts::deref_fn` answers the builder (rule 30: the same item). An overloaded
    /// dereference adjustment in a constant resolves this trait method at `[Self]` via
    /// [`ConstWorld::resolve`] and dereferences the reference it returns.
    /// An absent method refuses the dereference. A pending lookup names the trait to load.
    fn deref_method(&self, _mutbl: blaze_typeck::Mutbl) -> FnTraitMethod {
        FnTraitMethod::Absent
    }

    /// The names `type_name` prints a type with (blaze-build type_name.rs): the paths of
    /// items. `None`, the default: `type_name` is refused by name, never printed without them.
    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        None
    }
}

/// The bounds of one evaluation (rule 18): each passed is a typed refusal naming the constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Interpreter instructions, bulk operations and validation work.
    pub steps: u64,
    /// Live bytes of compile-time memory.
    pub memory: u64,
    /// Nested `const fn` calls.
    pub depth: u32,
}

impl Limits {
    /// The defaults: 20 million steps (about a second), 64 MiB, 512 calls deep.
    pub const DEFAULT: Limits = Limits { steps: 20_000_000, memory: 64 << 20, depth: 512 };
}

/// Widen host lengths to the fixed-width record format on supported hosts.
pub(crate) const fn host_count(value: usize) -> u64 {
    #[cfg(target_pointer_width = "64")]
    { u64::from_le_bytes(value.to_le_bytes()) }
    #[cfg(target_pointer_width = "32")]
    {
        let [a, b, c, d] = value.to_le_bytes();
        u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
}

/// Every 32-bit arena index fits on both supported host widths.
pub const fn host_index(value: u32) -> usize {
    #[cfg(target_pointer_width = "32")]
    { usize::from_le_bytes(value.to_le_bytes()) }
    #[cfg(target_pointer_width = "64")]
    {
        let [a, b, c, d] = value.to_le_bytes();
        usize::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
}
