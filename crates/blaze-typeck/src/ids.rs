//! The small portable names the driver passes around: item keys, identifiers, node indices,
//! ranges, and the primitive kinds both type forms share.

#![deny(blaze::std_use)]

use crate::hash::{ContentHash, StableHasher};

/// A fn pointer's ABI and safety: the solver's type, one home for both type forms.
pub use blaze_solve::{Abi, FnPtrHeader, Safety};

/// An item's portable identity (docs/plan/design/bottom.md, section 3 "Identity and keys"). Becomes `blaze_id::ItemKey`
/// when blaze-id is at zero third-party crates; until then a 128-bit content id the caller
/// computes from the key's parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemKey(pub u128);

impl ContentHash for ItemKey {
    fn hash_into(&self, h: &mut StableHasher) {
        h.u128(self.0);
    }
}

pub use blaze_zir::body::form::{ExprId, FloatTy, IntTy, List, Mutbl, Name, PatId, PathIdx, ScopeId, StmtId, UintTy};

/// A positional field named by index is the field the world names by its decimal text (the
/// Reference, "Struct expressions": a tuple struct's fields are named by decimal integers,
/// `S { 0: x }`, the same field `s.0` reads under "Tuple indexing expressions"); the bug
/// this guards was `p.0` looked up as `Name(0)`.
#[test]
fn a_positional_name_is_its_decimal_text() {
    use core::fmt::Write;

    for i in [0u32, 1, 9, 10, 99, 100, 4_294_967_295] {
        let mut text = blaze_own::FixedString::<10>::new();
        assert_eq!(write!(text, "{i}"), Ok(()));
        assert_eq!(Name::of_index(i), Name::of(&text), "{i}");
    }
}

impl ContentHash for Name {
    fn hash_into(&self, h: &mut StableHasher) {
        h.u64(self.0);
    }
}

/// Content hash of a structural record's sorted canonical field names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RecordSchema(pub u64);

impl RecordSchema {
    /// The empty closed structural record `{}`.
    pub const EMPTY: RecordSchema = RecordSchema(
        StableHasher::new("record-schema").bytes(&0u64.to_le_bytes()).finish(),
    );

    /// The empty open row-polymorphic record `{ ..R }`.
    pub const OPEN_EMPTY: RecordSchema = RecordSchema(
        StableHasher::new("open-record-schema").bytes(&0u64.to_le_bytes()).finish(),
    );

    /// Computes the closed schema hash from canonical sorted field names.
    pub fn of_sorted_names(names: &[Name]) -> RecordSchema {
        let mut h = StableHasher::new("record-schema");
        h.u64(blaze_own::blaze_int::Cast::<usize, u64>::widen(names.len()));
        for &name in names {
            h.u64(name.0);
        }
        RecordSchema(h.finish())
    }

    /// Computes the open row-polymorphic schema hash from canonical sorted explicit field names
    /// (distinct domain from [`Self::of_sorted_names`]; its `Record(schema, list)` carries the
    /// open row tail type as `list[names.len()]`).
    pub fn of_open_sorted_names(names: &[Name]) -> RecordSchema {
        let mut h = StableHasher::new("open-record-schema");
        h.u64(blaze_own::blaze_int::Cast::<usize, u64>::widen(names.len()));
        for &name in names {
            h.u64(name.0);
        }
        RecordSchema(h.finish())
    }

    /// Returns `true` iff a `Record(schema, list)` with `names_len` explicit field names and
    /// `list_len` total list entries carries an open row tail at `list[names_len]`.
    #[inline]
    pub const fn is_open_arity(names_len: usize, list_len: u32) -> bool {
        list_len != 0 && blaze_own::blaze_int::idx(list_len - 1) == names_len
    }

    /// Deterministic synthetic key under which anonymous record type-level field defaults are
    /// indexed in `World::field_defaults`.
    pub fn defaults_key(self) -> ItemKey {
        let mut lo = StableHasher::new("blaze-typeck record defaults lo");
        lo.u64(self.0);
        let mut hi = StableHasher::new("blaze-typeck record defaults hi");
        hi.u64(self.0);
        ItemKey(u128::from(lo.finish()) | (u128::from(hi.finish()) << 64))
    }

    /// Deterministic owner-scoped `World::field_defaults` key for a structural record type
    /// carrying a non-zero 64-bit `defaults_tag` (falls back to [`Self::defaults_key`] when 0).
    pub fn scoped_defaults_key(self, defaults_tag: u64) -> ItemKey {
        if defaults_tag == 0 {
            return self.defaults_key();
        }
        let mut lo = StableHasher::new("blaze-typeck record defaults lo");
        lo.u64(self.0);
        lo.u64(defaults_tag);
        let mut hi = StableHasher::new("blaze-typeck record defaults hi");
        hi.u64(self.0);
        hi.u64(defaults_tag);
        ItemKey(u128::from(lo.finish()) | (u128::from(hi.finish()) << 64))
    }
}

impl ContentHash for RecordSchema {
    fn hash_into(&self, h: &mut StableHasher) {
        h.u64(self.0);
    }
}

impl ContentHash for ExprId {
    fn hash_into(&self, h: &mut StableHasher) { h.u32(self.0); }
}

impl ContentHash for PatId {
    fn hash_into(&self, h: &mut StableHasher) { h.u32(self.0); }
}

impl ContentHash for StmtId {
    fn hash_into(&self, h: &mut StableHasher) { h.u32(self.0); }
}

impl ContentHash for PathIdx {
    fn hash_into(&self, h: &mut StableHasher) { h.u32(self.0); }
}

impl ContentHash for ScopeId {
    fn hash_into(&self, h: &mut StableHasher) { h.u32(self.0); }
}

/// A byte range relative to the start of the body's item (rule 71): `file:line:col` exists only
/// when printed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Range {
    pub start: u32,
    pub end: u32,
}

/// The edition of the body, which binding modes and never-type fallback depend on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Edition {
    E2015,
    E2018,
    E2021,
    E2024,
}

/// The lang items the driver itself asks for. Each is a question to the world, so a body's
/// read list says which it used.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum LangItem {
    Sized,
    Copy,
    Deref,
    DerefMut,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
    BitAndAssign,
    BitOrAssign,
    BitXorAssign,
    ShlAssign,
    ShrAssign,
    Neg,
    Not,
    PartialEq,
    PartialOrd,
    Index,
    IndexMut,
    FnOnce,
    FnMut,
    Fn,
    // What the trait solver asks (blaze-solve's `Lang`).
    MetaSized,
    PointeeSized,
    Clone,
    Send,
    Sync,
    Unpin,
    Drop,
    Destruct,
    Tuple,
    Unsize,
    CoerceUnsized,
    DispatchFromDyn,
    FnPtrTrait,
    /// `FnOnce::Output`.
    FnOnceOutput,
    Pointee,
    /// `Pointee::Metadata`.
    Metadata,
    DynMetadata,
    DiscriminantKind,
    /// `DiscriminantKind::Discriminant`.
    Discriminant,
    PhantomData,
    OwnedBox,
    /// `core::ffi::CStr` (lang "CStr"): a C string literal's referent.
    CStr,
    ManuallyDrop,
    // What `.await` and `format_args!` ask (`Expr::Await`, `Expr::FormatArgs`).
    /// The trait `Future`.
    Future,
    /// The trait `IntoFuture`; `.await` is typed `<T as IntoFuture>::Output`.
    IntoFuture,
    /// The struct `core::fmt::Arguments` (`format_arguments`), `format_args!`'s type.
    FormatArguments,
    /// The trait `fmt::Display` (`{}`).
    FmtDisplay,
    /// The trait `fmt::Debug` (`{:?}`).
    FmtDebug,
    /// The trait `fmt::LowerHex` (`{:x}`).
    FmtLowerHex,
    /// The trait `fmt::UpperHex` (`{:X}`).
    FmtUpperHex,
    /// The trait `fmt::Octal` (`{:o}`).
    FmtOctal,
    /// The trait `fmt::Binary` (`{:b}`).
    FmtBinary,
    /// The trait `fmt::LowerExp` (`{:e}`).
    FmtLowerExp,
    /// The trait `fmt::UpperExp` (`{:E}`).
    FmtUpperExp,
    /// The trait `fmt::Pointer` (`{:p}`).
    FmtPointer,
    // Fns the lowering calls.
    PanicBoundsCheck,
    // What a desugaring's path names (blaze-zir's `LangItem`, `BodyPath::lang`), answered by
    // `World::lang_path` as a definition: a fn, a variant's ctor or a struct.
    /// `IntoIterator::into_iter`, by `for`.
    IntoIterIntoIter,
    /// `Iterator::next`, by `for`.
    IteratorNext,
    /// `Option::Some`, by `for`.
    OptionSome,
    /// `Option::None`, by `for`.
    OptionNone,
    /// `Try::branch`, by `?`.
    TryTraitBranch,
    /// `FromResidual::from_residual`, by `?`.
    TryTraitFromResidual,
    /// `ControlFlow::Continue`, by `?`.
    ControlFlowContinue,
    /// `ControlFlow::Break`, by `?`.
    ControlFlowBreak,
    /// The struct `Range`, by `a..b`.
    Range,
    /// The struct `RangeFrom`, by `a..`.
    RangeFrom,
    /// The struct `RangeTo`, by `..b`.
    RangeTo,
    /// The struct `RangeFull`, by `..`.
    RangeFull,
    /// `RangeInclusive::new`, by `a..=b`.
    RangeInclusiveNew,
    /// The struct `RangeToInclusive`, by `..=b`.
    RangeToInclusive,
    /// `IntoFuture::into_future`, by `.await`.
    IntoFutureIntoFuture,
    /// `Future::poll`, by `.await`.
    FuturePoll,
    /// `Pin::new_unchecked`, by `.await`.
    PinNewUnchecked,
    /// `core::future::get_context`, by `.await`.
    GetContext,
    /// `Poll::Ready`, by `.await`.
    PollReady,
    /// `Poll::Pending`, by `.await`.
    PollPending,
    /// `Future::Output` (`future_output`): the solver's builtin projection of an async
    /// block's future. Last, so the earlier items keep their content hashes.
    FutureOutput,
    /// `Try::from_output`, by a `try` block's tail. After the rest, for their hashes.
    TryTraitFromOutput,
    /// The auto trait `Freeze` (`freeze`): no interior mutability (core/src/marker.rs).
    /// Constant promotion asks it (rules/promote.rs). Last, for the earlier items' hashes.
    Freeze,
    // What an async closure's bounds ask (blaze-solve async_fn.rs; the library's
    // core/src/ops/async_function.rs). After the rest, for their hashes.
    /// The trait `AsyncFn` (`async_fn`).
    AsyncFn,
    /// The trait `AsyncFnMut` (`async_fn_mut`).
    AsyncFnMut,
    /// The trait `AsyncFnOnce` (`async_fn_once`).
    AsyncFnOnce,
    /// `AsyncFnOnce::Output` (`async_fn_once_output`).
    AsyncFnOnceOutput,
    /// `AsyncFnOnce::CallOnceFuture` (`call_once_future`).
    CallOnceFuture,
    /// `AsyncFnMut::CallRefFuture` (`call_ref_future`).
    CallRefFuture,
    /// The trait `From` (`from` / `core::convert::From`), for error-union `?` propagation.
    /// Last, so the earlier items keep their content hashes.
    From,
    /// Compiler-builtin marker trait satisfied by every `enum` ADT (`#[lang = "blaze_enum"]`).
    Enum,
    /// Compiler-builtin marker trait satisfied by every fieldless `enum` ADT (`#[lang = "blaze_unit_enum"]`).
    UnitEnum,
    /// `core::any::TryAsDynCompatible` (`#[lang = "try_as_dyn"]`).
    TryAsDyn,
    /// `core::ffi::VaList` (`#[lang = "va_list"]`): the type of the `...` parameter in a
    /// C-variadic fn definition. Last, so the earlier items keep their content hashes.
    VaList,
    /// `blaze_machine::Request` (`#[lang = "blaze_request"]`): `.do` is typed `<T as Request>::Answer`.
    /// Last, so the earlier items keep their content hashes.
    Request,
    /// `gpu::Uniform<T>` (`#[lang = "blaze_gpu_uniform"]`): workgroup-uniform value wrapper.
    GpuUniform,
    /// `gpu::SubgroupUniform<T>` (`#[lang = "blaze_gpu_subgroup_uniform"]`): subgroup-uniform value wrapper.
    GpuSubgroupUniform,
    /// `gpu::Varying<T>` (`#[lang = "blaze_gpu_varying"]`): per-invocation varying value wrapper.
    GpuVarying,
    /// `blaze_own::Soa<C>` (`#[lang = "blaze_soa"]`): compiler-planned struct-of-arrays container.
    Soa,
    // Tag 108 is retired. Keep every subsequent checked-record tag stable.
    /// `blaze_own::DropWith<C>` (`#[blaze::drop_with]` / `#[lang = "blaze_drop_with"]`): contextual
    /// teardown trait for `#[blaze::linear]` types.
    DropWith = 109,
    /// `Provide<C>` (`#[blaze::provide]` / `#[lang = "blaze_provide"]`): implicit capability
    /// conversion trait (`fn provide(&self) -> C`) for `using` clauses. Last, so earlier items
    /// keep their content hashes.
    Provide,
    /// The standard library function `core::mem::forget`, including its re-exports.
    MemForget,
    /// `core::cmp::Eq` (`#[lang = "blaze_eq"]` or `core::cmp::Eq`), for automatic structural `Eq`
    /// on Blaze-edition all-`pub` structs. Last, so earlier items keep their content hashes.
    Eq,
    /// `core::hash::Hash` (`#[lang = "blaze_hash"]` or `core::hash::Hash`), for automatic
    /// structural `Hash` on Blaze-edition all-`pub` structs.
    Hash,
}

impl LangItem {
    /// For a lang item that is an associated type, its trait's lang item and its name, as the
    /// pinned library declares them (`#[lang = "fn_once_output"] type Output;` in `FnOnce`,
    /// `#[lang = "future_output"] type Output;` in `Future`, `#[lang = "discriminant_type"] type
    /// Discriminant` in `DiscriminantKind`, `#[lang = "metadata_type"] type Metadata` in
    /// `Pointee`). The solver names an associated type by `assoc_def(trait, name)`, so these are
    /// answered from the trait, never by the item's own key (typeck.md, "A closure's
    /// identity").
    pub fn assoc_type(self) -> Option<(LangItem, &'static str)> {
        match self {
            LangItem::FnOnceOutput => Some((LangItem::FnOnce, "Output")),
            LangItem::FutureOutput => Some((LangItem::Future, "Output")),
            LangItem::AsyncFnOnceOutput => Some((LangItem::AsyncFnOnce, "Output")),
            LangItem::CallOnceFuture => Some((LangItem::AsyncFnOnce, "CallOnceFuture")),
            LangItem::CallRefFuture => Some((LangItem::AsyncFnMut, "CallRefFuture")),
            LangItem::Discriminant => Some((LangItem::DiscriminantKind, "Discriminant")),
            LangItem::Metadata => Some((LangItem::Pointee, "Metadata")),
            LangItem::Sized | LangItem::Copy | LangItem::Deref | LangItem::DerefMut | LangItem::Add | LangItem::Sub
            | LangItem::Mul | LangItem::Div | LangItem::Rem | LangItem::BitAnd | LangItem::BitOr | LangItem::BitXor
            | LangItem::Shl | LangItem::Shr | LangItem::AddAssign | LangItem::SubAssign | LangItem::MulAssign
            | LangItem::DivAssign | LangItem::RemAssign | LangItem::BitAndAssign | LangItem::BitOrAssign
            | LangItem::BitXorAssign | LangItem::ShlAssign | LangItem::ShrAssign | LangItem::Neg | LangItem::Not
            | LangItem::PartialEq | LangItem::PartialOrd | LangItem::Index | LangItem::IndexMut | LangItem::FnOnce
            | LangItem::FnMut | LangItem::Fn | LangItem::MetaSized | LangItem::PointeeSized | LangItem::Clone
            | LangItem::Send | LangItem::Sync | LangItem::Unpin | LangItem::Drop | LangItem::Destruct | LangItem::Tuple
            | LangItem::Unsize | LangItem::CoerceUnsized | LangItem::DispatchFromDyn | LangItem::FnPtrTrait
            | LangItem::Pointee | LangItem::DynMetadata | LangItem::DiscriminantKind | LangItem::PhantomData
            | LangItem::OwnedBox | LangItem::CStr | LangItem::ManuallyDrop | LangItem::Future | LangItem::IntoFuture
            | LangItem::FormatArguments | LangItem::FmtDisplay | LangItem::FmtDebug | LangItem::FmtLowerHex
            | LangItem::FmtUpperHex | LangItem::FmtOctal | LangItem::FmtBinary | LangItem::FmtLowerExp
            | LangItem::FmtUpperExp | LangItem::FmtPointer | LangItem::PanicBoundsCheck | LangItem::IntoIterIntoIter
            | LangItem::IteratorNext | LangItem::OptionSome | LangItem::OptionNone | LangItem::TryTraitBranch
            | LangItem::TryTraitFromResidual | LangItem::ControlFlowContinue | LangItem::ControlFlowBreak
            | LangItem::Range | LangItem::RangeFrom | LangItem::RangeTo | LangItem::RangeFull
            | LangItem::RangeInclusiveNew | LangItem::RangeToInclusive | LangItem::IntoFutureIntoFuture
            | LangItem::FuturePoll | LangItem::PinNewUnchecked | LangItem::GetContext | LangItem::PollReady
            | LangItem::PollPending | LangItem::TryTraitFromOutput | LangItem::Freeze | LangItem::AsyncFn
            | LangItem::AsyncFnMut | LangItem::AsyncFnOnce | LangItem::From | LangItem::Enum | LangItem::UnitEnum
            | LangItem::TryAsDyn | LangItem::VaList | LangItem::Request | LangItem::GpuUniform
            | LangItem::GpuSubgroupUniform | LangItem::GpuVarying | LangItem::Soa | LangItem::DropWith
            | LangItem::Provide | LangItem::MemForget | LangItem::Eq | LangItem::Hash => None,
        }
    }
}

impl ContentHash for LangItem {
    fn hash_into(&self, h: &mut StableHasher) {
        h.tag(self.tag());
    }
}

impl LangItem {
    /// Every live lang item in increasing record-tag order. Use `of_tag` to decode.
    pub const ALL: [LangItem; 113] = {
        use LangItem::{
            Add, AddAssign, AsyncFn, AsyncFnMut, AsyncFnOnce, AsyncFnOnceOutput, BitAnd,
            BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, CStr, CallOnceFuture,
            CallRefFuture, Clone, CoerceUnsized, ControlFlowBreak, ControlFlowContinue, Copy, Deref,
            DerefMut, Destruct, Discriminant, DiscriminantKind, DispatchFromDyn, Div, DivAssign,
            Drop, DropWith, DynMetadata, Enum, Eq, FmtBinary, FmtDebug, FmtDisplay, FmtLowerExp,
            FmtLowerHex, FmtOctal, FmtPointer, FmtUpperExp, FmtUpperHex, Fn, FnMut, FnOnce,
            FnOnceOutput, FnPtrTrait, FormatArguments, Freeze, From, Future, FutureOutput,
            FuturePoll, GetContext, GpuSubgroupUniform, GpuUniform, GpuVarying, Hash, Index,
            IndexMut, IntoFuture, IntoFutureIntoFuture, IntoIterIntoIter, IteratorNext,
            ManuallyDrop, MemForget, MetaSized, Metadata, Mul, MulAssign, Neg, Not, OptionNone,
            OptionSome, OwnedBox, PanicBoundsCheck, PartialEq, PartialOrd, PhantomData,
            PinNewUnchecked, Pointee, PointeeSized, PollPending, PollReady, Provide, Range,
            RangeFrom, RangeFull, RangeInclusiveNew, RangeTo, RangeToInclusive, Rem, RemAssign,
            Request, Send, Shl, ShlAssign, Shr, ShrAssign, Sized, Soa, Sub, SubAssign, Sync,
            TryAsDyn, TryTraitBranch, TryTraitFromOutput, TryTraitFromResidual, Tuple, UnitEnum,
            Unpin, Unsize, VaList,
        };
        [
            Sized, Copy, Deref, DerefMut, Add, Sub, Mul, Div, Rem, BitAnd, BitOr, BitXor, Shl, Shr, AddAssign, SubAssign, MulAssign, DivAssign, RemAssign, BitAndAssign, BitOrAssign,
            BitXorAssign, ShlAssign, ShrAssign, Neg, Not, PartialEq, PartialOrd, Index, IndexMut, FnOnce, FnMut, Fn, MetaSized, PointeeSized, Clone, Send, Sync, Unpin, Drop, Destruct, Tuple,
            Unsize, CoerceUnsized, DispatchFromDyn, FnPtrTrait, FnOnceOutput, Pointee, Metadata, DynMetadata, DiscriminantKind, Discriminant, PhantomData, OwnedBox, CStr, ManuallyDrop, Future,
            IntoFuture, FormatArguments, FmtDisplay, FmtDebug, FmtLowerHex, FmtUpperHex, FmtOctal, FmtBinary, FmtLowerExp, FmtUpperExp, FmtPointer, PanicBoundsCheck, IntoIterIntoIter,
            IteratorNext, OptionSome, OptionNone, TryTraitBranch, TryTraitFromResidual, ControlFlowContinue, ControlFlowBreak, Range, RangeFrom, RangeTo, RangeFull, RangeInclusiveNew,
            RangeToInclusive, IntoFutureIntoFuture, FuturePoll, PinNewUnchecked, GetContext, PollReady, PollPending, FutureOutput, TryTraitFromOutput,
            Freeze,
            AsyncFn, AsyncFnMut, AsyncFnOnce, AsyncFnOnceOutput, CallOnceFuture, CallRefFuture,
            From, Enum, UnitEnum, TryAsDyn, VaList, Request,
            GpuUniform, GpuSubgroupUniform, GpuVarying,
            Soa, DropWith, Provide, MemForget, Eq, Hash,
        ]
    };

    /// Stable record tags. Tag 108 was retired and must remain unassigned.
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Sized => 0,
            Self::Copy => 1,
            Self::Deref => 2,
            Self::DerefMut => 3,
            Self::Add => 4,
            Self::Sub => 5,
            Self::Mul => 6,
            Self::Div => 7,
            Self::Rem => 8,
            Self::BitAnd => 9,
            Self::BitOr => 10,
            Self::BitXor => 11,
            Self::Shl => 12,
            Self::Shr => 13,
            Self::AddAssign => 14,
            Self::SubAssign => 15,
            Self::MulAssign => 16,
            Self::DivAssign => 17,
            Self::RemAssign => 18,
            Self::BitAndAssign => 19,
            Self::BitOrAssign => 20,
            Self::BitXorAssign => 21,
            Self::ShlAssign => 22,
            Self::ShrAssign => 23,
            Self::Neg => 24,
            Self::Not => 25,
            Self::PartialEq => 26,
            Self::PartialOrd => 27,
            Self::Index => 28,
            Self::IndexMut => 29,
            Self::FnOnce => 30,
            Self::FnMut => 31,
            Self::Fn => 32,
            Self::MetaSized => 33,
            Self::PointeeSized => 34,
            Self::Clone => 35,
            Self::Send => 36,
            Self::Sync => 37,
            Self::Unpin => 38,
            Self::Drop => 39,
            Self::Destruct => 40,
            Self::Tuple => 41,
            Self::Unsize => 42,
            Self::CoerceUnsized => 43,
            Self::DispatchFromDyn => 44,
            Self::FnPtrTrait => 45,
            Self::FnOnceOutput => 46,
            Self::Pointee => 47,
            Self::Metadata => 48,
            Self::DynMetadata => 49,
            Self::DiscriminantKind => 50,
            Self::Discriminant => 51,
            Self::PhantomData => 52,
            Self::OwnedBox => 53,
            Self::CStr => 54,
            Self::ManuallyDrop => 55,
            Self::Future => 56,
            Self::IntoFuture => 57,
            Self::FormatArguments => 58,
            Self::FmtDisplay => 59,
            Self::FmtDebug => 60,
            Self::FmtLowerHex => 61,
            Self::FmtUpperHex => 62,
            Self::FmtOctal => 63,
            Self::FmtBinary => 64,
            Self::FmtLowerExp => 65,
            Self::FmtUpperExp => 66,
            Self::FmtPointer => 67,
            Self::PanicBoundsCheck => 68,
            Self::IntoIterIntoIter => 69,
            Self::IteratorNext => 70,
            Self::OptionSome => 71,
            Self::OptionNone => 72,
            Self::TryTraitBranch => 73,
            Self::TryTraitFromResidual => 74,
            Self::ControlFlowContinue => 75,
            Self::ControlFlowBreak => 76,
            Self::Range => 77,
            Self::RangeFrom => 78,
            Self::RangeTo => 79,
            Self::RangeFull => 80,
            Self::RangeInclusiveNew => 81,
            Self::RangeToInclusive => 82,
            Self::IntoFutureIntoFuture => 83,
            Self::FuturePoll => 84,
            Self::PinNewUnchecked => 85,
            Self::GetContext => 86,
            Self::PollReady => 87,
            Self::PollPending => 88,
            Self::FutureOutput => 89,
            Self::TryTraitFromOutput => 90,
            Self::Freeze => 91,
            Self::AsyncFn => 92,
            Self::AsyncFnMut => 93,
            Self::AsyncFnOnce => 94,
            Self::AsyncFnOnceOutput => 95,
            Self::CallOnceFuture => 96,
            Self::CallRefFuture => 97,
            Self::From => 98,
            Self::Enum => 99,
            Self::UnitEnum => 100,
            Self::TryAsDyn => 101,
            Self::VaList => 102,
            Self::Request => 103,
            Self::GpuUniform => 104,
            Self::GpuSubgroupUniform => 105,
            Self::GpuVarying => 106,
            Self::Soa => 107,
            Self::DropWith => 109,
            Self::Provide => 110,
            Self::MemForget => 111,
            Self::Eq => 112,
            Self::Hash => 113,
        }
    }

    /// Decode a stable record tag, rejecting retired or unassigned values.
    pub fn of_tag(tag: u8) -> Option<LangItem> {
        let index = usize::from(tag) - usize::from(tag >= Self::DropWith.tag());
        let item = *Self::ALL.get(index)?;
        (item.tag() == tag).then_some(item)
    }
}

#[test]
fn lang_item_tags_round_trip_with_the_reserved_gap() {
    assert_eq!(LangItem::of_tag(108), None);
    for item in LangItem::ALL {
        assert_eq!(LangItem::of_tag(item.tag()), Some(item));
    }
}
