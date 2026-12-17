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
        write!(text, "{i}").unwrap();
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

macro_rules! index_hash {
    ($($id:ty),+ $(,)?) => {
        $(impl ContentHash for $id {
            fn hash_into(&self, h: &mut StableHasher) {
                h.u32(self.0);
            }
        })+
    };
}

index_hash!(ExprId, PatId, StmtId, PathIdx, ScopeId);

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
        h.tag(*self as u8);
    }
}

impl LangItem {
    /// Every live lang item in increasing record-tag order. Use `of_tag` to decode.
    pub const ALL: [LangItem; 113] = {
        use LangItem::*;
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

    /// The lang item whose tag (`as u8`) is `tag`, or `None` for a byte no item has.
    pub fn of_tag(tag: u8) -> Option<LangItem> {
        let index = usize::from(tag) - usize::from(tag >= Self::DropWith as u8);
        let item = *Self::ALL.get(index)?;
        (item as u8 == tag).then_some(item)
    }
}
