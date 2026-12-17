//! The seam between a front end and the runner's back half (rule 78: a choice between
//! strategies is a type parameter at one seam). [`FrontEnd`] is every question run.rs's back
//! half (consts, statics, the instance loop, the code builder's [`blaze_build::Adts`], the
//! entry's shape) asks of a front end; [`crate::run::build_with`] is generic over it.
//!
//! The front end that answers is front2: the whole program read at once
//! ([`crate::front2::program::Front2Program`]) or read item by item as the back half asks
//! ([`crate::front2::program::lazy::LazyProgram`]). A question front2 cannot answer yet is a
//! typed refusal naming it.

use std::alloc::Global;
use std::vec::Vec;

use blaze_build::layout::ReprAttrs;
use blaze_build::{Abi, Intrinsic, PanicConst, StaticItem};
use blaze_ids::ContentId;
use blaze_typeck::zir::TypeckBody;
use blaze_own::Alloc;
use blaze_typeck::{
    Adt, Checked, ExprId, FnSig, ItemKey, LangItem, List, PTy, PTys, PatId, PortableTys,
    ResolveError,
};

use crate::front_words::{At, FnKind, FnLang, LitTexts};
use crate::run::{Named, RunError};

/// The seam's types that name the ambient heap today, each under ONE name (rule 30), so a
/// program that forwards the seam (tests/front_equal) names no allocator of its own and the
/// sweep that hands the seam an allocator changes these three lines.
pub type CheckedBodies = Vec<Option<Checked<'static>>, Global>;
/// As [`CheckedBodies`]: a constant's or static's data record as the seam hands it.
pub type SeamData = blaze_build::data::DataRecord<Global>;
/// As [`CheckedBodies`]: a coroutine's state recipe as the seam hands it.
pub type SeamRecipe = blaze_borrow::lower::state_recipe::StateRecipe<Global>;

/// Why [`FrontEnd::source_position`] gave no line and column: one home in blaze-build (rule 30),
/// where a caller site's [`blaze_build::SiteGap::Placement`] names it too.
pub use blaze_build::PositionGap;

/// The fns the back half calls on its own account, with no call any checked body recorded:
/// the one list both front ends answer from, so each tables the same set. A front end that
/// tables only what it walks starts its walk at each one the program's world declares.
impl FnLang {
    pub const ALL: [FnLang; 14] = [
        FnLang::PanicBoundsCheck,
        FnLang::DropInPlace,
        FnLang::EhPersonality,
        FnLang::PanicCannotUnwind,
        FnLang::PanicConst(PanicConst::AddOverflow),
        FnLang::PanicConst(PanicConst::SubOverflow),
        FnLang::PanicConst(PanicConst::MulOverflow),
        FnLang::PanicConst(PanicConst::DivOverflow),
        FnLang::PanicConst(PanicConst::RemOverflow),
        FnLang::PanicConst(PanicConst::NegOverflow),
        FnLang::PanicConst(PanicConst::ShrOverflow),
        FnLang::PanicConst(PanicConst::ShlOverflow),
        FnLang::PanicConst(PanicConst::DivByZero),
        FnLang::PanicConst(PanicConst::RemByZero),
    ];

    /// Its `#[lang = ".."]` name.
    pub const fn lang(self) -> &'static str {
        match self {
            FnLang::PanicBoundsCheck => "panic_bounds_check",
            FnLang::DropInPlace => "drop_in_place",
            FnLang::EhPersonality => "eh_personality",
            FnLang::PanicCannotUnwind => "panic_cannot_unwind",
            FnLang::PanicConst(p) => p.lang(),
        }
    }

    pub fn named(lang: &str) -> Option<FnLang> {
        FnLang::ALL.into_iter().find(|l| l.lang() == lang)
    }

    /// The `#[lang = ".."]` names a library declares this fn under, the pinned core's first.
    /// The pinned core (library/core/src/ptr/mod.rs) declares the glue as
    /// `#[lang = "drop_glue"] pub(crate) const unsafe fn drop_glue<T: PointeeSized>(_: &mut T)`
    /// (the public `drop_in_place` is only `#[rustc_diagnostic_item = "ptr_drop_in_place"]`
    /// and calls it); a `#![no_core]` program written to the older form declares
    /// `#[lang = "drop_in_place"] unsafe fn drop_in_place<T: ?Sized>(_: *mut T)`. Both are one
    /// fn of one type parameter and one thin-or-wide pointer parameter, built as the glue.
    pub const fn declared_as(self) -> &'static [&'static str] {
        match self {
            FnLang::PanicBoundsCheck => &["panic_bounds_check"],
            FnLang::DropInPlace => &["drop_glue", "drop_in_place"],
            FnLang::EhPersonality => &["eh_personality"],
            FnLang::PanicCannotUnwind => &["panic_cannot_unwind"],
            FnLang::PanicConst(p) => p.declared_as(),
        }
    }
}

/// A lang item core marks that the front end could not answer: the item and why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LangRefusal {
    pub item: LangItem,
    pub why: &'static str,
}

/// One function as the back half reads it, borrowed from its front end.
#[derive(Clone, Copy)]
pub struct FnFacts<'a> {
    pub key: ItemKey,
    /// Its path from the crate root, for messages.
    pub path: &'a str,
    pub at: At,
    /// The item's text: what its body's ranges are relative to.
    pub text: &'a str,
    pub kind: FnKind,
    pub abi: Abi,
    /// The symbol an outside fn is called by.
    pub symbol: &'a str,
    /// The symbol it is exported as.
    pub export: Option<&'a str>,
    /// Its body in the checker's form, with its literals' texts. Read its type indices
    /// through [`FrontEnd::body_types`] at this function's row.
    pub body: Option<(&'a TypeckBody, &'a LitTexts)>,
    pub const_fn: bool,
    /// A `where const` condition of its owner: evaluated at each selection, never on its own.
    pub condition: bool,
}

impl FnFacts<'_> {
    pub fn named(&self) -> Named {
        Named { path: self.path.into(), at: self.at }
    }
}

/// Path taken inside the timed portion of a body check.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeRecordSource {
    World,
    Supplied,
    Check,
    InlineFor,
}

/// Per-subphase timings collected inside one [`FrontEnd::check_one`] call when a monotonic clock is
/// attached via [`FrontEnd::set_clock`], drained by [`crate::run::make_one`] into `LowerBreakdown`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct CheckTimings {
    pub open_names_ns: u64,
    pub lower_body_ns: u64,
    /// Includes inference on a miss, or importing the checked columns and
    /// filing closures and opaque witnesses. Excludes the typing adapter's
    /// earlier snapshot lookup, singleflight wait and later persistence.
    pub type_record_ns: u64,
    /// Absent when no body reached the type phase.
    pub type_record_source: Option<TypeRecordSource>,
    /// Owner inference rounds within Check, excluding fills between rounds.
    pub rounds: u32,
    pub rounds_ns: u64,
    /// Owner and dependency heads, constants, statics, object and coroutine
    /// facts, and the lowering retained for future instances of this owner.
    pub table_facts_ns: u64,
    /// Both ADT closure passes. Head filling includes opaque owner resolution.
    pub fact_adts_ns: u64,
    pub fact_heads_ns: u64,
    pub fact_opaque_ns: u64,
    /// Coroutine, closure, operator and formatting heads, then object tables.
    pub fact_lang_ns: u64,
    pub fact_objects_ns: u64,
    /// Subsets of table_facts_ns spent locating and evaluating data dependencies.
    pub fact_consts_ns: u64,
    pub fact_statics_ns: u64,
}

/// What the back half asks of a front end. Functions are told apart by a dense index in
/// `0..fn_count()`; `entry()` is the one the program starts at.
pub trait FrontEnd {
    fn fn_count(&self) -> usize;
    fn function(&self, i: usize) -> Option<FnFacts<'_>>;
    /// Purity of a constant call in the caller's edition. An error identifies
    /// the item whose head or defining unit is missing.
    fn const_eval_call_decision(&self, caller: ItemKey, callee: ItemKey) -> Result<blaze_driver::world_hooks::ConstCallDecision, ItemKey>;
    /// All declaration flags, including the mode used to select executable owners.
    fn fn_sig_meta(&self, key: ItemKey) -> blaze_build::FnSigMeta<'_>;
    /// The declaration used to map call arguments, including omitted inputs.
    fn fn_call_sig(&self, item: ItemKey) -> Option<FnSig<'_>> {
        self.sig(self.fn_index(item)?)
    }
    /// Call plans are addressed by source expression even after verification erasure.
    /// Front ends with positional calls only have no permutation to supply.
    fn call_arg_binding(&self, _owner: ItemKey, _call: ExprId) -> Option<&blaze_typeck::ArgBindingPlan> {
        None
    }
    /// A missing default for an omitted input is a lowering error.
    fn fn_param_default(&self, _item: ItemKey, _slot: usize) -> Option<blaze_build::ParamDefault> {
        None
    }

    /// For a C-variadic foreign fn `key` (`...` last), its declared parameter count; `None`
    /// for any other fn.
    fn c_variadic(&self, key: ItemKey) -> Option<u32> {
        self.fn_sig_meta(key).c_variadic
    }
    /// For fn `key` under `#[rustc_legacy_const_generics(i, ..)]`, the listed argument
    /// positions (blaze-build `Adts::legacy_const_generics`); empty for any other fn.
    fn legacy_const_generics(&self, key: ItemKey) -> &[u32] {
        self.fn_sig_meta(key).legacy_const_generics
    }
    fn entry(&self) -> Option<usize>;
    /// Types of heads, including the return type in `rust_start`.
    fn types(&self) -> PTys<'_>;
    /// The type indices in the body lent by `function(i)`. A front that lowers every
    /// body into its head table uses the common view.
    fn body_types(&self, _i: usize) -> PTys<'_> {
        self.types()
    }
    /// A call in fn `i`'s body of `item` at ground `args`, as the instance that runs: a trait's
    /// fn as the selected impl's (`blaze_typeck::resolve_instance` in `i`'s world).
    fn resolve(
        &self,
        i: usize,
        item: ItemKey,
        args: List,
        ground: &mut PortableTys<'_>,
    ) -> Result<(ItemKey, List), ResolveError>;
    /// Whether `ty: trait_` holds in fn `i`'s world, by the checker's own solver
    /// (`blaze_typeck::holds`): an impl the language gives counts as a written one does (a
    /// tuple's, a closure's, a fn item's or a fn pointer's `Copy`; clone_shim.rs asks it).
    fn holds(
        &self,
        i: usize,
        trait_: ItemKey,
        ty: PTy,
        ground: &mut PortableTys<'_>,
    ) -> Result<bool, ResolveError>;
    /// Whether `trait_<args..>` holds in fn `i`'s world (supports multi-argument traits such as
    /// `PartialEq<Rhs>` alongside unary traits).
    fn holds_args(
        &self,
        i: usize,
        trait_: ItemKey,
        args: &[PTy],
        ground: &mut PortableTys<'_>,
    ) -> Result<bool, ResolveError>;
    /// ADT `adt`'s `Drop` impl, by the ADT's item alone in fn `i`'s world (blaze-typeck
    /// `adt_drop_impl`): a `Drop` impl covers every instance of its ADT (E0366/E0367), so no
    /// argument is imported and nothing is selected. Its scratch lives in `alloc`, the caller's.
    fn adt_drop_impl(
        &self,
        i: usize,
        drop_trait: ItemKey,
        adt: ItemKey,
        alloc: Alloc<'_>,
    ) -> Result<Option<ItemKey>, ResolveError>;
    /// Makes what the instance questions (`resolve`, `selects`, `adt_drop_impl`, `normalize`)
    /// asked and found unmade since the last call, as the body check makes its world's fills
    /// (front2 check.rs `make_all`): an instance's arguments meet shapes no check asked (a
    /// generic body's `F: FnMut(char) -> bool` read at `IsWhitespace` asks `MultiCharEq`'s
    /// impls at `IsWhitespace`, the blanket among them). `Ok(false)` when nothing was asked:
    /// the question's `Missing` is then its refusal. Fn `i` names a refusal.
    fn make_asked(&mut self, i: usize) -> Result<bool, crate::run::RunError>;
    fn sig(&self, i: usize) -> Option<FnSig<'_>>;
    fn fn_index(&self, key: ItemKey) -> Option<usize>;
    /// For a generic `inline for` function at row `i` instantiated at concrete ground `args`
    /// (in `ground`), returns the tabled monomorphized specialization row if one was built.
    fn specialized_row(&self, _i: usize, _args: &[PTy], _ground: PTys<'_>) -> Option<usize>;
    /// On-demand specialization of a generic `inline for` function at row `i` for concrete ground
    /// `args` (in `ground`). Returns `Ok(Some((spec_row, checked)))` when row `i` has generic
    /// `inline for` loops (`checked` is `Some` the first time the specialization is created or
    /// handed over, `None` when already cached), or `Ok(None)` for ordinary functions.
    fn specialize_inline_for(
        &mut self,
        _i: usize,
        _args: &[PTy],
        _ground: PTys<'_>,
    ) -> Result<Option<(usize, Option<Checked<'static>>)>, RunError>;
    /// Each soft-float routine's fn in the program's compiler_builtins, found by its exported
    /// name (front2/builtins_shim.rs `find`, INTRINSICS.md 3.5): asked once a run by the record
    /// walk's maker; `alloc` holds the scratch. `Builtins::NOT_LOOKED_UP`: an `f128` operation
    /// is refused naming its routine.
    fn soft_float_routines(&self, alloc: Alloc<'_>) -> crate::front2::builtins_shim::Builtins;
    /// The ABI fn `key` is declared with: a fact of its head, never of its body (the
    /// Reference, "Functions": "Functions may qualify their signatures with an ABI"). The
    /// builder asks it of every fn it builds or calls (`Adts::abi`), a dynamic call's trait fn
    /// included, whose body the program may leave out.
    fn fn_abi(&self, key: ItemKey) -> Option<Abi>;
    /// Every body checked, by index: `None` for a fn without one. A body with any diagnostic
    /// or gap is a refusal, never a `Some`.
    fn check_all(&mut self) -> Result<Vec<Option<Checked<'static>>, Global>, RunError>;
    /// Returns checked bodies taken by [`FrontEnd::check_all`] so a multi-entry program (a test
    /// suite) can build further entries without losing earlier checks.
    fn restore_checked(&mut self, _checked: &mut [Option<Checked<'static>>]) {}
    /// The digest of fn `i`'s checked body's read list (front2 body_reads.rs), `checked` the
    /// body [`FrontEnd::check_all`] handed over for `i`: what a code record's key holds of what
    /// the check read. `None` where none was filed, which the caller refuses by name.
    fn body_reads(
        &self,
        i: usize,
        checked: &Checked<'static>,
    ) -> Option<crate::front2::body_reads::ReadsDigest>;
    /// D106: makes fn `key`'s row, lowers and checks its ONE body, and makes what that body's
    /// build asks the `&self` getters (its callees' heads, the ADT rows its types name, its
    /// constants, statics and dyn tables): its index and its checked body, handed over owned
    /// (as `check_all` hands them). `Ok(None)`: no such fn, or it has no checked body. Asked
    /// once per key per run (run/make_one.rs `MakerState::ensure`). The default refuses by name:
    /// a front end that checks only the whole program has no one-body form.
    fn check_one(&mut self, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError>;
    /// D106: the row of fn item `key` made from its HEAD alone, once, no body checked: its
    /// index. Two kinds ask it. A ctor (a tuple struct's or tuple variant's,
    /// [`FrontEnd::ctor_of`] answers it) has no body to check (`check_one` lowers a body), and
    /// the record walk builds its instance as a fn (blaze-build `build_ctor_fn`). And a fn
    /// item whose TYPE an instance's ground arguments hold (`Option::map` at `F` =
    /// `NonZero::new`'s type, run/make_one.rs `held_owners`): the build reads its ABI and
    /// signature (`Adts::abi`) as it builds the call `f(x)`, and the body that named the item
    /// as a value may have been found by its record, so no check of this run made its head.
    /// `Ok(None)`: no row for it. A front end that tables every row up front answers by
    /// [`FrontEnd::fn_index`].
    fn head_row(&mut self, key: ItemKey) -> Result<Option<usize>, RunError> {
        Ok(self.fn_index(key))
    }
    /// Registers an item named by a persisted read before asking for its head.
    fn prepare_local_read(&mut self, _key: ItemKey, _enclosers: &[ItemKey]) {}
    /// Loads a static value named by a persisted read.
    fn prepare_static_read(&mut self, key: ItemKey) -> Result<bool, RunError> {
        Ok(self.static_item(key).is_some())
    }
    /// Whether a missing ADT is known to be absent in today's program.
    fn adt_is_gone(&self, _adt: ItemKey) -> bool {
        false
    }
    /// D106: the instance of fn `i` the walk asked for is made; a lazy program may drop that
    /// body's lowering and literals. Nothing by default.
    fn done(&mut self, i: usize) {
        let _ = i;
    }
    fn fn_lang(&self, l: FnLang) -> Option<ItemKey>;
    /// The `drop` lang trait and its `drop` fn.
    fn drop_trait(&self) -> Option<(ItemKey, Option<ItemKey>)>;
    /// The `#[blaze::drop_with]` lang trait and its `drop_with` fn.
    fn drop_with_trait(&self) -> Option<(ItemKey, Option<ItemKey>)> {
        None
    }
    /// Whether ADT `adt` carries `#[blaze::linear]`.
    fn adt_is_linear(&self, _adt: ItemKey) -> bool {
        false
    }
    /// Whether ADT `adt` carries `#[blaze::holds]` (parametric linear container).
    fn adt_is_holds(&self, _adt: ItemKey) -> bool {
        false
    }
    /// Whether ADT `adt` is a bulk-reclaimed bump allocator (`#[blaze::bump_alloc]` on the ADT,
    /// or implements `#[lang = "blaze_bump_alloc"]` `BumpAlloc`), allowing 0-instruction elision
    /// of `DropWith` calls on `!needs_drop` payloads.
    fn adt_is_bump_alloc(
        &self,
        _i: usize,
        _adt: ItemKey,
        _alloc: Alloc<'_>,
    ) -> Result<bool, ResolveError> {
        Ok(false)
    }
    /// The type table holding [`Self::drop_with_impls`] pattern `PTy`s (may be live `store.tys`
    /// after `make_asked` fills impl headers on demand).
    fn drop_with_types(&self) -> PTys<'_> {
        self.types()
    }
    /// Returns all `DropWith<C>` impl patterns registered for `shape` (all pattern `PTy`s in
    /// [`Self::drop_with_types`]). Returns `Err(ResolveError::Missing(_))` when impls for `shape`
    /// have not been loaded yet (so the caller can invoke [`Self::make_asked`] and retry).
    fn drop_with_impls<'a>(
        &self,
        _i: usize,
        _drop_with_trait: ItemKey,
        _shape: blaze_typeck::Shape,
        alloc: Alloc<'a>,
    ) -> Result<crate::guarded::OwnedVec<'a, crate::front2::drop_with::ImplPattern>, ResolveError>
    {
        Ok(crate::guarded::OwnedVec::new_in(alloc))
    }
    /// The item core marks as `item`: `Ok(None)` where the program's crates mark none; a
    /// marked item the front end cannot read is a refusal naming it, never a panic.
    fn lang_item(&self, item: LangItem) -> Result<Option<ItemKey>, LangRefusal>;
    fn lang_trait_fn(&self, trait_: LangItem, name: &str) -> Option<ItemKey>;
    /// The `report` method of `#[lang = "termination"]` (`std::process::Termination::report`),
    /// if the program's crates declare `#[lang = "termination"]`.
    fn termination_report(&self) -> Option<ItemKey>;
    /// Trait `t` as a trait object sees it (blaze-build's `Adts::object_trait`); `None` where
    /// the front end made no table of it (the builder then refuses the vtable by name).
    fn object_trait(&self, t: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>>;
    /// Returns the owning trait `ItemKey` when `method` is a trait method declaration
    /// (`FnKind::Trait`), used by Phase 2 reference/Box witness-table generic analysis.
    fn trait_of_method(&self, _method: ItemKey) -> Option<ItemKey> {
        None
    }
    /// A MAKE ASKS FOR WHAT IT READS (D194, 2026-11-21): the build asked
    /// [`FrontEnd::object_trait`] of trait `t` and found no table, so the record walk's make
    /// (run/make_one.rs `make_instance`) asks for it here by name and builds again. The table of
    /// `t` and of every supertrait under it is made from their heads alone, so what an instance
    /// is built with never depends on which bodies this program checked before (a `dyn` that
    /// only an instance's ground arguments hold: core's `<&mut F as FnMut>::call_mut` at
    /// `F = dyn FnMut(..)`). `Ok(true)`: made; `Ok(false)`: this front end makes none here
    /// (one that tables every trait up front, or `t`'s table is there already), and the build's
    /// `NoTrait` is the refusal. A trait whose table cannot be made is the front end's refusal
    /// by name. The default makes nothing.
    fn object_table(&mut self, t: ItemKey) -> Result<bool, RunError> {
        let _ = t;
        Ok(false)
    }
    /// A MAKE ASKS FOR WHAT IT READS (D194), as [`FrontEnd::object_table`]: before an instance
    /// of `owner` is built (run/make_one.rs `make_instance`), the heads its `#[track_caller]`
    /// sites count from ([`FrontEnd::caller_site`]): for a body-local `owner`, each enclosing
    /// item's, which before came only from a check of the enclosing body this program happened
    /// to make. A head that cannot be made is the front end's refusal by name; one the ask could
    /// not serve stays the site's typed gap (`blaze_build::SiteGap::NoEnclosingRow`). The default
    /// asks nothing: a front end that files every head up front.
    fn site_heads(&mut self, owner: ItemKey) -> Result<(), RunError> {
        let _ = owner;
        Ok(())
    }
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>>;
    /// An item's name for messages, where the front end can give it.
    fn item_named(&self, key: ItemKey) -> Option<Box<str>>;
    /// The item paths `type_name` and the validity assertions print (`blaze_build::Adts::type_names`).
    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames>;
    /// Why a survey left `key` out of the program (a reached fn whose check failed, an ADT row
    /// not made, a fn with no head or no body): the build's "no ABI", "no ADT row" and "no
    /// callee" refusals of a call or a type naming it then say this cause instead of only the
    /// symptom. `None` in a run (a run stops at the first such cause).
    fn left_out(&self, key: ItemKey) -> Option<&str>;
    /// Whether fn `key` is NOUNWIND (front2 program/head_abi.rs `BuildAbi`): its ABI is of the
    /// Reference's "non-unwinding" category ("C", "system"; not "Rust", "rust-call" or an ABI
    /// ending in "-unwind"), or it is `#[rustc_nounwind]`. For a fn with a body: a panic that
    /// reaches its edge aborts (blaze-build's `Adts::nounwind`); for a foreign declaration: a
    /// call of it never unwinds. `None`: not tabled; the builder then refuses an `extern` body
    /// under `panic = unwind` by name.
    fn nounwind(&self, key: ItemKey) -> Option<bool>;
    /// Function code-generation attributes (`#[inline]`, `#[inline(always)]`, `#[inline(never)]`, `#[cold]`).
    fn fn_attrs(&self, key: ItemKey) -> blaze_lir::func::FnAttrs;
    /// Whether fn `key` is `#[track_caller]`: its own signature says so, or it is a trait
    /// impl's method whose trait declares the method so (the Reference, "The `track_caller`
    /// attribute": an impl's method inherits it). `None`: not tabled, the trait's declaration
    /// not tabled, or a front end that does not answer; blaze-build then passes no location and
    /// refuses what depends on one by name.
    fn track_caller(&self, _key: ItemKey) -> Option<bool>;
    /// Where the call at `expr` of `owner`'s body is, item-relative (rule 71): the file as the
    /// program sees it, `owner`, and the expression's first byte from the item's first, or the
    /// outermost macro call's when the call is in an expansion. `Err`: the step that gave no
    /// place ([`blaze_build::SiteGap`]: `owner` not live, a fact not made, a front end that does
    /// not answer).
    fn caller_site(
        &self,
        _owner: ItemKey,
        _expr: blaze_typeck::ExprId,
    ) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap>;
    /// Where byte `offset` of `owner`'s lowered body text stands, in [`FrontEnd::caller_site`]'s
    /// item-relative form (rule 71): the same rule as [`FrontEnd::caller_site`], taking the
    /// body-relative byte offset directly (as AIR statements keep in `Span::lo`).
    fn caller_site_at(
        &self,
        _owner: ItemKey,
        _offset: u32,
    ) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap>;
    /// Where fn `item` is defined, in [`FrontEnd::caller_site`]'s form (blaze-build
    /// `Adts::def_site`: rustc's `def_span`, the first token after the fn's outer attributes
    /// and doc comments). `Err`: the step that gave no place, as [`FrontEnd::caller_site`]'s.
    fn def_site(&self, _item: ItemKey)
    -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap>;
    /// The first byte of expression `expr` of `owner`'s body counted from `owner`'s first, with
    /// no file: a trap row's site (blaze-build `Adts::expr_site`). By default the offset of
    /// [`FrontEnd::caller_site`]'s answer; the lazy front end answers from the body alone, so
    /// an item whose file has no shown path (a toolchain crate's) still has one.
    fn expr_site(&self, owner: ItemKey, expr: blaze_typeck::ExprId) -> Option<u32>;
    /// The line and the column (each from 1; the column in chars) of byte `site` of item
    /// `item`'s text, from the item's present first byte in today's text of its file and that
    /// file's line starts: what a `#[track_caller]` `Location`'s line and column are when the
    /// program is placed (rule 71: the code record holds only `item` and `site`).
    fn source_position(&self, item: ItemKey, site: u32) -> Result<(u32, u32), PositionGap>;
    /// The program's Rust start (front2/start.rs): `Some` for a Rust-edition root with a root
    /// `fn main() -> T`, which starts through the library's `#[lang = "start"]` item
    /// (`lang_start::<T>`) called by the C entry shim (blaze-build start.rs), in the program's
    /// own process (run.md piece 6). `None` for a blaze edition (bstd's hosted entry, or `fn
    /// main()` called directly until run.md piece 13).
    fn rust_start(&self) -> Option<&crate::front2::start::RustStart>;
    /// The item the library marks `#[lang = "name"]`, for the builder's own items the
    /// checker's `LangItem` has no variant for (front2/coroutines.rs: the `Poll` enum, the
    /// `Pin` struct, the coroutine resume fn). `None`: no such mark; the builder then refuses
    /// the form by name.
    fn lang_named(&self, name: &str) -> Option<ItemKey>;
    /// The state recipe of `owner`'s async block `ordinal` (blaze-borrow state_recipe.rs:
    /// its saved locals as types), made WITH the owner's check (front2 coroutine_recipes.rs):
    /// what run/lay_states.rs lays the state out from. `Some(Err)`: the block's flow was refused
    /// (the refusal); `None`: no such block, or a front end that makes no recipes (the old
    /// front): a state it needs is then refused by name.
    fn coroutine_recipe(
        &self,
        _owner: ItemKey,
        _ordinal: u32,
    ) -> Option<
        Result<
            &blaze_borrow::lower::state_recipe::StateRecipe<Global>,
            blaze_borrow::lower::Refusal,
        >,
    >;
    /// The fn whose head made the opaque type `opaque` (an `impl Trait` in its return type, an
    /// `async fn`'s future), and the opaque's index among that fn's. `None`: no head of the
    /// program made it, or a front end that does not answer.
    fn opaque_of(&self, _opaque: ItemKey) -> Option<(ItemKey, u32)>;
    /// If `opaque` is an RPITIT default-body twin (`rpitit::default_key`), returns the source
    /// opaque key stored in `store.opaques` and `done.hidden`; otherwise returns `opaque`.
    fn opaque_filed(&self, opaque: ItemKey) -> ItemKey;
    /// Ensures the defining head (and RPITIT default row, if a twin) for `opaque` is loaded in
    /// the front end's store. Returns `Ok(true)` if new state was loaded.
    fn opaque_head(&mut self, _opaque: ItemKey) -> Result<bool, crate::run::RunError> {
        Ok(false)
    }
    /// The fn that defines the `impl Trait` types of type alias `alias` (an [`Self::opaque_of`]
    /// owner whose index is an alias's: front2 tait.rs `of_alias`), by its checker key: the fn
    /// whose check record holds their hidden types (front2 tait.rs `defining_fn`, the
    /// `#[define_opaque(alias)]` fn). `Err`: why none was found.
    fn alias_definer(&self, _alias: ItemKey) -> Result<ItemKey, crate::front2::tait::DefinerMiss>;
    /// The fn whose check record holds the hidden type of the opaque type `opaque`, the one
    /// that must be checked before a layout reads it: its [`Self::opaque_of`] owner, or for a
    /// type alias's `impl Trait` (the owner row is the alias) the alias's
    /// [`Self::alias_definer`]. An alias is no fn and has no body: taken for the fn to check,
    /// its check refused "NotAHead(.., \"a type alias\")" (tests/local_statics.rs
    /// `an_alias_opaque_whose_defining_fn_is_not_called_is_laid_out`). `None`: no head made it;
    /// `Some(Err)`: an alias whose defining fn was not found, and why.
    fn opaque_definer(
        &self,
        opaque: ItemKey,
    ) -> Option<Result<ItemKey, crate::front2::tait::DefinerMiss>> {
        let (owner, index) = self.opaque_of(opaque)?;
        Some(if crate::front2::tait::of_alias(index) {
            self.alias_definer(owner)
        } else {
            Ok(owner)
        })
    }
    /// The cause of the last `normalize` that gave no type (the trait by name, `Self`'s form,
    /// the solver's error or "no answer"): the build's `Projection` refusal then names it.
    fn last_projection(&self) -> Option<Box<str>>;
    /// Constant item `item`'s value as the front end evaluated it (front2 evaluates every
    /// constant a checked body reads, once, when the program is made); `None` where it made
    /// none.
    fn const_record(
        &self,
        item: ItemKey,
    ) -> Option<&blaze_build::data::DataRecord<std::alloc::Global>>;
    /// The value of `need` (a constant read by path, or a `const { .. }` block) at ground
    /// arguments `args` (types of `from`, the build's ground table), evaluated now: the
    /// build's instance loop pulls each need of an instance before it walks it
    /// (front2/const_at.rs). The front end may check a body or make an impl row it has not
    /// made yet. Asked only of a
    /// front end whose [`FrontEnd::evaluates_at_args`] is true. `build` carries the build's
    /// closure and coroutine tables: closure or coroutine types among `args` (`Box::new` at a
    /// closure or async block reads `<T as SizedTypeProperties>::LAYOUT`) are laid out from it.
    fn const_at(
        &mut self,
        need: crate::front2::const_at::ConstNeed,
        from: blaze_typeck::PTys<'_>,
        args: &[blaze_typeck::PTy],
        build: crate::front2::const_at::BuildFacts<'_>,
    ) -> Result<blaze_build::data::DataRecord<Global>, crate::front2::const_at::ConstAtWhy>;
    /// The fn instance that key `key` names in a constant's record this front end evaluated
    /// (a [`FrontEnd::const_record`] or [`FrontEnd::const_at`] answer holding
    /// `DataTarget::Fn(key)`), its arguments copied into `ground` (the build's): the record
    /// names the instance it made each fn word from (blaze-consteval `ConstRecord::fns`), so
    /// the answer is read, never searched for. `None` where no record of it names the key
    /// (refused by the builder as `BuildError::NoConstFnInstance`).
    fn const_fn_instance(
        &self,
        key: blaze_build::InstanceKey,
        ground: &mut PortableTys<'_>,
        scratch: Alloc<'_>,
    ) -> Option<blaze_build::Instance>;
    /// The vtable reference that key `key` names in a constant's or static's record this front
    /// end evaluated (`DataTarget::Vtable(key)`), its types copied into `ground`: the record
    /// names the table it made each vtable word from (blaze-consteval `ConstRecord::vtables`).
    fn const_vtable_ref(
        &self,
        key: blaze_build::vtable::VtableKey,
        ground: &mut PortableTys<'_>,
        scratch: Alloc<'_>,
    ) -> Option<blaze_build::vtable::VtableRef>;
    /// Whether the build pulls each instance's constants at its ground arguments from
    /// [`FrontEnd::const_at`] (front2), or the front end evaluates constants only at no
    /// arguments, as records the build reads.
    fn evaluates_at_args(&self) -> bool;
    /// Every `static` item's record as the front end evaluated it, sorted by key (front2
    /// evaluates every static its bodies name, once, when the program is made: front2
    /// statics.rs); empty where it made none. run.rs `static_image` places them.
    fn static_records(&self) -> &[(ItemKey, blaze_build::data::DataRecord<std::alloc::Global>)];
    /// `format_args!` expression `e` of `owner`'s body as the builder reads its template
    /// ([`blaze_build::Adts::format_template`]); `None` where the front end made none (the
    /// builder refuses it by name).
    fn format_template(&self, _owner: ItemKey, _e: ExprId) -> Option<&[blaze_build::FmtPiece<'_>]>;
    /// The pinned core's `rt::Argument` constructor for `trait_`
    /// ([`blaze_build::Adts::fmt_argument_new`]); `None` where the front end found none.
    fn fmt_argument_new(&self, _trait_: blaze_typeck::FmtTrait) -> Option<ItemKey>;
    /// The struct `core::fmt::rt::Argument` (`#[lang = "format_argument"]`).
    fn fmt_argument_adt(&self) -> Option<ItemKey>;
    fn int_lit(&self, owner: ItemKey, e: ExprId) -> Option<u128>;
    fn int_pat(&self, owner: ItemKey, p: PatId) -> Option<u128>;
    fn string(&self, owner: ItemKey, e: ExprId) -> Option<&[u8]>;
    /// Float literal `e` of `owner`'s body, its text rounded to the nearest `f64` and to the
    /// nearest `f32` (each rounded once, from the text): the back half picks by the type the
    /// check gave it. `None`: the front end did not read it (the builder refuses it).
    fn float_lit(&self, owner: ItemKey, e: ExprId) -> Option<(u64, u32)>;
    /// Float literal pattern `p` of `owner`'s body (`Pat::Lit` or `Pat::NegLit`): its
    /// magnitude's text rounded to the nearest `f64` and `f32`, as [`FrontEnd::float_lit`].
    fn float_pat(&self, owner: ItemKey, p: PatId) -> Option<(u64, u32)>;
    /// String or byte string literal pattern `p` of `owner`'s body: its bytes, unescaped.
    fn str_pat(&self, owner: ItemKey, p: PatId) -> Option<&[u8]>;
    /// The projection `<args[0] as trait_<args[1..]>>::name` at ground `args` (in `ground`),
    /// normalized by the front end's solver (`blaze_typeck::normalize_projection`): `Ok(None)`
    /// when it is not normalized (the builder refuses it by name).
    fn normalize(
        &self,
        trait_: ItemKey,
        name: blaze_typeck::Name,
        args: &[PTy],
        ground: &mut PortableTys<'_>,
    ) -> Result<Option<PTy>, ResolveError>;
    /// ADT `key`'s `#[repr(..)]`, as its head read it. `Err(Missing { item: key })` when the
    /// head is not made yet (a lazy front notes it for `make_asked`): never a default
    /// `repr(Rust)`, which would make the answer depend on what was asked first (D194).
    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, blaze_build::layout::Missing>;
    /// ADT `key`'s valid range of its one scalar (`rustc_layout_scalar_valid_range_start` and
    /// `_end`, as its head read them): what the layout narrows the scalar to and takes niches
    /// outside of. The default range: the whole scalar. `Err(Missing)` as [`Self::repr`].
    fn valid_range(
        &self,
        key: ItemKey,
    ) -> Result<blaze_build::layout::ValidRange, blaze_build::layout::Missing>;
    fn intrinsic(&self, item: ItemKey) -> Option<Intrinsic>;
    fn static_item(&self, key: ItemKey) -> Option<StaticItem>;
    /// Static `key`'s C symbol when an `extern` block declares it (the Reference, "External
    /// blocks", "Statics": no initializer, its storage the foreign object's): its place is
    /// that symbol and it has no record. `None` for any other static.
    fn foreign_static(&self, key: ItemKey) -> Option<&str>;
    /// Variant `variant` of enum `adt`'s discriminant value, explicit or implicit; `None` is
    /// its index.
    /// `Err(Missing { item: adt })` when the enum's head is not made yet (as [`Self::repr`]),
    /// never `None`, which would number its variants by index.
    fn discriminant(
        &self,
        adt: ItemKey,
        variant: u32,
    ) -> Result<Option<i128>, blaze_build::layout::Missing>;
    fn ctor_of(&self, key: ItemKey) -> Option<(ItemKey, u32)>;
    /// Syntax gate inherited by a source item's body. Synthetic owners may have no source crate.
    fn verification_enabled(&self, key: ItemKey) -> Option<parser::VerificationEnabled>;
    /// The fn's code identity: what its instances' keys are made from.
    fn code_of(&self, i: usize) -> Option<ContentId>;
    /// Source item text of fn row `i`, available even when the row was opened via `head_row` or
    /// `check_one_typed` without re-lowering from source. Returns `None` for synthetic/textless rows.
    fn item_text(&self, i: usize) -> Option<&str> {
        let t = self.function(i)?.text;
        (!t.is_empty()).then_some(t)
    }
    /// Enclosing `impl<...> ...` header text (before `{`) for an impl method row `i`, available
    /// purely from immutable head metadata without checking any body. Returns `None` for free
    /// functions, trait declarations, constructors, and synthetic/textless rows.
    fn impl_header_text(&self, _i: usize) -> Option<&str> {
        None
    }
    /// Optional command-scoped shared lazy front-end cache (for sharing converged polymorphization
    /// summaries across parallel export workers and worker epoch resets).
    fn shared_front(&self) -> Option<crate::front2::program::lazy::SharedLazyFrontHandle> {
        None
    }
    /// Whether a resolution is independent of the caller and requires no extra
    /// binding reads. Both maker-local and shared caches require this proof
    /// before replaying a Resolve answer in another body.
    fn can_share_resolve(&self, _item: ItemKey, _resolved: Option<ItemKey>) -> bool {
        false
    }
    /// Returns the verified non-local [`SharedKeyOrigin`] of `key` if known to this front end
    /// (allocating any member name in `alloc`). Returns `None` for body-local, synthetic, or
    /// unknown keys.
    fn key_origin(
        &self,
        _key: ItemKey,
        _alloc: blaze_own::SharedAlloc<'static>,
    ) -> Option<crate::front2::program::lazy::shared::SharedKeyOrigin> {
        None
    }
    /// Registers a cached non-local [`SharedKeyOrigin`] for `key` into this front end's key map
    /// when its owning crate and item exist in this program. Returns `true` iff `key` is valid
    /// and registered (or already known) in this program; returns `false` if the origin refers
    /// to an absent crate/item or mismatches `key`.
    fn ensure_key_origin(
        &mut self,
        _key: ItemKey,
        _origin: &crate::front2::program::lazy::shared::SharedKeyOrigin,
    ) -> bool {
        true
    }
    /// Returns `true` iff row `i`'s live body contains any `inline for` loops (which reflect on
    /// concrete generic type parameters and must remain concrete under polymorphization).
    fn has_inline_for(&self, _i: usize) -> bool {
        false
    }
    /// Attaches a monotonic clock for per-subphase `check_one` timing telemetry.
    fn set_clock(&mut self, _clock: blaze_core::wait::Monotonic) {}
    /// Drains the subphase timings recorded by the most recent `check_one` call.
    fn take_check_timings(&mut self) -> CheckTimings {
        CheckTimings::default()
    }
}
