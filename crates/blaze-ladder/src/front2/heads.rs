//! Step 2's store: the lowered heads of structs, enums, unions, traits, impls and fns, filled
//! on demand by a bounded work list. An item asked for is lowered from the names library's
//! text of it (`lower_signature`, one item at a time, under its crate's cfg) and its types are
//! built by [`Builder`]; a [`Why::Need`] lowers that key's head first and tries the item again.
//! A cycle of needs is [`HeadError::Cycle`]. Trait and impl members are read from the item's
//! outline, each lowered alone, a member its crate's cfg turns off left out.
//!
//! Where-clauses are built by [`super::preds`] into [`Store::preds`]; a trait's predicates and
//! fn signatures are [`Want::Members`], apart from its head; an impl's fn's signature is its
//! own [`Want::MemberFn`], made when that fn is used ([`member_fn`]). Not here yet: `where const`
//! clauses (collected, not keyed), attributes (`#[repr]`, ABI, `no_mangle`), consts, statics.

extern crate alloc;

use self::alloc::{alloc::Global, boxed::Box, format, vec::Vec};
use core::fmt;

pub(super) use blaze_driver::edition::effect_edition;
use blaze_driver::edition::UnitDriverConfig;
use blaze_driver::world_hooks::{FnAuthority, FrontFunction, UsingParams};
use blaze_hash::HashMap;
use blaze_hash::cap::Map;
use blaze_id::ItemKey as LibKey;
use blaze_zir::body::machine::sig;
use blaze_zir::body::{CfgAnswer, TextAt, ZirBody, ZirBodyView, form as lf, head};
use crate::guarded::OwnedVec;
use super::rows::RowsError;
use blaze_own::Alloc;
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_scope::crate_roots::TextMarks;
use blaze_surface::{ItemDetail, Range};
use blaze_typeck as tc;
use blaze_typeck::{ItemKey, List, Name, PClause, PNode, PTy, PortableTys};

use super::dyn_ty::Member as DynMember;
use super::head_record::{Head, HeadAt};
use super::heads_regions::{self as hreg, Laid, RegionsRefusal, Scope};
use super::item_site::MarksLost;
use super::tables::recorder::{ReadsFull, Recorder, TableRead};
use super::keys::{KeyClash, Keys, MemberKind, checker_of};
use super::preds::Preds;
use super::source::NamesSource;
use super::type_miss::{HeadMiss, MissOf, TypeMiss};
use super::types::{AliasGap, AliasRegions, AliasSlot, Bounds, Builder, Captures, ContainerParamBound, Env, Heads, HeadsArity, NotLaidWhy, ParamBound, RegionRefusal, RegionSink, SelfGiven, SigPart, SelfTy, Slot, SlotKind, SuperLifetime, SuperLifetimes, TraitAliasHead, Used, Why, intern, intern_list, used_lifetimes};
use blaze_typeck::region_facts::HeadRegions;
use blaze_typeck::regions::{LifetimeParams, Numbering, Region, RegionCol};

/// A heads store's table: in the allocator [`Store::new`] is handed (front2 rows.rs says whose).
type Rows<K, V> = super::rows::Rows<K, V, Alloc<'static>>;
use crate::resolve::Paths;
use crate::guarded::{Covariant, Guarded, format_scratch, guard};

pub(super) use crate::guarded::ExtendScratch;

mod member_fn;
pub use member_fn::{MemberFrame, member_fn_want, member_head_want};

/// The most steps one [`Store::ensure`] takes: past it the needs are a cycle.
const MOST_STEPS: usize = 1 << 16;

/// Why the head of a fn or static declared in a body is refused when it has no body and no
/// `extern` block of that body declares it (`Store::fn_head`): never asked of the names source,
/// which holds no row for an item its body's lowering keys (front2/locals.rs).
const LOCAL_NO_BODY: &str = "a fn or static declared in a body with no body, and no `extern` block of that body declares it (the Reference, [items.fn.body], [items.static.init])";

/// A crate's cfg as blaze-zir asks it: an atom is on when the crate's set holds it, and
/// `cfg(version("..."))` is gated on `#![feature(cfg_version)]` at the crate root.
#[derive(Clone, Copy)]
pub struct CrateCfg<'c> {
    pub atoms: &'c [(&'c str, Option<&'c str>)],
    pub cfg_version: bool,
    pub recursion_limit: u32,
    pub verification: parser::VerificationEnabled,
}

impl<'c> CrateCfg<'c> {
    pub fn of<'n>(names: impl NamesSource<'n>, krate: usize, atoms: &'c [(&'c str, Option<&'c str>)]) -> CrateCfg<'c> {
        CrateCfg {
            atoms,
            cfg_version: names.has_feature(krate, "cfg_version").unwrap_or(false),
            recursion_limit: names.root_attrs(krate).map_or(blaze_zir::body::EXPANSION_DEPTH, |root| root.recursion_limit),
            verification: names.verification_enabled(krate),
        }
    }

    pub fn atoms_only(atoms: &'c [(&'c str, Option<&'c str>)]) -> CrateCfg<'c> {
        CrateCfg { atoms, cfg_version: false, recursion_limit: blaze_zir::body::EXPANSION_DEPTH, verification: parser::VerificationEnabled::Disabled }
    }

    pub(super) fn for_parser(self) -> ParserCfg<'c> {
        ParserCfg { cfg: self, sorted: None }
    }
}

/// The names source supplies sorted atoms, but a public `CrateCfg` can hold any slice.
/// Check the order once on the first miss, so a parse asking no atoms does no index work.
pub(super) struct ParserCfg<'c> {
    cfg: CrateCfg<'c>,
    sorted: Option<bool>,
}

impl blaze_zir::body::Cfg for ParserCfg<'_> {
    fn recursion_limit(&self) -> u32 {
        self.cfg.recursion_limit
    }

    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        let atoms = self.cfg.atoms;
        if atoms.len() > 16 && self.sorted != Some(false) {
            let key = (name, value);
            if atoms.binary_search(&key).is_ok_and(|i| atoms.get(i) == Some(&key)) {
                return CfgAnswer::Yes;
            }
            if *self.sorted.get_or_insert_with(|| atoms.iter().zip(atoms.iter().skip(1)).all(|(a, b)| a <= b)) {
                return CfgAnswer::No;
            }
        }
        blaze_zir::body::Cfg::atom(&mut self.cfg, name, value)
    }

    fn cfg_version_enabled(&self) -> bool {
        self.cfg.cfg_version
    }

    fn verification_enabled(&self) -> parser::VerificationEnabled {
        self.cfg.verification
    }
}

/// Signature parser invocations over one worker's records. A Bodies stretch reads its own
/// count, including unsuccessful lowerings and a seed that froze a head on that worker.
#[derive(Default)]
pub struct HeadLowerings {
    total: core::cell::Cell<u64>,
}

impl HeadLowerings {
    pub fn total(&self) -> u64 {
        self.total.get()
    }

    pub(crate) fn starting<'n>(names: impl NamesSource<'n>) {
        if let Some(count) = names.head_lowerings() {
            count.total.set(count.total().saturating_add(1));
        }
    }
}

impl blaze_zir::body::Cfg for CrateCfg<'_> {
    fn recursion_limit(&self) -> u32 {
        self.recursion_limit
    }

    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        if self.atoms.iter().any(|&(n, v)| n == name && v == value) { CfgAnswer::Yes } else { CfgAnswer::No }
    }

    fn cfg_version_enabled(&self) -> bool {
        self.cfg_version
    }

    fn verification_enabled(&self) -> parser::VerificationEnabled {
        self.verification
    }
}

/// A value's variant name alone (its `Debug` up to its fields): no key, no offset.
pub struct Variant<'v, T>(pub &'v T);

impl<T: fmt::Debug> fmt::Display for Variant<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut name = VariantName { out: f, done: false };
        fmt::write(&mut name, format_args!("{:?}", self.0))
    }
}

/// A writer that passes on the first identifier it is given and drops the rest.
struct VariantName<'w, 'f> {
    out: &'w mut fmt::Formatter<'f>,
    done: bool,
}

impl fmt::Write for VariantName<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if self.done {
            return Ok(());
        }
        let end = text.find(|ch: char| !(ch.is_alphanumeric() || ch == '_')).unwrap_or(text.len());
        if end < text.len() {
            self.done = true;
        }
        self.out.write_str(&text[..end])
    }
}

/// Owned independently of parser scratch, the names source and optional counters.
#[derive(Clone, Debug)]
pub enum Infrastructure {
    Rows(RowsError),
    Narrowed(blaze_own::blaze_int::Narrowed),
    Lowering { item: LibKey, atoms: Vec<Range, Global> },
    BodySource { item: LibKey, cause: blaze_zir::body::TextAt },
    BodyTable { item: LibKey, cause: Box<tc::CheckError> },
    ImplTables { owner: ItemKey, cause: Box<super::buckets::TablesReadError> },
    Frame { owner: ItemKey, cause: std::sync::Arc<blaze_mem::MemError> },
    KeyStorage { item: LibKey, clash: KeyClash },
    Filing { want: Want, at: HeadAt, cause: FilingCause },
}

impl Infrastructure {
    /// Group heads by cause. Nested checker and lookup errors can carry keys
    /// of their own, so render only their tags and key-free details.
    pub fn fmt_reason(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use super::buckets::TablesReadError;

        match self {
            Self::Rows(error) => write!(f, "{error}"),
            Self::Narrowed(error) => write!(f, "{error}"),
            Self::Lowering { atoms, .. } if atoms.is_empty() => f.write_str("malformed lowering input"),
            Self::Lowering { .. } => f.write_str("unanswered cfg atoms"),
            Self::BodySource { cause, .. } => write!(f, "malformed lowered body source: {}", Variant(cause)),
            Self::BodyTable { cause, .. } => {
                f.write_str("the body's type table: ")?;
                fmt_check_reason(cause, f)
            }
            Self::ImplTables { cause, .. } => match cause.as_ref() {
                TablesReadError::Lookup(error) => write!(f, "an impl table lookup: {}", Variant(error)),
                TablesReadError::Shape { .. } => f.write_str("invalid impl table row shape"),
                TablesReadError::Crate { .. } => f.write_str("impl table row from an unrequested crate"),
                TablesReadError::NoCrateKey { .. } => f.write_str("missing crate key for impl tables"),
            },
            Self::Frame { cause, .. } => write!(f, "allocating round scratch: {cause}"),
            Self::KeyStorage { clash, .. } => f.write_str(clash.reason()),
            Self::Filing { cause, .. } => {
                f.write_str("filing a head: ")?;
                match cause {
                    FilingCause::Arguments(error) => {
                        f.write_str("invalid constructor output arguments: ")?;
                        fmt_check_reason(error, f)
                    }
                    FilingCause::GapStorage { refusal, error } => {
                        write!(f, "{}: recording the refusal failed: {error}", Variant(refusal))
                    }
                    FilingCause::Shape(_) | FilingCause::LifetimeCount { .. } | FilingCause::Text { .. } => write!(f, "{cause}"),
                }
            }
        }
    }

    pub(super) fn key(&self, owner: LibKey) -> LibKey {
        match self {
            Self::Rows(_) | Self::Narrowed(_) => owner,
            Self::Lowering { item, .. } | Self::BodySource { item, .. }
            | Self::BodyTable { item, .. } | Self::KeyStorage { item, .. } => *item,
            Self::ImplTables { owner, .. } | Self::Frame { owner, .. } => super::anon::body_need_key(*owner),
            Self::Filing { want, .. } => want.key(),
        }
    }
}

fn fmt_check_reason(error: &tc::CheckError, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    use tc::CheckError;

    match error {
        CheckError::Limit(limit) => write!(f, "bound reached: {}", Variant(limit)),
        CheckError::Malformed(input) => write!(f, "malformed input: {}", Variant(input)),
        CheckError::Solve(cause) => write!(f, "trait solver: {}", Variant(cause)),
        CheckError::Unported(what) => write!(f, "{what} is not checked yet"),
        CheckError::FutureWitness { reason, .. } => f.write_str(reason),
        CheckError::ForeignWitness { gap, .. } => f.write_str(gap),
        CheckError::DynUndecided { why, .. } => write!(f, "dyn compatibility undecided: {}", Variant(why)),
        CheckError::UnknownInCleanBody { at } => write!(f, "unknown type in a clean body: {}", Variant(at)),
        CheckError::DiagWithoutPlace { code, .. } => write!(f, "diagnostic without a location: {code:?}"),
        CheckError::ImplTraitArity { expected, got, .. } => write!(f, "impl trait arguments: expected {expected}, got {got}"),
        CheckError::FutureWitnessGoal { .. } | CheckError::OpaqueHiddenUnknown { .. }
        | CheckError::OpaqueAutoUndecided { .. } | CheckError::TraitDefaultsNotKnown { .. } => write!(f, "{}", Variant(error)),
    }
}

impl core::fmt::Display for Infrastructure {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Rows(error) => write!(f, "{error}"),
            Self::Narrowed(error) => write!(f, "{error}"),
            Self::Lowering { atoms, .. } if atoms.is_empty() => f.write_str("malformed lowering input"),
            Self::Lowering { atoms, .. } => write!(f, "unanswered cfg atoms at {atoms:?}"),
            Self::BodySource { cause, .. } => write!(f, "malformed lowered body source: {cause:?}"),
            Self::BodyTable { cause, .. } => write!(f, "the body's type table: {cause}"),
            Self::ImplTables { owner, cause } => write!(f, "checking {owner:?}: {cause}"),
            Self::Frame { owner, cause } => write!(f, "checking {owner:?}: allocating round scratch: {cause}"),
            Self::KeyStorage { clash, .. } => write!(f, "{clash}"),
            Self::Filing { want, at, cause } => write!(f, "the head of {want:?}, head {at:?}: {cause}"),
        }
    }
}

#[derive(Clone, Debug)]
pub enum FilingCause {
    Shape(&'static str),
    GapStorage { refusal: RegionsRefusal, error: RowsError },
    LifetimeCount { cause: blaze_own::blaze_int::Narrowed, storage: Option<RowsError> },
    Arguments(Box<tc::CheckError>),
    Text { what: &'static str, error: core::str::Utf8Error },
}

impl core::fmt::Display for FilingCause {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Shape(what) => f.write_str(what),
            Self::GapStorage { refusal, error } => write!(f, "{refusal}: recording the refusal failed: {error}"),
            Self::LifetimeCount { cause, storage } => {
                write!(f, "container lifetime count: {cause}")?;
                if let Some(error) = storage {
                    write!(f, ": recording the refusal failed: {error}")?;
                }
                Ok(())
            }
            Self::Arguments(error) => write!(f, "invalid constructor output arguments: {error}"),
            Self::Text { what, error } => write!(f, "{what}: {error}"),
        }
    }
}

#[derive(Debug)]
enum FilingFailure {
    Head(HeadError),
    Rows(RowsError),
    Shape(&'static str),
    Detail(FilingCause),
}

impl From<HeadError> for FilingFailure {
    fn from(error: HeadError) -> Self {
        Self::Head(error)
    }
}

impl FilingFailure {
    fn public(self, want: Want, at: HeadAt) -> HeadError {
        match self {
            Self::Head(error) => error,
            Self::Rows(error) => HeadError::rows(want, error),
            Self::Shape(what) => HeadError::filed(want, at, what),
            Self::Detail(cause) => HeadError::infrastructure(want.key(), Infrastructure::Filing { want, at, cause }),
        }
    }
}

/// Why an item's head could not be made.
#[derive(Debug)]
pub enum HeadError {
    /// The names library holds no text for the item.
    NoText(LibKey),
    /// Lowering refused the input or asked for unanswered cfg atoms.
    Cfg(LibKey),
    /// The item is no struct, enum, union, trait, impl or fn.
    NotAHead(LibKey, &'static str),
    /// Each item needs the next's head and the last the first's.
    Cycle(Vec<LibKey, Global>),
    /// `by` needs `need`, which was just made, yet its lookup still fails: a lookup asking for
    /// a want that does not make what it reads.
    NeedMade { dependency: Box<Dependency> },
    /// A member's key clashed.
    Key(Box<KeyClash>),
    /// The item's types: what and where in its text.
    Item(LibKey, Box<Why>),
    /// `by` needs `need`, whose cell the seed ([`Store::ensure_seeded`]) was to file from its
    /// frozen record and could not: the seed's caller holds why (front2/tables/head.rs
    /// `freeze_seeded` returns that error). Never lowered here instead (rule 3).
    Seed { dependency: Box<Dependency> },
    /// Head `at` of cell `want`'s record could not be filed ([`Store::file_heads`]): `what`.
    Filed { location: Box<(Want, HeadAt)>, what: &'static str },
}

const _: () = assert!(core::mem::size_of::<HeadError>() <= 56);

#[derive(Debug)]
pub struct Dependency {
    pub need: Want,
    pub by: Want,
}

impl HeadError {
    /// Carry a failed signature read through builders that report `Why`.
    #[cold]
    fn lowering_why(self) -> Why {
        let whole = Range::new(0, 0);
        match self {
            Self::Item(_, why) => *why,
            Self::NoText(key) => Why::Resolve(crate::resolve::ResolveError::NoText { key }, whole),
            Self::Cfg(item) => Why::Infrastructure(Box::new(Infrastructure::Lowering { item, atoms: Vec::new() })),
            Self::Key(clash) => member_key_why(super::anon::body_need_key(clash.key), *clash, whole),
            Self::Filed { location, what } => Why::Infrastructure(Box::new(Infrastructure::Filing {
                want: location.0, at: location.1, cause: FilingCause::Shape(what),
            })),
            error @ (Self::NotAHead(..) | Self::Cycle(..) | Self::NeedMade { .. } | Self::Seed { .. }) => {
                Why::Program(format!("{error}").into_boxed_str(), whole)
            }
        }
    }

    #[cold]
    pub(super) fn infrastructure(owner: LibKey, detail: Infrastructure) -> Self {
        Self::item(owner, Why::Infrastructure(Box::new(detail)))
    }

    #[cold]
    pub(super) fn lowering(item: LibKey, ranges: &[Range]) -> Self {
        Self::infrastructure(item, Infrastructure::Lowering { item, atoms: ranges.to_vec() })
    }

    #[cold]
    pub(crate) fn rows(want: Want, error: RowsError) -> Self {
        Self::key(KeyClash { key: checker_of(want.key()), cause: super::keys::KeyFailure::Rows(error) })
    }

    #[cold]
    pub(crate) fn item(key: LibKey, why: Why) -> Self {
        Self::Item(key, Box::new(why))
    }

    #[cold]
    pub fn key(clash: KeyClash) -> Self {
        Self::Key(Box::new(clash))
    }

    #[cold]
    pub(crate) fn filed(want: Want, at: HeadAt, what: &'static str) -> Self {
        Self::Filed { location: Box::new((want, at)), what }
    }

    /// The constant to evaluate before retrying this head, if any.
    pub fn need_const(&self) -> Option<LibKey> {
        let Self::Item(_, why) = self else { return None };
        let Why::NeedConst(key, _) = **why else { return None };
        Some(key)
    }
}

#[cold]
fn member_key_why(item: LibKey, clash: KeyClash, at: Range) -> Why {
    match &clash.cause {
        super::keys::KeyFailure::Rows(_) => Why::Infrastructure(Box::new(Infrastructure::KeyStorage { item, clash })),
        super::keys::KeyFailure::Conflict { .. } => Why::Program(format!("{clash}").into_boxed_str(), at),
    }
}

/// Dependencies and failed reads must leave the builder before it files a refusal.
fn propagate_before_gap(why: &Why) -> bool {
    matches!(why, Why::Need(_) | Why::NeedConst(..) | Why::Infrastructure(_)
        | Why::Resolve(crate::resolve::ResolveError::NoText { .. }, _))
}

/// What a seed ([`Store::ensure_seeded`]) did with a need.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seeded {
    /// The need's cell was filed from its frozen record: the need is made.
    Filed,
    /// The need is of the cell being made (its own item), or of one being made up the
    /// seeding stack (two cells whose items need each other's heads): lowered in this store.
    Lower,
}

/// A seed could not file a need's cell; the seed keeps why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeedFailed;

impl core::fmt::Display for HeadError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            HeadError::NoText(k) => write!(f, "the names library holds no text for item {k:?}"),
            HeadError::Cfg(k) => write!(f, "item {k:?} could not be lowered due to malformed input or unanswered cfg atoms"),
            HeadError::NotAHead(k, what) => write!(f, "item {k:?} is {what}: no head is made for it under that want"),
            // Each key whole: a key's short form is its crate's part, so two items of one
            // crate printed short read as one item needing itself.
            HeadError::Cycle(ks) => {
                write!(f, "these items need each other's heads in a cycle: [")?;
                for (i, k) in ks.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{k:x}")?;
                }
                write!(f, "]")
            }
            HeadError::NeedMade { dependency } => {
                let Dependency { need, by } = &**dependency;
                write!(f, "{by:?} needs {need:?}, which is made, yet asks for it again (its lookup reads what that want does not make)")
            }
            HeadError::Key(c) => write!(f, "{c}"),
            HeadError::Item(k, why) => match &**why {
                Why::Infrastructure(detail) => write!(f, "item {k:x}: {detail}"),
                Why::NeedConst(value, at) => write!(f, "item {k:x} needs constant {value:x} at {at:?}"),
                other => write!(f, "item {k:?}: {other:?}"),
            },
            HeadError::Seed { dependency } => {
                let Dependency { need, by } = &**dependency;
                write!(f, "{by:?} needs {need:?}, whose frozen head could not be filed (the seed holds why)")
            }
            HeadError::Filed { location, what } => write!(f, "the frozen head of {:?}, head {:?}: {what}", location.0, location.1),
        }
    }
}

/// A trait's head: its generics (`Self` first), its type parameters' defaults (after `Self`),
/// its associated types and its fns by name.
pub struct TraitHead {
    pub generics: u32,
    pub all_self_defaults: bool,
    /// Runtime capability bound for the generic-parameter semantic lint.
    pub capability: bool,
    /// The marks on the principal trait of a trait object's inherent impl.
    pub marks: CoherenceMarks,
    pub defaults: OwnedVec<'static, Option<PTy>>,
    pub assoc: OwnedVec<'static, Name>,
    pub fns: OwnedVec<'static, (Name, ItemKey)>,
    /// The checker's flags read from the header: `auto` (which is coinductive too), `unsafe`.
    pub flags: tc::TraitFlags,
    /// Bitmask of trait generic type parameter indices (`0..64`, `Self` = 0) carrying `#[blaze::linear]`.
    pub linear_type_params: u64,
    /// Effect bounds declared on trait generic type parameters `(param_index, row)`.
    pub effect_type_params: OwnedVec<'static, (u32, blaze_effects::ItemRow)>,
    /// Its members' dyn-compatibility facts, handed to the checker as `TraitDef.members`
    /// (the checker decides: `blaze_typeck::dyn_compat`).
    pub members: OwnedVec<'static, tc::dyn_compat::MemberFacts>,
    /// Declared lifetime parameter indices `i` (`0..declared_lifetimes`) for which the trait
    /// directly declares `Self: 'lt_i` (in its supertrait bounds or `where Self: 'lt_i`), sorted.
    pub self_outlives_params: OwnedVec<'static, u32>,
}

/// Whether every parameter after a trait's implicit `Self` defaults to `Self`.
pub(crate) fn all_self_defaults(defaults: &[Option<PTy>], tys: tc::PTys<'_>) -> bool {
    defaults.iter().all(|d| d.is_some_and(|p| matches!(tys.get(p), Some(PNode::Param(0)))))
}

/// Records region columns for every `ExProj` clause on `Self` (`Param(0)`) of trait `sub_ck`
/// into `maps.super_proj_regions`, so `dyn SubTrait<..>` can lay supertrait-materialized
/// associated-type equalities (`trait IterTrait<'a, T>: Iterator<Item = &'a T>`).
fn record_super_proj_regions_from_reader(
    maps: &Maps,
    regions: &super::head_record::RegionTable,
    tys: tc::PTys<'_>,
    sub_ck: ItemKey,
) -> Result<(), RowsError> {
    use tc::region_facts::RegionFacts;
    let reader = regions.reader(maps.alloc);
    let Ok(clauses) = reader.clauses(sub_ck) else { return Ok(()) };
    for cv in clauses {
        record_super_projection(maps, tys, sub_ck, cv.col.ty(), cv.col.as_slice())?;
    }
    Ok(())
}

fn record_super_projection(maps: &Maps, tys: tc::PTys<'_>, sub_ck: ItemKey, ty: PTy, slots: &[Region]) -> Result<(), RowsError> {
    if let Ok(PNode::ExProj { trait_: sup_tr, name, args, .. }) = tys.node(ty) {
        if let Ok(list) = tys.list(args) {
            if matches!(list.first().and_then(|&t| tys.get(t)), Some(PNode::Param(0))) {
                maps.super_proj_regions.insert((sub_ck, sup_tr, name), OwnedVec::from_slice_in(slots, maps.alloc))?;
            }
        }
    }
    Ok(())
}

/// Whether `binder` (a `for<..>` list) declares a lifetime whose name hash is `target`.
fn binder_has_name(v: &ZirBodyView<'_>, binder: lf::List, target: u64) -> Result<bool, Why> {
    for &row in v.rows(binder)? {
        if let lf::GenericParam::Lifetime { name, .. } = lf::GenericParam::decode(row)? {
            if v.name(name)? == target {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether `ty` is the bare `Self` path (no leading `::`, no arguments, not parenthesized).
fn is_self_ty_path(v: &ZirBodyView<'_>, ty: lf::TypeId) -> Result<bool, Why> {
    let lf::TypeRef::Path(p) = v.ty(ty)? else { return Ok(false) };
    let path = v.path(p)?;
    if path.absolute {
        return Ok(false);
    }
    let [only] = v.segments(path)? else { return Ok(false) };
    let seg = lf::Segment::decode(*only)?;
    Ok(seg.kind == lf::SegKind::SelfTy && !seg.has_args && !seg.parenthesized)
}

/// Extracts direct `Self: Super<'a, ..>` supertrait lifetime edges from `head::BOUNDS` and
/// `head::WHERE` (on `Self`) for RFC 1156 default trait object lifetime resolution.
/// When `collect_self_outlives` is `true` (for a trait alias), direct `Self: 'r` bounds are also
/// recorded in `alias_outlives`; nested trait aliases have their written lifetime arguments
/// substituted into each expanded edge and `alias_outlives` entry.
fn extract_super_lifetimes<'n, S: NamesSource<'n>>(
    b: &Builder<'_, Maps, S>,
    env: &Env<'_>,
    v: &ZirBodyView<'_>,
    collect_self_outlives: bool,
    alloc: Alloc<'static>,
) -> Result<SuperLifetimes, Why> {
    let mut trait_lts = guard(Map::new(), alloc);
    let mut next_lifetime = 0u32;
    for &row in v.rows(v.list(head::GENERICS))? {
        if let lf::GenericParam::Lifetime { name, .. } = lf::GenericParam::decode(row)? {
            with alloc = alloc {
                trait_lts.0.entry(Name(v.name(name)?)).or_insert(next_lifetime);
            }
            next_lifetime += 1;
        }
    }
    let mut edges: OwnedVec<'static, (LibKey, u32, u32)> = OwnedVec::new_in(alloc);
    let mut args: OwnedVec<'static, SuperLifetime> = OwnedVec::new_in(alloc);
    let mut alias_outlives: OwnedVec<'static, SuperLifetime> = OwnedVec::new_in(alloc);
    let read_lt = |nm: lf::NameIdx, inner_binder: Option<lf::List>, outer_binder: Option<lf::List>| -> Result<SuperLifetime, Why> {
        if v.name_text(nm)? == "'static" {
            return Ok(SuperLifetime::Static);
        }
        let h = v.name(nm)?;
        let shadowed_inner = match inner_binder {
            Some(ib) => binder_has_name(v, ib, h)?,
            None => false,
        };
        let shadowed_outer = match outer_binder {
            Some(ob) => binder_has_name(v, ob, h)?,
            None => false,
        };
        if shadowed_inner || shadowed_outer {
            Ok(SuperLifetime::Other)
        } else if let Some(&idx) = trait_lts.0.get(&Name(h)) {
            Ok(SuperLifetime::Param(idx))
        } else {
            Ok(SuperLifetime::Other)
        }
    };
    let map_sl = |ea: SuperLifetime, call_args: &[SuperLifetime]| -> SuperLifetime {
        match ea {
            SuperLifetime::Static => SuperLifetime::Static,
            SuperLifetime::Param(pi) => usize::try_from(pi)
                .ok()
                .and_then(|i| call_args.get(i).copied())
                .unwrap_or(SuperLifetime::Other),
            SuperLifetime::Other => SuperLifetime::Other,
        }
    };
    // Preserve first mention across direct and substituted bounds. Static has
    // no parameter index and a binder-local lifetime never escapes its binder.
    let mut seen = guard(blaze_hash::cap::Set::new(), alloc);
    let mut record_outlives = |lt: SuperLifetime| {
        let index = match lt {
            SuperLifetime::Static => None,
            SuperLifetime::Param(i) => Some(i),
            SuperLifetime::Other => return,
        };
        with alloc = alloc {
            if seen.0.insert(index) {
                alias_outlives.push_in(lt);
            }
        }
    };
    let mut call_args = guard(CapVec::new(), alloc);
    let mut visit_bound = |raw: lf::Node, outer_binder: Option<lf::List>| -> Result<(), Why> {
        let bound = lf::Bound::decode(raw)?;
        if let lf::Bound::Lifetime(nm) = bound {
            if collect_self_outlives {
                record_outlives(read_lt(nm, None, outer_binder)?);
            }
            return Ok(());
        }
        let lf::Bound::Trait { ty, binder: inner_binder, mods } = bound else {
            return Ok(());
        };
        if mods.maybe || mods.negative || mods.asyncness {
            return Ok(());
        }
        let lf::TypeRef::Path(p) = v.ty(ty)? else { return Ok(()) };
        let (abs, texts, segs, pr) = super::types::path_texts_of(v, p, true)?;
        let target = b.bound_target(env, v, p, abs, &texts, pr)?;
        call_args.0.clear();
        if let Some(last) = segs.last() {
            if last.has_args && !last.parenthesized {
                for &row in v.rows(last.args)? {
                    if let lf::GenericArg::Lifetime(nm) = lf::GenericArg::decode(row)? {
                        with alloc = alloc {
                            call_args.0.push(read_lt(nm, Some(inner_binder), outer_binder)?);
                        }
                    }
                }
            }
        }
        match target {
            super::types::Bounded::Trait(super_key) => {
                let start = u32::try_from(args.len()).map_err(|_| Why::Unsupported("more than 2^32 supertrait lifetime arguments", pr))?;
                args.extend_from_slice_in(&call_args.0);
                let end = u32::try_from(args.len()).map_err(|_| Why::Unsupported("more than 2^32 supertrait lifetime arguments", pr))?;
                edges.push_in((super_key, start, end));
            }
            super::types::Bounded::Alias(alias) => {
                if let Some(ah) = b.heads.trait_alias(alias) {
                    for &(k, e_start, e_end) in ah.super_lifetimes.edges.iter() {
                        let start = u32::try_from(args.len()).map_err(|_| Why::Unsupported("more than 2^32 supertrait lifetime arguments", pr))?;
                        if let (Ok(es), Ok(ee)) = (usize::try_from(e_start), usize::try_from(e_end)) {
                            if let Some(edge_args) = ah.super_lifetimes.args.as_slice().get(es..ee) {
                                for &ea in edge_args {
                                    args.push_in(map_sl(ea, &call_args.0));
                                }
                            }
                        }
                        let end = u32::try_from(args.len()).map_err(|_| Why::Unsupported("more than 2^32 supertrait lifetime arguments", pr))?;
                        edges.push_in((k, start, end));
                    }
                    for &ao in ah.super_lifetimes.alias_outlives.iter() {
                        record_outlives(map_sl(ao, &call_args.0));
                    }
                }
            }
        }
        Ok(())
    };
    for &raw in v.rows(v.list(head::BOUNDS))? {
        visit_bound(raw, None)?;
    }
    for &w in v.rows(v.list(head::WHERE))? {
        let lf::WherePred::Type { binder, ty, bounds } = lf::WherePred::decode(w)? else { continue };
        if !is_self_ty_path(v, ty)? {
            continue;
        }
        for &raw in v.rows(bounds)? {
            visit_bound(raw, Some(binder))?;
        }
    }
    Ok(SuperLifetimes { edges, args, alias_outlives })
}

/// Supertrait associated-type equalities on `Self` (`<Param(0) as Tr<..>>::Name == Term`)
/// extracted from a trait's implied supertrait clauses (`TraitExtra::supertraits`).
fn extract_super_projs<'a>(
    tys: tc::PTys<'_>,
    supertraits: &[PClause],
    alloc: Alloc<'a>,
) -> OwnedVec<'a, super::types::SuperProj> {
    let mut out = OwnedVec::new_in(alloc);
    for c in supertraits {
        if let PClause::Projection { trait_, args, name, term } = *c {
            if let Ok(list) = tys.list(args) {
                if let Some(&first) = list.first() {
                    if matches!(tys.get(first), Some(PNode::Param(0))) {
                        out.push_in(super::types::SuperProj { trait_, name, args, term });
                    }
                }
            }
        }
    }
    out
}

/// The heads [`Builder`] reads.
pub struct Maps {
    /// Each struct's, enum's and union's type parameter count and their defaults (over its
    /// own parameters, `None` where none is written).
    pub generics: Rows<LibKey, (u32, OwnedVec<'static, Option<PTy>>)>,
    pub traits: Rows<LibKey, TraitHead>,
    /// Each trait's associated type's count of its OWN type and const parameters (`type
    /// MapStorage<V>`: one), by the trait and the name, filed with the trait's members
    /// ([`Heads::assoc_generics`]): what `<K as Key>::MapStorage<V>` is checked against.
    pub assoc_generics: Rows<(LibKey, Name), u32>,
    /// The outlives where clauses of each trait's associated type that writes one (`type
    /// Iter<'a> where Self: 'a;`), by the trait and the name: read and kept, not checked
    /// (gat.rs [`super::gat::OUTLIVES_NOT_CHECKED`]).
    pub assoc_where: Rows<(LibKey, Name), super::gat::AssocWhere>,
    /// Each trait's associated type's own const parameters (own position, declared type), by
    /// the trait and the name, filed with the trait's members ([`Heads::assoc_const_params`]):
    /// the type a constant written in `Tr<Buf<3>: Bound>` is made at (gat_bounds.rs).
    pub assoc_consts: Rows<(LibKey, Name), OwnedVec<'static, (u32, PTy)>>,
    /// Each trait's supertraits written as bounds on `Self` (see [`Heads::trait_supers`]):
    /// made with its members ([`Want::Members`]), since a supertrait's head may need the
    /// trait's (`FromResidual<R = <Self as Try>::Residual>`).
    pub supers: Rows<LibKey, OwnedVec<'static, (LibKey, List)>>,
    /// Each trait's supertrait associated-type equalities on `Self` (see
    /// [`Heads::trait_super_projs`]), filed with `supers` and restored from
    /// [`TraitExtra::supertraits`].
    pub super_projs: Rows<LibKey, OwnedVec<'static, super::types::SuperProj>>,
    /// Region columns of each trait's supertrait associated-type equalities on `Self`
    /// (`(sub_trait_key, sup_trait_key, assoc_name)` -> `ExProj` region slice over `sub_trait`'s
    /// lifetime parameters).
    pub super_proj_regions: Rows<(ItemKey, ItemKey, Name), OwnedVec<'static, Region>>,
    /// Each trait's direct `Self: Super<'a, ..>` supertrait lifetime edges (see
    /// [`Heads::trait_super_lifetimes`]), filed alongside `supers` for RFC 1156 default trait
    /// object lifetime resolution.
    pub super_lifetimes: Rows<LibKey, SuperLifetimes>,
    /// Traits whose full members (`Want::Members`, Layer 3 — including `assoc_consts`) have been
    /// filed, distinguishing Layer 2 (`supers_only`) from complete member loading.
    pub trait_members_made: Rows<LibKey, ()>,
    /// Each type alias's generic count and aliased type ([`Heads::alias`]); `None` where its
    /// head was refused, with the why in `alias_gaps`: an alias no path uses never fails a
    /// check, and one that is used fails only the item that names it.
    pub aliases: Rows<LibKey, Option<(u32, PTy)>>,
    /// Each type alias's parameter defaults (over its own parameters, `None` where none is
    /// written), made with its head: `type Result<T, E = Error>`.
    pub alias_defaults: Rows<LibKey, OwnedVec<'static, Option<PTy>>>,
    /// Each type alias's type laid over its own lifetimes ([`Heads::alias_slots`]), made with
    /// its head (`alias_slots`) or filed from its record; absent where its head laid none.
    pub alias_slots: Rows<LibKey, AliasRegions>,
    /// Explicit bounds belong to the alias, since equal pointer types can have different rows.
    /// For a parameter target this is only the bound of its omitted argument's default.
    pub alias_effects: Rows<LibKey, blaze_effects::EffectSet>,
    pub alias_gaps: Rows<LibKey, AliasGap>,
    /// Each trait alias's head ([`Heads::trait_alias`]; made by `Store::trait_alias`).
    pub trait_aliases: Rows<LibKey, TraitAliasHead>,
    /// Each `usize` constant item a head's array length names, by its value
    /// ([`Why::NeedConst`]): filled by the driver that has the constant evaluator.
    pub const_lens: HashMap<LibKey, u64, Alloc<'static>>,
    /// Each evaluated constant a head names, by its value's bits in its OWN type's width (an
    /// `i8` of -8 is `0xf8`; a `u128` or `i128` whole), as blaze-consteval writes them and as
    /// `PNode::ConstValue` holds them: the reader knows the type and extends by its sign.
    /// Keyed by a constant item's key or an anonymous constant's need key
    /// ([`super::anon::need_key`]); filled by `check::eval_len` beside `const_lens`, which
    /// holds only those that fit 64 bits.
    pub const_bits: HashMap<LibKey, u128, Alloc<'static>>,
    /// The evaluated primitive type (`bool`, `char`, `Int`, `Uint`) of each constant in
    /// `const_bits`, when known; used to stamp the concrete type onto inferred anonymous
    /// constants (`const _: _ = ...`) rather than leaving `PNode::Infer`.
    pub const_tys: HashMap<LibKey, PNode, Alloc<'static>>,
    /// The current body's defining-text reads. A store shared across body tasks
    /// also keeps the source reads of values it can hand to a subsequent task.
    pub(super) const_text_reads: Option<Recorder<'static>>,
    pub(super) const_proofs: Option<ConstProofs>,
    /// The anonymous constants the type builder asked for and no head holds yet
    /// ([`Heads::ask_anon`]): filed as heads by [`super::anon::file_asked`], which
    /// `check::eval_len` calls before it evaluates. In asking order; a repeat is skipped there.
    pub anon_asked: core::cell::RefCell<OwnedVec<'static, super::anon::Ask>>,
    /// Each anonymous constant the evaluator refused, by its need key, with the refusal as
    /// printed ([`Heads::anon_failed`]): the head that wrote it is refused naming both.
    pub anon_failed: HashMap<LibKey, Box<str, Global>, Alloc<'static>>,
    /// The qualified constant leaves the type builder asked for (`<B4 as Spec>::BITS`:
    /// [`Heads::ask_qpath`]) and each answered one's type; answered by
    /// [`super::const_qpath::eval_asked`], which `check::eval_len` calls. A value is in
    /// `const_bits` and a refusal in `anon_failed`, under the leaf's need key.
    pub qpaths: core::cell::RefCell<super::const_qpath::Table>,
    /// The inherent constant leaves the type builder asked for (`Self::MAX_SIZE`,
    /// `InlineExtension::MAX`: [`Heads::inherent_leaves`]), each one's state and type;
    /// answered by [`super::const_inherent::eval_asked`] (`check::eval_len`) or
    /// [`super::const_inherent::first`] (the evaluator's work list). A value is in
    /// `const_bits` and a refusal in `anon_failed`, under the leaf's need key.
    pub inherents: core::cell::RefCell<super::const_inherent::Table>,
    /// Each item's const generic parameters (index, declared type), sorted by index: a
    /// struct's, enum's, union's, trait's and alias's own (made with its head, what
    /// [`Heads::const_params`] reads), an impl's own, and a fn's with its container's first
    /// (the checker's `const_params`). An item with none has an empty row once made.
    pub const_params: Rows<LibKey, OwnedVec<'static, (u32, PTy)>>,
    /// Each enum with no generic parameters whose every variant is a unit variant, by its
    /// checker key, with its variant count: what a const parameter's type may be past the
    /// integers, `char` and `bool` ([`super::const_enum`]). Filed by `Store::adt_head` with
    /// the enum's generics, so before any path to the enum has a type.
    pub fieldless_enums: Rows<ItemKey, u32>,
    /// How many lowerings of a written bound's arguments are nested right now
    /// ([`Heads::written_depth`]): zero between any two heads.
    pub written_depth: core::cell::Cell<u32>,
    /// How many constant evaluations are running now (consts.rs `Consts::value_at` counts
    /// itself in and out): zero where no evaluator is at work. `Records::consts` is `None`
    /// both while one runs and for a caller that has no evaluator at all; this tells the two
    /// apart (check.rs `make`: only the second refuses a head by name).
    pub evaluating: core::cell::Cell<u32>,
    /// What the one region counter (`regions::region_arity`) reads that a portable node does
    /// not hold, by checker key (D148): each ADT's and trait's declared lifetime count, each
    /// trait's associated type's own lifetime parameters, each opaque's captured lifetimes.
    /// Filed with the head that declares them; one not filed is `Count::NotKnown`, never 0.
    pub adt_lifetimes: Rows<ItemKey, u32>,
    pub trait_lifetimes: Rows<ItemKey, u32>,
    pub assoc_lifetimes: Rows<(ItemKey, Name), u32>,
    pub opaque_lifetimes: Rows<ItemKey, u32>,
    /// Canonical source spellings of structural record fields lowered into this store
    /// (`Name -> text`), used by structural record type spread (`{ ..Base, extra: T }`) to sort
    /// merged fields alphabetically by source spelling rather than by `Name` hash.
    pub record_field_names: Rows<Name, blaze_own::String<Alloc<'static>>>,
    /// The tables' allocator ([`Store::new`]'s): what an asked anonymous constant's marks
    /// are copied into ([`Heads::mark_alloc`]).
    alloc: Alloc<'static>,
}

impl Maps {
    /// Empty maps; the tables in `alloc` ([`Store::new`]'s).
    pub fn new_in(alloc: Alloc<'static>) -> Maps {
        Maps {
            alloc,
            generics: Rows::new_in(alloc),
            traits: Rows::new_in(alloc),
            assoc_generics: Rows::new_in(alloc),
            assoc_where: Rows::new_in(alloc),
            assoc_consts: Rows::new_in(alloc),
            supers: Rows::new_in(alloc),
            super_projs: Rows::new_in(alloc),
            super_proj_regions: Rows::new_in(alloc),
            super_lifetimes: Rows::new_in(alloc),
            trait_members_made: Rows::new_in(alloc),
            aliases: Rows::new_in(alloc),
            alias_defaults: Rows::new_in(alloc),
            alias_slots: Rows::new_in(alloc),
            alias_effects: Rows::new_in(alloc),
            alias_gaps: Rows::new_in(alloc),
            trait_aliases: Rows::new_in(alloc),
            const_lens: HashMap::new_in(alloc),
            const_bits: HashMap::new_in(alloc),
            const_tys: HashMap::new_in(alloc),
            const_text_reads: None,
            const_proofs: None,
            anon_asked: core::cell::RefCell::new(OwnedVec::new_in(alloc)),
            anon_failed: HashMap::new_in(alloc),
            qpaths: core::cell::RefCell::new(super::const_qpath::Table::new_in(alloc)),
            inherents: core::cell::RefCell::new(super::const_inherent::Table::new_in(alloc)),
            const_params: Rows::new_in(alloc),
            fieldless_enums: Rows::new_in(alloc),
            written_depth: Default::default(),
            evaluating: Default::default(),
            adt_lifetimes: Rows::new_in(alloc),
            trait_lifetimes: Rows::new_in(alloc),
            assoc_lifetimes: Rows::new_in(alloc),
            opaque_lifetimes: Rows::new_in(alloc),
            record_field_names: Rows::new_in(alloc),
        }
    }

    /// Resets every map to empty while retaining bounded backing allocations for reuse.
    pub fn clear(&mut self) {
        let Maps {
            alloc: _, generics, traits, assoc_generics, assoc_where, assoc_consts,
            supers, super_projs, super_proj_regions, super_lifetimes, trait_members_made,
            aliases, alias_defaults, alias_slots, alias_effects, alias_gaps, trait_aliases,
            const_lens, const_bits, const_tys, const_text_reads, const_proofs,
            anon_asked, anon_failed, qpaths, inherents, const_params, fieldless_enums,
            written_depth, evaluating, adt_lifetimes, trait_lifetimes, assoc_lifetimes,
            opaque_lifetimes, record_field_names,
        } = self;
        generics.clear();
        traits.clear();
        assoc_generics.clear();
        assoc_where.clear();
        assoc_consts.clear();
        supers.clear();
        super_projs.clear();
        super_proj_regions.clear();
        super_lifetimes.clear();
        trait_members_made.clear();
        aliases.clear();
        alias_defaults.clear();
        alias_slots.clear();
        alias_effects.clear();
        alias_gaps.clear();
        trait_aliases.clear();
        const_lens.clear();
        const_bits.clear();
        const_tys.clear();
        *const_text_reads = None;
        *const_proofs = None;
        anon_asked.get_mut().clear();
        anon_failed.clear();
        qpaths.get_mut().clear();
        inherents.get_mut().clear();
        const_params.clear();
        fieldless_enums.clear();
        written_depth.set(0);
        evaluating.set(0);
        adt_lifetimes.clear();
        trait_lifetimes.clear();
        assoc_lifetimes.clear();
        opaque_lifetimes.clear();
        record_field_names.clear();
    }

    /// Swap the per-body tables in both directions, leaving persistent heads in self.alloc.
    fn rebind_body(&mut self, work: Alloc<'static>) {
        self.const_lens = HashMap::new_in(work);
        self.const_bits = HashMap::new_in(work);
        self.const_tys = HashMap::new_in(work);
        self.const_text_reads = None;
        self.const_proofs = None;
        *self.anon_asked.get_mut() = OwnedVec::new_in(work);
        self.anon_failed = HashMap::new_in(work);
        *self.qpaths.get_mut() = super::const_qpath::Table::new_in(work);
        *self.inherents.get_mut() = super::const_inherent::Table::new_in(work);
        self.written_depth.set(0);
        self.evaluating.set(0);
    }

    /// Checks whether any per-body constant/anonymous state tainted the stretch store, then swaps
    /// every per-body field back to a zero-capacity shell in `heads_alloc` so zero bytes of the
    /// stretch heads frame are spent on per-body fields and no pointer into `work` survives reset.
    fn end_body_reuse(&mut self, heads_alloc: Alloc<'static>) -> bool {
        let tainted = !self.anon_asked.get_mut().is_empty()
            || !self.const_bits.is_empty()
            || !self.const_tys.is_empty()
            || !self.const_lens.is_empty()
            || !self.anon_failed.is_empty()
            || !self.qpaths.get_mut().is_empty()
            || !self.inherents.get_mut().is_empty();
        self.rebind_body(heads_alloc);
        tainted
    }
}

pub(super) type ConstInputs = Result<Covariant<'static, CapVec<TableRead>>, ReadsFull>;

pub(super) struct ConstCapture(Option<Recorder<'static>>);

pub(super) struct ConstProofs {
    rows: Covariant<'static, CapVec<ConstInputs>>,
    by_key: Covariant<'static, Map<LibKey, usize>>,
    pub(super) filled: Covariant<'static, CapVec<LibKey>>,
}

impl ConstProofs {
    pub(super) fn new(alloc: Alloc<'static>) -> Self {
        Self {
            rows: Covariant::new(CapVec::new(), alloc),
            by_key: Covariant::new(Map::new(), alloc),
            filled: Covariant::new(CapVec::new(), alloc),
        }
    }

    /// Batched values share the proof of the evaluation that produced them.
    pub(super) fn finish(&mut self, start: usize, key: LibKey, inputs: ConstInputs) {
        let at = self.rows.len();
        with alloc = self.rows.get().1 {
            self.rows.push(inputs);
            self.by_key.insert(key, at);
            for &derived in self.filled.iter().skip(start) {
                self.by_key.insert(derived, at);
            }
            self.filled.truncate(start);
        }
    }
}

impl Maps {
    pub(super) fn capture_const(&mut self, alloc: Alloc<'static>) -> Option<ConstCapture> {
        self.const_proofs.as_ref()?;
        let recorder = Recorder::new(super::tables::recorder::RecorderOpts { alloc });
        Some(ConstCapture(self.const_text_reads.replace(recorder)))
    }

    pub(super) fn finish_capture(&mut self, capture: Option<ConstCapture>) -> Option<ConstInputs> {
        let outer = capture?.0;
        let inputs = match core::mem::replace(&mut self.const_text_reads, outer) {
            Some(inner) => inner.distinct().map(|(reads, _)| reads),
            None => Err(ReadsFull { most: 0 }),
        };
        self.read_inputs(Some(&inputs));
        Some(inputs)
    }

    pub(super) fn read_inputs(&self, inputs: Option<&ConstInputs>) {
        if let (Some(recorder), Some(inputs)) = (&self.const_text_reads, inputs) {
            recorder.replay(inputs.as_deref().map(CapVec::as_slice).map_err(|e| *e));
        }
    }

    pub(super) fn noted_const_result(&mut self, key: LibKey) {
        if let Some(proofs) = &mut self.const_proofs {
            with alloc = proofs.filled.get().1 {
                proofs.filled.push(key);
            }
        }
    }

    pub(super) fn file_bits(&mut self, key: LibKey, value: u128) {
        self.noted_const_result(key);
        self.const_bits.insert(key, value);
    }

    pub(super) fn file_bits_with_ty(&mut self, key: LibKey, value: u128, ty: Option<PNode>) {
        self.file_bits(key, value);
        if let Some(ty) = ty {
            self.const_tys.insert(key, ty);
        }
    }

    fn replay_const(&self, key: LibKey) {
        if let (Some(reads), Some(proofs)) = (&self.const_text_reads, &self.const_proofs) {
            if let Some(&at) = proofs.by_key.get().0.get(&key) {
                match proofs.rows.get().0.get(at) {
                    Some(row) => reads.replay(row.as_deref().map(CapVec::as_slice).map_err(|e| *e)),
                    None => reads.replay(Err(ReadsFull { most: 0 })),
                }
            }
        }
    }
}

impl Heads for Maps {
    fn written_depth(&self) -> Option<&core::cell::Cell<u32>> {
        Some(&self.written_depth)
    }
    fn adt_lifetimes(&self, adt: ItemKey) -> Option<u32> {
        self.adt_lifetimes.get(&adt).copied()
    }
    fn trait_lifetimes(&self, trait_: ItemKey) -> Option<u32> {
        self.trait_lifetimes.get(&trait_).copied()
    }
    fn assoc_lifetimes(&self, trait_: ItemKey, name: Name) -> Option<u32> {
        self.assoc_lifetimes.get(&(trait_, name)).copied()
    }
    fn opaque_lifetimes(&self, opaque: ItemKey) -> Option<u32> {
        self.opaque_lifetimes.get(&opaque).copied()
    }
    fn note_record_field_name(&self, name: Name, text: &str) -> Result<(), RowsError> {
        if !self.record_field_names.contains_key(&name) {
            let mut owned = blaze_own::String::with_capacity_in(text.len(), self.alloc);
            owned.push_str(text);
            self.record_field_names.insert_absent(name, owned)?;
        }
        Ok(())
    }
    fn record_field_name(&self, name: Name) -> Option<&str> {
        self.record_field_names.get(&name).map(|s| s.as_str())
    }
    fn const_len(&self, key: LibKey) -> Option<u64> {
        self.replay_const(key);
        self.const_lens.get(&key).copied()
    }
    fn const_bits(&self, key: LibKey) -> Option<u128> {
        self.replay_const(key);
        self.const_bits.get(&key).copied().or_else(|| self.const_lens.get(&key).map(|&v| u128::from(v)))
    }
    fn const_ty(&self, key: LibKey) -> Option<PNode> {
        self.replay_const(key);
        self.const_tys.get(&key).copied()
    }
    fn anon_failed(&self, key: LibKey) -> Option<&str> {
        let why = self.anon_failed.get(&key)?;
        self.replay_const(key);
        Some(why)
    }
    fn mark_alloc(&self) -> Option<Alloc<'static>> {
        Some(self.alloc)
    }
    /// Kept for `check::eval_len` to file; one asked twice before then is kept once.
    fn ask_anon(&self, ask: super::anon::Ask) -> bool {
        let mut asked = self.anon_asked.borrow_mut();
        if !asked.iter().any(|a| a.need == ask.need) {
            asked.push_in(ask);
        }
        true
    }
    /// Kept for `check::eval_len` to answer ([`super::const_qpath::eval_asked`]).
    fn ask_qpath(&self, ask: super::const_qpath::QAsk) -> bool {
        self.qpaths.borrow_mut().ask(ask);
        true
    }
    fn qpath_ty(&self, need: LibKey) -> Option<super::const_qpath::LeafTy> {
        self.qpaths.borrow().ty(need)
    }
    fn inherent_leaves(&self) -> Option<&core::cell::RefCell<super::const_inherent::Table>> {
        Some(&self.inherents)
    }
    fn adt_generics(&self, adt: LibKey) -> Option<(u32, &[Option<PTy>])> {
        self.generics.get(&adt).map(|(g, d)| (*g, d.as_slice()))
    }
    fn trait_head(&self, trait_: LibKey) -> Option<(u32, &[Option<PTy>])> {
        self.traits.get(&trait_).map(|t| (t.generics, t.defaults.as_slice()))
    }
    fn alias(&self, alias: LibKey) -> Option<Option<(u32, PTy)>> {
        self.aliases.get(&alias).copied()
    }
    fn alias_defaults(&self, alias: LibKey) -> &[Option<PTy>] {
        self.alias_defaults.get(&alias).map_or(&[], |d| d.as_slice())
    }
    fn alias_slots(&self, alias: LibKey) -> Option<&AliasRegions> {
        self.alias_slots.get(&alias)
    }
    fn alias_gap(&self, alias: LibKey) -> Option<&AliasGap> {
        self.alias_gaps.get(&alias)
    }
    fn trait_alias(&self, alias: LibKey) -> Option<&TraitAliasHead> {
        self.trait_aliases.get(&alias)
    }
    fn trait_supers(&self, trait_: LibKey) -> Option<&[(LibKey, List)]> {
        self.supers.get(&trait_).map(|s| s.as_slice())
    }
    fn trait_super_projs(&self, trait_: LibKey) -> Option<&[super::types::SuperProj]> {
        self.super_projs.get(&trait_).map(|s| s.as_slice())
    }
    fn trait_super_proj_regions(&self, sub_trait: ItemKey, sup_trait: ItemKey, name: Name) -> Option<&[Region]> {
        self.super_proj_regions.get(&(sub_trait, sup_trait, name)).map(|s| s.as_slice())
    }
    fn trait_members_made(&self, trait_: LibKey) -> bool {
        self.trait_members_made.contains_key(&trait_)
    }
    fn trait_has_assoc(&self, trait_: LibKey, name: Name) -> Option<bool> {
        self.traits.get(&trait_).map(|t| t.assoc.contains(&name))
    }
    fn assoc_generics(&self, trait_: LibKey, name: Name) -> Option<u32> {
        self.assoc_generics.get(&(trait_, name)).copied()
    }
    fn assoc_const_params(&self, trait_: LibKey, name: Name) -> Option<&[(u32, PTy)]> {
        self.assoc_consts.get(&(trait_, name)).map(|c| c.as_slice())
    }
    fn trait_auto(&self, trait_: LibKey) -> Option<bool> {
        self.traits.get(&trait_).map(|t| t.flags.has(tc::TraitFlags::AUTO))
    }
    fn trait_self_static(&self, trait_: LibKey) -> Option<bool> {
        self.traits.get(&trait_).map(|t| t.flags.has(tc::TraitFlags::SELF_STATIC))
    }
    fn trait_self_outlives_params(&self, trait_: LibKey) -> Option<&[u32]> {
        self.traits.get(&trait_).map(|t| t.self_outlives_params.as_slice())
    }
    fn trait_super_lifetimes(&self, trait_: LibKey) -> Option<&SuperLifetimes> {
        self.super_lifetimes.get(&trait_)
    }
    fn checker(&self, key: LibKey) -> ItemKey {
        checker_of(key)
    }
    fn const_params(&self, item: LibKey) -> Option<&[(u32, PTy)]> {
        self.const_params.get(&item).map(|c| c.as_slice())
    }
}

/// Compact 8-bit side-table flags for Blaze-edition automatic structural trait derivation
/// (`Debug`, `PartialEq`, `Eq`, `Hash`, `Clone`, `Copy`) and `#[blaze::no_auto(...)]` /
/// `#[no_auto(...)]` suppression on an all-`pub` struct.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct AutoPubFlags(pub u8);

impl AutoPubFlags {
    pub const NONE: Self = Self(0);
    /// Blaze-edition all-`pub` struct (or `pub` unit struct): eligible for structural
    /// `Debug`, `PartialEq`, `Eq`, `Hash` (even when `#[blaze::linear]` / `#[blaze::immovable]`).
    pub const STRUCTURAL: u8 = 1 << 0;
    /// Also neither `#[blaze::linear]`, `#[blaze::must_handle]`, nor `#[blaze::immovable]`:
    /// eligible for automatic `Copy` and `Clone`.
    pub const COPY_CLONE: u8 = 1 << 1;
    pub const NO_DEBUG: u8 = 1 << 2;
    pub const NO_PARTIAL_EQ: u8 = 1 << 3;
    pub const NO_EQ: u8 = 1 << 4;
    pub const NO_HASH: u8 = 1 << 5;
    pub const NO_CLONE: u8 = 1 << 6;
    pub const NO_COPY: u8 = 1 << 7;
    pub const NO_ALL: u8 =
        Self::NO_DEBUG | Self::NO_PARTIAL_EQ | Self::NO_EQ | Self::NO_HASH | Self::NO_CLONE | Self::NO_COPY;

    #[inline]
    pub const fn has(self, bits: u8) -> bool {
        (self.0 & bits) != 0
    }
}

/// Whether an attribute path is `blaze::no_auto` (spaces around `::` allowed) or bare `no_auto`.
pub(crate) fn is_no_auto_attr(path: &str) -> bool {
    is_blaze_attr(path, "no_auto") || path.trim() == "no_auto"
}

/// Parses the trait list inside `#[blaze::no_auto(...)]` / `#[no_auto(...)]` into [`AutoPubFlags`]
/// suppression bits. Empty arguments (`#[blaze::no_auto]`) or `all` suppress all 6 auto traits.
pub(crate) fn parse_no_auto_args(args: &str) -> Result<u8, &'static str> {
    let trimmed = args.trim();
    if trimmed.is_empty() {
        return Ok(AutoPubFlags::NO_ALL);
    }
    let inner = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')).unwrap_or(trimmed).trim();
    if inner.is_empty() {
        return Ok(AutoPubFlags::NO_ALL);
    }
    let mut mask = 0u8;
    for part in inner.split(',').map(|part| part.trim()).filter(|p| !p.is_empty()) {
        let last = part.rsplit("::").next().unwrap_or(part).trim();
        mask |= match last {
            "Debug" => AutoPubFlags::NO_DEBUG,
            "PartialEq" => AutoPubFlags::NO_PARTIAL_EQ,
            "Eq" => AutoPubFlags::NO_EQ,
            "Hash" => AutoPubFlags::NO_HASH,
            "Clone" => AutoPubFlags::NO_CLONE,
            "Copy" => AutoPubFlags::NO_COPY,
            "all" => AutoPubFlags::NO_ALL,
            _ => return Err("unknown trait in `#[blaze::no_auto(..)]` (expected `Debug`, `PartialEq`, `Eq`, `Hash`, `Clone`, `Copy`, or `all`)"),
        };
    }
    Ok(mask)
}

/// Whether a lowered struct view `v` of item `key` (in `module`) is eligible for Blaze-edition
/// automatic structural traits (`AdtFlags::AUTO_STRUCTURAL_PUB` / `AdtFlags::AUTO_COPY_PUB`):
/// - defined in a crate on Blaze edition (`StdIs::Bstd(_)`),
/// - `AdtKind::Struct`,
/// - if it has fields: every field is `pub` (`lf::Vis::Pub`),
/// - if it has no fields (unit/empty struct): the struct itself is `pub` (`lf::Vis::Pub`).
pub(crate) fn is_auto_copy_pub_view<'n, S: NamesSource<'n>>(
    names: S,
    key: LibKey,
    module: LibKey,
    kind: tc::AdtKind,
    v: &ZirBodyView<'_>,
) -> Result<bool, Why> {
    if kind != tc::AdtKind::Struct {
        return Ok(false);
    }
    let Some(krate) = names.crate_of(key).or_else(|| names.crate_of(module)) else {
        return Ok(false);
    };
    if !matches!(names.std_is(krate), Some(blaze_unit_graph::StdIs::Bstd(_))) {
        return Ok(false);
    }
    let field_rows = v.rows(v.list(head::FIELDS))?;
    if field_rows.is_empty() {
        return Ok(v.vis() == lf::Vis::Pub);
    }
    for &n in field_rows {
        let f = lf::Field::decode(n)?;
        if f.vis != lf::Vis::Pub {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether a field default (`a: u8 = 1`, RFC 3681 `default_field_values`) may be written on
/// a field of `adt`'s variant of constructor `ctor`, at `r`:
/// - only on a named field of a struct or an enum's struct variant: a tuple struct's or tuple
///   variant's field and a union's field are refused, each by name (rustc's "default fields
///   are not supported in tuple structs" and "unions cannot have default field values");
/// - in a blaze edition (the crate's `std` is bstd) the feature is on unasked (D126); in a
///   Rust edition it needs `#![feature(default_field_values)]` at the crate root (the crate
///   root record's `features`, `NamesSource::has_feature`), refused naming the feature
///   without it.
pub(crate) fn field_default_allowed<'n, S: NamesSource<'n>>(names: S, adt: LibKey, kind: tc::AdtKind, ctor: tc::CtorKind, r: Range) -> Result<(), Why> {
    if kind == tc::AdtKind::Union {
        return Err(Why::Program(Box::from("a union's field may not have a default value (RFC 3681: unions cannot have default field values)"), r));
    }
    if ctor != tc::CtorKind::Braces {
        return Err(Why::Program(Box::from("a tuple struct's or tuple variant's field may not have a default value (RFC 3681: only a named field has one)"), r));
    }
    let Some(krate) = names.crate_of(adt) else {
        return Err(Why::Program(Box::from("a field default: the item's crate is not answered"), r));
    };
    match (names.std_is(krate), names.has_feature(krate, "default_field_values")) {
        (Some(blaze_unit_graph::StdIs::Bstd(_)), _) | (Some(blaze_unit_graph::StdIs::Rust), Some(true)) => Ok(()),
        (Some(blaze_unit_graph::StdIs::Rust), Some(false)) => Err(Why::Program(
            Box::from("a field default needs `#![feature(default_field_values)]` at the crate root in a Rust edition (on unasked in a blaze edition)"),
            r,
        )),
        (Some(blaze_unit_graph::StdIs::Rust), None) => Err(Why::Program(Box::from("a field default: the crate root's features are not answered"), r)),
        (None, _) => Err(Why::Program(Box::from("a field default: the crate's edition (which `std` it names) is not answered"), r)),
    }
}

/// The member name of the field default of field `field` of variant `variant` of an ADT, whose
/// anonymous constant's text is `text` (`const _: T = v;`, [`Store::adt`]): its key is
/// `Keys::member(adt, MemberKind::Anon, name)`. A function of what the ADT's head record holds
/// (the variant and field index, the default's fn head's text) and nothing else, so a store
/// filed from that record (front2/tables/head.rs `file_keys`) files the same key with its
/// origin, which a lowering of the default asks for (body.rs `lower_member`). The text holds
/// the field's type and the default's expression (rule 21: the value's inputs).
pub(crate) fn field_default_name(variant: usize, field: usize, text: &str, alloc: Alloc<'static>) -> Covariant<'static, CapString> {
    crate::format_covariant(alloc, format_args!("field default {variant}.{field}: {text}"))
}

/// The text of a field default's anonymous constant ([`Store::adt`], the fn head's `text`, held
/// in the ADT's head record): `const _: T = v;`, and, when the default's expression calls a
/// macro that reads its place (`line!()`, `column!()`, `file!()`), that observable site as a
/// trailing comment (` // at L:C of F`). The site is so in the record's text, and
/// [`field_default_name`] of the text keys it (rule 21: a moved `line!()` default is a new key),
/// while a store filed from the record still names the key from the record alone
/// (tables/head.rs `file_field_defaults`). The comment comes after the `;`, so the offsets of
/// the type and the value in the text (`const _: ` and ` = `) are unchanged.
pub(crate) fn field_default_text(ty_text: &str, value_text: &str, site: Option<super::anon::HeadSite<'_>>, alloc: Alloc<'static>) -> Covariant<'static, CapString> {
    match site {
        Some(s) => crate::format_covariant(alloc, format_args!("const _: {ty_text} = {value_text}; // at {}:{} of {}", s.line, s.col, s.file.unwrap_or(""))),
        None => crate::format_covariant(alloc, format_args!("const _: {ty_text} = {value_text};")),
    }
}

fn head_offset(base: u32, index: usize) -> Result<u32, Why> {
    let overflow = || Why::Unsupported("a head offset exceeding u32", Range::new(0, 0));
    base.checked_add(u32::try_from(index).map_err(|_| overflow())?).ok_or_else(overflow)
}

fn head_word(v: &ZirBodyView<'_>, word: usize) -> Result<u32, Why> {
    v.head.get(word).copied().ok_or(Why::Unsupported("missing ZIR head word", Range::new(0, 0)))
}

/// Required methods and foreign declarations never enter start_body. Check them
/// before member lowering can defer a signature refusal until a body uses it.
fn declaration_edition<'n, S: NamesSource<'n>>(names: S, lib: LibKey, module: LibKey, v: &ZirBodyView<'_>) -> Result<(Option<usize>, UnitDriverConfig), Why> {
    let krate = names.crate_of(lib).or_else(|| names.crate_of(module));
    let config = UnitDriverConfig::new(krate.and_then(|id| names.blaze_edition(id)));
    let flags = head_word(v, head::FLAGS)?;
    if flags & (sig::ASYNC | sig::HAS_BODY) == sig::ASYNC && config.denies_async() {
        let code = tc::DiagCode::BlazeEditionAsyncDenied.code();
        let whole = Range::new(0, head_offset(0, v.item().len())?);
        return Err(Why::Program(format!("{code}: use the suspend effect in place of `async fn`").into_boxed_str(), whole));
    }
    Ok((krate, config))
}

/// An ADT head's own syntax errors (its lowering's `Syntax` findings) refuse it at their place
/// (rule 3: a head is never made from text that does not parse). The parser takes `= value`
/// only after a NAMED field (RFC 3681), so a tuple field's `u8 = 1` is a syntax error whose
/// rest begins with `=`: refused by name as [`field_default_allowed`] refuses one.
fn adt_syntax(v: &ZirBodyView<'_>) -> Result<(), Why> {
    let Some(d) = v.diags().next() else { return Ok(()) };
    let d = d?;
    let r = v.site(d.range)?;
    // The field the error is in: from the `(` or `,` before it to the `,` or `)` after it (the
    // parser stops at the `=` or past its value, by how it recovers).
    let text = v.item();
    let at = usize::try_from(r.start).unwrap_or(text.len()).min(text.len());
    let from = text.get(..at).and_then(|t| t.rfind(['(', ','])).map_or(0, |i| i + 1);
    let to = text.get(at..).and_then(|t| t.find([',', ')'])).map_or(text.len(), |i| at + i);
    if let Some(eq) = text.get(from..to).and_then(|piece| piece.find('=')) {
        let start = head_offset(0, from + eq)?;
        return Err(Why::Program(
            Box::from("a tuple struct's or tuple variant's field may not have a default value (RFC 3681: only a named field has one)"),
            Range::new(start, head_offset(0, to)?),
        ));
    }
    let near = text.get(from..to).unwrap_or("");
    Err(Why::Program(format!("the item's text does not parse here ({:?}, in `{near}`)", d.kind).into_boxed_str(), r))
}

/// Item attributes used by the orphan and inherent-impl rules.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CoherenceMarks {
    pub fundamental: bool,
    pub incoherent: bool,
}

impl CoherenceMarks {
    fn attribute(&mut self, path: &str) {
        match path {
            "fundamental" => self.fundamental = true,
            "rustc_has_incoherent_inherent_impls" => self.incoherent = true,
            _ => {}
        }
    }
}

/// An item's `#[unstable(feature = "..", implied_by = "..")]`, as written: the library feature
/// that a crate turns on with `#![feature(..)]` to use the item (library/std/src/collections/
/// hash/map.rs: `#[unstable(feature = "map_try_insert", issue = "82766")] pub fn try_insert`;
/// library/alloc/src/vec/mod.rs: `#[unstable(feature = "allocator_ext", issue = "163177",
/// implied_by = "allocator_api")] pub fn try_with_capacity_in`). Method lookup reads it through
/// `World::member_unstable` (rustc_hir_typeck method/probe.rs `consider_candidates`: a
/// candidate whose `eval_stability` is `Deny` is dropped before the pick, and only when nothing
/// else is picked is the search run again with it). `issue`, `reason`, `soft` and `old_name`
/// change no pick and are not kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unstable {
    pub feature: Box<str>,
    /// rustc_middle stability.rs `eval_stability_allow_unstable`: "If this item was previously
    /// part of a now-stabilized feature which is still enabled .. then allow use of this item."
    pub implied_by: Option<Box<str>>,
}

/// An item's stability as its own attributes write it (rustc_passes stability.rs
/// `lookup_stability`: an item's own `#[stable]`/`#[unstable]`, else its parent's when that
/// is unstable).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Marked {
    Unmarked,
    Stable,
    Unstable(Unstable),
}

impl Marked {
    /// The stability attributes of the item `v` is the view of, read from its attribute rows
    /// (the path's text, then the arguments' tokens: never a scan of the item's text). Two of
    /// them on one item is rustc's E0544, refused by name.
    pub(super) fn of(v: &ZirBodyView<'_>) -> Result<Marked, Why> {
        let mut marked = Marked::Unmarked;
        for &row in v.rows(v.list(head::ATTRS))? {
            let attr = v.attr(row)?;
            let this = match v.text_at(attr.path)?.trim() {
                "stable" => Marked::Stable,
                "unstable" => Marked::Unstable(Unstable::of_args(v.text_at(attr.args)?)?),
                _ => continue,
            };
            if marked != Marked::Unmarked {
                return Err(Why::Program(Box::from("an item with two stability attributes (rustc E0544, \"multiple stability levels\")"), Range::new(0, 0)));
            }
            marked = this;
        }
        Ok(marked)
    }

    /// The stability of an item marked `self` whose parent is marked `parent`: its own, else
    /// the parent's when that is unstable (rustc_passes stability.rs `lookup_stability`:
    /// `if parent.is_unstable() .. { return Some(parent) }`). `None`: not unstable.
    pub(super) fn unstable_under(&self, parent: &Marked) -> Option<Unstable> {
        match (self, parent) {
            (Marked::Unstable(u), _) | (Marked::Unmarked, Marked::Unstable(u)) => Some(u.clone()),
            (Marked::Stable, _) | (Marked::Unmarked, Marked::Stable | Marked::Unmarked) => None,
        }
    }
}

impl Unstable {
    /// Copies this stability attribute's owned feature names without implicit `.clone()`.
    pub(crate) fn copy_owned(&self) -> Unstable {
        let feature: &str = &self.feature;
        Unstable {
            feature: feature.into(),
            implied_by: self.implied_by.as_deref().map(Into::into),
        }
    }

    /// `(feature = "x", issue = "n", implied_by = "y", soft)` (or the same without the
    /// parentheses), from its tokens: each meta item an identifier, then `= "value"` or
    /// nothing, separated by commas. A `feature` is required (rustc's E0546 "missing
    /// 'feature'"); a value with an escape or a raw string is refused as unsupported (std's
    /// feature names are plain identifiers).
    fn of_args(args: &str) -> Result<Unstable, Why> {
        use parser::SyntaxKind as K;
        let at = Range::new(0, 0);
        let bad = |what: &'static str| Why::Program(format!("an `#[unstable(..)]` attribute: {what}").into_boxed_str(), at);
        let lexed = parser::LexedStr::new(parser::Edition::Edition2024, args);
        let mut i = 0usize;
        let mut next = || {
            while i < lexed.len() {
                i += 1;
                if !lexed.kind(i - 1).is_trivia() {
                    return Some(i - 1);
                }
            }
            None
        };
        let (mut feature, mut implied_by) = (None, None);
        let mut tok = next();
        let parens = tok.is_some_and(|t| lexed.kind(t) == K::L_PAREN);
        if parens {
            tok = next();
        }
        loop {
            let Some(t) = tok else {
                if parens {
                    return Err(bad("no `)` closes its arguments"));
                }
                break;
            };
            let kind = lexed.kind(t);
            if parens && kind == K::R_PAREN {
                if next().is_some() {
                    return Err(bad("tokens after its `)`"));
                }
                break;
            }
            if kind != K::IDENT {
                return Err(bad("a meta item that is not a name"));
            }
            if lexed.error(t).is_some() {
                return Err(bad("a token that does not lex"));
            }
            let key = lexed.text(t);
            tok = next();
            let mut value = None;
            if tok.is_some_and(|e| lexed.kind(e) == K::EQ) {
                let Some(s) = next().filter(|&s| lexed.kind(s) == K::STRING && lexed.error(s).is_none()) else {
                    return Err(bad("a `=` not followed by a string"));
                };
                value = Some(lexed.text(s));
                tok = next();
            }
            // Only a feature's name is read: a `reason` may be raw or hold escapes (a line
            // continuation), and is not kept.
            let name = |text: &str| -> Result<Box<str>, Why> {
                let inner = text.strip_prefix('"').and_then(|t| t.strip_suffix('"')).ok_or_else(|| bad("a feature name written as a raw string"))?;
                if inner.contains(['\\', '\r']) {
                    return Err(Why::Unsupported("an `#[unstable(..)]` feature name with an escape", at));
                }
                Ok(Box::from(inner))
            };
            match (key, value) {
                ("feature", Some(v)) => feature = Some(name(v)?),
                ("implied_by", Some(v)) => implied_by = Some(name(v)?),
                ("feature" | "implied_by", None) => return Err(bad("`feature` or `implied_by` with no value")),
                _ => {}
            }
            match tok {
                Some(c) if lexed.kind(c) == K::COMMA => tok = next(),
                Some(c) if parens && lexed.kind(c) == K::R_PAREN => {}
                None if !parens => {}
                Some(_) | None => return Err(bad("meta items not separated by commas")),
            }
        }
        let feature = feature.ok_or_else(|| bad("no `feature` (rustc E0546)"))?;
        Ok(Unstable { feature, implied_by })
    }
}

/// Facts of the nominal declaration that are already known before any field type is built.
pub struct AdtDeclaration {
    pub kind: tc::AdtKind,
    pub generics: u32,
    pub lifetimes: u32,
    pub marks: CoherenceMarks,
    /// True when the ADT is guaranteed `Sized` without lowering field types (enum, union,
    /// empty struct, or struct whose tail field is an array, ref, raw ptr, fn ptr, `!`, or `()`).
    pub always_sized: bool,
    /// Variant names for enums (empty for structs and unions), known from `Want::Head` without
    /// lowering field types.
    pub variant_names: OwnedVec<'static, Name>,
}

/// Whether `detail`/`v` is syntactically guaranteed `Sized` without lowering any field types.
/// Computed once in `adt_head` and carried verbatim on [`AdtRow::always_sized`] so unfrozen
/// `Want::Head`, `Want::Adt`, and frozen `Head::Adt` records agree bit-for-bit.
fn is_always_sized_tail(v: &ZirBodyView<'_>, detail: ItemDetail) -> Result<bool, Why> {
    if !matches!(detail, ItemDetail::Struct) {
        return Ok(true);
    }
    let rows = v.rows(v.list(head::FIELDS))?;
    let Some(&last) = rows.last() else {
        return Ok(true);
    };
    let field = lf::Field::decode(last)?;
    Ok(match v.ty(field.ty)? {
        lf::TypeRef::Array { .. }
        | lf::TypeRef::Ref { .. }
        | lf::TypeRef::Ptr { .. }
        | lf::TypeRef::FnPtr { .. }
        | lf::TypeRef::Never => true,
        lf::TypeRef::Tuple(list) => list.len == 0,
        lf::TypeRef::Path(_) | lf::TypeRef::OutRef { .. } | lf::TypeRef::Slice(_)
        | lf::TypeRef::Dyn(_) | lf::TypeRef::Impl(_) | lf::TypeRef::Infer
        | lf::TypeRef::Macro(_) | lf::TypeRef::For { .. } | lf::TypeRef::Pat { .. }
        | lf::TypeRef::Record(_) | lf::TypeRef::Union(_) | lf::TypeRef::InRegion { .. }
        | lf::TypeRef::Refined { .. } | lf::TypeRef::Error => false,
    })
}

impl AdtRow {
    pub(super) fn validate_variant_keys(&self, owner: ItemKey, alloc: Alloc<'_>) -> Result<(), &'static str> {
        if !self.declared_variance.is_empty() && (u32::try_from(self.declared_variance.len()) != Ok(self.generics)
            || self.declared_variance.iter().all(|v| *v == blaze_zir::TypeParamVariance::Inferred))
        {
            return Err("invalid ADT variance column");
        }
        Self::validate_variants(owner, self.kind, &self.variants, &self.variant_non_exhaustive, self.fields.len(), alloc)
    }

    pub(super) fn validate_variants(
        owner: ItemKey,
        kind: tc::AdtKind,
        variants: &[tc::Variant],
        markers: &[bool],
        field_count: usize,
        alloc: Alloc<'_>,
    ) -> Result<(), &'static str> {
        if variants.len() != markers.len() {
            return Err("an ADT needs one non-exhaustive marker per variant");
        }
        let field_count = u32::try_from(field_count).map_err(|_| "too many fields in an ADT")?;
        let mut seen = guard(blaze_hash::cap::Set::new(), alloc);
        for (variant, &marked) in variants.iter().zip(markers) {
            if variant.key == ItemKey(0) {
                return Err("a variant has a zero key");
            }
            if variant.key == owner {
                return Err("a variant has its owner's key");
            }
            if marked && kind != tc::AdtKind::Enum {
                return Err("a non-enum has a non-exhaustive variant");
            }
            if variant.fields.start.checked_add(variant.fields.len).map_or(true, |end| end > field_count) {
                return Err("a variant's fields run past the ADT's");
            }
            if kind == tc::AdtKind::Union && variant.ctor == tc::CtorKind::Tuple {
                return Err("a union cannot have a tuple constructor");
            }
            if variants.len() > 1 {
                with alloc = alloc {
                    if !seen.0.insert(variant.key) {
                        return Err("duplicate variant key in an ADT");
                    }
                }
            }
        }
        Ok(())
    }

    /// Derived only from declaration order, never serialized or iterated for a digest.
    pub(super) fn index_fields(fields: &[tc::Field], alloc: Alloc<'static>) -> Guarded<'static, Map<Name, usize>> {
        let mut index = guard(Map::new(), alloc);
        with alloc = alloc {
            index.0.reserve(fields.len());
            for (at, field) in fields.iter().enumerate() {
                // Names may recur across variants. Preserve the first match.
                index.0.entry(field.name).or_insert(at);
            }
        }
        index
    }
}

/// A struct, enum or union: the checker's `Adt` parts.
pub struct AdtRow {
    /// Portable slots including consts, empty when every slot is inferred.
    pub(super) declared_variance: OwnedVec<'static, blaze_zir::TypeParamVariance>,
    pub kind: tc::AdtKind,
    pub generics: u32,
    pub marks: CoherenceMarks,
    /// Syntactic `Sized` guarantee from `adt_head` (`is_always_sized_tail`), persisted in
    /// `Head::Adt` so frozen `AdtHeader` queries agree bit-for-bit with unfrozen `Want::Head`.
    pub always_sized: bool,
    /// Declared lifetime parameters, in declaration order, separate from type and const parameters.
    pub lifetimes: u32,
    /// One region row per field in variant order, shared with the borrow checker.
    pub field_regions: super::borrows::AdtFieldRegions,
    pub variants: OwnedVec<'static, tc::Variant>,
    /// Parallel to variants, including unit and braced variants without a ctor signature.
    pub variant_non_exhaustive: OwnedVec<'static, bool>,
    pub fields: OwnedVec<'static, tc::Field>,
    pub(super) field_index: Guarded<'static, Map<Name, usize>>,
    /// Per-field visibility (`MemberVis`), parallel to `fields` (enums: `MemberVis::Public`),
    /// read by `World::member_visible` during field-access autoderef so private fields of a
    /// wrapper type (e.g. `ManuallyDrop::value`) do not shadow the deref target's fields.
    pub field_vis: OwnedVec<'static, MemberVis>,
    /// Its `#[repr(..)]`: what layout reads.
    pub repr: blaze_build::layout::ReprAttrs,
    /// Its `#[rustc_layout_scalar_valid_range_start(s)]` and `..._end(e)`, as written (each
    /// `None` when absent): the ONE fact of a narrowed valid range (rule 30) that layout's
    /// `valid_range` answers (blaze-build layout.rs narrows the struct's one scalar by it; a
    /// pattern type's range is its type's, `PNode::Pat`, never here). Read by [`valid_range_of`].
    pub valid: blaze_build::layout::ValidRange,
    /// An enum's discriminant by variant, explicit or implicit, in its discriminant type
    /// ([`discr_ty`]); empty for a struct or union. Layout's `discriminant` answers from it.
    pub discrs: OwnedVec<'static, i128>,
    /// Marked `#[blaze::args]` (rule 83, D126): an options struct, a call's named arguments and
    /// nothing else. The world answers it as [`tc::TypeAttrs::ARGS`] (world_items.rs `attrs`),
    /// which the body check's `args-inline` reads (blaze-typeck rules/args_inline.rs); the head
    /// record keeps it, so an ADT of any crate is known.
    pub args: bool,
    /// Marked `#[blaze::capability]` (`docs/plan/design/drop-with.md`, section 6): a
        /// host/runtime capability that cannot be stored as a field (directly or transitively) inside
    /// any type defined in a `#![blaze::sans_io]` crate or module. Answered as
    /// [`tc::TypeAttrs::CAPABILITY`].
    pub capability: bool,
    /// Marked `#[blaze::handle]` (`docs/plan/design/sans-io-machines.md`, section 2): an inert
        /// generational handle token allowed inside `#![blaze::sans_io]` ADTs and itself checked to
    /// store no `#[blaze::capability]` fields. Answered as [`tc::TypeAttrs::HANDLE`].
    pub handle: bool,
    /// Defined inside a `#![blaze::sans_io]` crate or module (or marked `#[blaze::sans_io]`):
    /// checked by `blaze::capability_in_sans_io` (`blaze-typeck` `rules/capability.rs`). Answered
    /// as [`tc::TypeAttrs::SANS_IO`].
    pub sans_io: bool,
    /// Marked `#[blaze::coarse_key]` (rule 21 / item-query boundary): a crate- or file-wide
    /// container forbidden as a parameter of `#[blaze::item_query]` functions. Answered as
    /// [`tc::TypeAttrs::COARSE_KEY`].
    pub coarse_key: bool,
    /// Marked `#[blaze::pod]`: compiler-verified plain-old-data invariant (`#[repr(C)]` or
    /// `#[repr(transparent)]`, zero padding bytes, all bit patterns valid, no pointers/refs/Drop/
    /// `UnsafeCell`). Answered as [`tc::TypeAttrs::POD`].
    pub pod: bool,
    /// Marked `#[blaze::zeroable]`: compiler-verified all-zeroes bit-pattern validity. Answered as
    /// [`tc::TypeAttrs::ZEROABLE`].
    pub zeroable: bool,
    /// Marked `#[blaze::immovable]`: address-stable immovable ADT that may be constructed in
    /// place (`let x = ...` or `&out T`) and borrowed (`&T`/`&mut T`), never `Copy` and never
    /// moved after initialization. Answered as [`tc::TypeAttrs::IMMOVABLE`].
    pub immovable: bool,
    /// Marked `#[blaze::reflect]`: comptime field reflection metadata (`name`, `index`, `offset`,
    /// `size`, `align`, `ty_name`, `type_tag`) for `inline for`, `bstd::ecs::reflect`, and
    /// zero-copy schema derivation. Answered as [`tc::TypeAttrs::REFLECT`].
    pub reflect: bool,
    /// Marked `#[blaze::soa]`: compiler-planned single-slab Structure-of-Arrays backed directly
    /// by `blaze_ty::soa_ty::SoaLayoutPlan` and `SoaLenEnv`. Answered as [`tc::TypeAttrs::SOA`].
    pub soa: bool,
    /// A declaration-level `#[non_exhaustive]`, independent of any variant attributes.
    pub non_exhaustive: bool,
    /// Its `#[blaze::linear]`, `#[blaze::must_handle]` and `#[blaze::holds]` marks, read by the
    /// linearity check (borrow_linear.rs).
    pub linear: LinearMarks,
}

/// Reads one `#[rustc_layout_scalar_valid_range_start(n)]` or `..._end(n)` (its path `path` as
/// written, its argument text `args`, `(n)` or `n`) of an ADT of `kind` into `out`. rustc's rule
/// (rustc_middle `layout_scalar_valid_range`): the attribute takes one integer literal, sits on a
/// struct, and bounds the struct's one scalar; the end is inclusive. The literal is any radix
/// with `_`s and a suffix, never negative; a repeated bound, another suffix of the path, a union
/// or enum, or a value past `u128` is refused by name (layout refuses a struct that is not one
/// scalar or one wide pointer).
pub(crate) fn valid_range_of(path: &str, args: &str, kind: tc::AdtKind, out: &mut blaze_build::layout::ValidRange) -> Result<(), &'static str> {
    let which = path.strip_prefix("rustc_layout_scalar_valid_range_").map(str::trim);
    if kind != tc::AdtKind::Struct {
        return Err("a `rustc_layout_scalar_valid_range_*` attribute on an enum or union (rustc takes it on a struct only)");
    }
    let args = args.trim();
    let inner = args.strip_prefix('(').and_then(|a| a.strip_suffix(')')).unwrap_or(args).trim();
    if inner.starts_with('-') || inner.contains(',') {
        return Err("a `rustc_layout_scalar_valid_range_*` bound that is not one non-negative integer literal");
    }
    let value = crate::front_words::int_value(inner).ok_or("a `rustc_layout_scalar_valid_range_*` bound that is not one integer literal")?;
    let slot = match which {
        Some("start") => &mut out.start,
        Some("end") => &mut out.end,
        Some(_) | None => return Err("a `rustc_layout_scalar_valid_range_*` attribute other than `_start` and `_end`"),
    };
    if slot.is_some() {
        return Err("a `rustc_layout_scalar_valid_range_*` bound written twice");
    }
    *slot = Some(value);
    Ok(())
}

/// Whether `key` is the lang item `lang` of its crate (question 15, [`NamesSource::each_lang`]).
fn is_lang_item<'n, S: NamesSource<'n>>(names: S, key: LibKey, lang: &str) -> bool {
    let Some(krate) = names.crate_of(key) else { return false };
    let mut found = false;
    names.each_lang(krate, &mut |n, k| found |= n == lang && k == key);
    found
}

/// Strip just the Blaze tool prefix, accepting spaces around the separator.
fn blaze_attr(path: &str) -> Option<&str> {
    let (tool, rest) = path.split_once("::")?;
    (tool.trim() == "blaze").then_some(rest.trim())
}

pub(super) fn is_blaze_attr(path: &str, name: &str) -> bool {
    blaze_attr(path) == Some(name)
}

/// An ADT's linearity marks, read off its tool attributes once when its head is made and kept
/// in the head record (`docs/plan/design/linear.md` rules 1 and 7,
/// `errors-must-be-handled.md`): what the linearity check (front2 borrow_linear.rs) reads of an
/// ADT, never its spelling.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LinearMarks(u8);

impl LinearMarks {
    const LINEAR: u8 = 1;
    const MUST_HANDLE: u8 = 1 << 1;
    const HOLDS: u8 = 1 << 2;
    const BUMP_ALLOC: u8 = 1 << 3;

    /// `#[blaze::linear]`: a value of it may not be dropped implicitly.
    pub fn linear(self) -> bool {
        self.0 & Self::LINEAR != 0
    }

    /// `#[blaze::must_handle]`: an error that is propagated, matched by variant or moved, never
    /// dropped.
    pub fn must_handle(self) -> bool {
        self.0 & Self::MUST_HANDLE != 0
    }

    /// `#[blaze::holds]`: a value of it holds a value of each of its type arguments although
    /// no field does (linear.md rule 7).
    pub fn holds(self) -> bool {
        self.0 & Self::HOLDS != 0
    }

    /// `#[blaze::bump_alloc]`: bulk-reclaimed bump/arena allocator whose `DropWith` calls on
    /// `!needs_drop` payloads can be elided to 0 instructions.
    pub fn bump_alloc(self) -> bool {
        self.0 & Self::BUMP_ALLOC != 0
    }

    pub(super) fn byte(self) -> u8 {
        self.0
    }

    pub(super) fn from_byte(byte: u8) -> Option<Self> {
        (byte & !(Self::LINEAR | Self::MUST_HANDLE | Self::HOLDS | Self::BUMP_ALLOC) == 0).then_some(Self(byte))
    }
}

/// Whether an attribute's path, as written, is `blaze::hot_state` (spaces around `::` allowed) or
/// bare `hot_state` on a struct marked for comptime-safe hot-reload state migration.
pub fn is_hot_state_attr(path: &str) -> bool {
    is_blaze_attr(path, "hot_state") || path.trim() == "hot_state"
}

/// An enum's discriminant type (the Reference, "Enumerations", "Discriminants": "Under the
/// default representation, the discriminant is interpreted as an `isize` value"; a primitive
/// representation `#[repr(u8)]` makes it that integer type), as the checker's `DiscrRepr`.
pub fn discr_ty(repr: blaze_build::layout::ReprAttrs) -> tc::DiscrRepr {
    match repr.int {
        Some(blaze_build::layout::IntRepr::Signed(i)) => tc::DiscrRepr::Int(i),
        Some(blaze_build::layout::IntRepr::Unsigned(u)) => tc::DiscrRepr::Uint(u),
        None => tc::DiscrRepr::Int(tc::IntTy::Isize),
    }
}

/// Each variant's discriminant (the Reference, "Enumerations", "Discriminants"): a written
/// one is a constant expression of the discriminant type ([`Builder::const_term`]: a literal or
/// a constant item; another expression is [`Why::ConstPath`] naming it); an implicit one is
/// the previous variant's plus one (the first's is 0). Two variants with one value are the
/// language's error (E0081), as is one past the type's range.
fn discriminants<'a, 'n, S: NamesSource<'n>>(b: &Builder<'_, Maps, S>, tys: &mut PortableTys<'a>, env: &Env<'_>, v: &ZirBodyView<'_>, repr: blaze_build::layout::ReprAttrs, written: &[(Option<lf::ConstIdx>, Range)]) -> Result<OwnedVec<'a, i128>, Why> {
    let mut out: OwnedVec<'a, i128> = OwnedVec::with_capacity_in(written.len(), tys.alloc());
    let Some(&(_, first_site)) = written.first() else { return Ok(out) };
    let (node, signed) = match discr_ty(repr) {
        tc::DiscrRepr::Int(i) => (PNode::Int(i), true),
        tc::DiscrRepr::Uint(u) => (PNode::Uint(u), false),
        tc::DiscrRepr::Unread => return Err(Why::Program("an enum with no discriminant type".into(), first_site)),
    };
    let ty = intern(tys, node)?;
    let Some(&(shown, _)) = super::types::PRIMS.iter().find(|(_, n)| *n == node) else {
        return Err(Why::Program("a discriminant type with no name".into(), first_site));
    };
    let bits: u32 = match shown {
        "i8" | "u8" => 8,
        "i16" | "u16" => 16,
        "i32" | "u32" => 32,
        "i128" | "u128" => 128,
        _ => 64,
    };
    // LayoutFacts::discriminant carries raw repr(u128) bits in i128. Every
    // storage pattern is valid, but ordering and arithmetic remain unsigned.
    let unsigned128 = !signed && bits == 128;
    let (least, most): (i128, i128) = match (signed, bits) {
        (true, 128) | (false, 128) => (i128::MIN, i128::MAX),
        (true, w) => (-(1i128 << (w - 1)), (1i128 << (w - 1)) - 1),
        (false, w) => (0, (1i128 << w) - 1),
    };
    // A written discriminant that is a constant not evaluated yet (a constant item, or an
    // expression `1 << 0`: an anonymous constant, front2/anon.rs) is a need; EVERY written one
    // is asked before the first need is returned, so the driver evaluates them in one round.
    let mut need: Option<Why> = None;
    let alloc = tys.alloc();
    let mut positions = guard(Map::<i128, usize>::new(), alloc);
    for (k, &(c, r)) in written.iter().enumerate() {
        let value = match c {
            Some(c) => {
                let at = v.const_range(c)?;
                let cr = v.site(at)?;
                let made = match b.const_term(tys, env, v.text_at(at)?, cr, &|_| Ok(ty)) {
                    Ok(made) => made,
                    Err(why @ Why::NeedConst(..)) => {
                        need.get_or_insert(why);
                        continue;
                    }
                    Err(why) => return Err(why),
                };
                if need.is_some() {
                    continue;
                }
                let Some(&PNode::ConstValue { bits: raw, .. }) = tys.view().get(made) else {
                    return Err(Why::ConstPath(Box::from(v.text_at(at)?.trim()), cr));
                };
                // The bits are the value's in the type's width: sign-extend a signed one.
                let extended = if signed && bits < 128 && raw >> (bits - 1) & 1 == 1 {
                    raw | !((1u128 << bits) - 1)
                } else {
                    raw
                };
                i128::from_ne_bytes(extended.to_ne_bytes())
            }
            // After a need the values so far are not all known: nothing is judged this pass.
            None if need.is_some() => continue,
            None => match out.last() {
                None => 0,
                // Only the all-ones bit pattern has no successor in repr(u128).
                Some(&prev) if unsigned128 && prev != -1 => prev.wrapping_add(1),
                Some(&prev) if !unsigned128 && prev < most => prev + 1,
                Some(_) => {
                    let limit: &dyn core::fmt::Display = if unsigned128 { &u128::MAX } else { &most };
                    return Err(Why::Program(format!("enum discriminant overflowed: the variant after the value {limit} has no value of `{shown}` (E0370)").into_boxed_str(), r));
                }
            },
        };
        if value < least || value > most {
            return Err(Why::Program(format!("the discriminant {value} is not a `{shown}`").into_boxed_str(), r));
        }
        let previous = if written.len() <= 16 {
            out.iter().position(|&o| o == value)
        } else {
            // The first repeat exits immediately, so the replaced index is always the first.
            with alloc = alloc { positions.0.insert(value, k) }
        };
        if let Some(j) = previous {
            let raw = u128::from_ne_bytes(value.to_ne_bytes());
            let value: &dyn core::fmt::Display = if unsigned128 { &raw } else { &value };
            return Err(Why::Program(format!("discriminant value `{value}` assigned more than once (E0081): variants {j} and {k}").into_boxed_str(), r));
        }
        out.push_in(value);
    }
    if let Some(why) = need {
        return Err(why);
    }
    Ok(out)
}

/// `#[rustc_legacy_const_generics(..)]`'s arguments (`args`, the parenthesized list): the
/// unsuffixed decimal positions, comma separated, appended to `out` in written order (the
/// checker binds them to the own const parameters in that order). Any other form is refused.
fn legacy_positions(args: &str, r: Range, out: &mut OwnedVec<'_, u32>) -> Result<(), Why> {
    let inner = args.trim().strip_prefix('(').and_then(|a| a.strip_suffix(')')).ok_or(Why::Unsupported("a `rustc_legacy_const_generics` attribute without a parenthesized list", r))?;
    for part in inner.split(',').map(|part| part.trim()).filter(|p| !p.is_empty()) {
        if !part.bytes().all(|b| b.is_ascii_digit()) {
            return Err(Why::Unsupported("a `rustc_legacy_const_generics` position that is not an unsuffixed decimal integer", r));
        }
        let k = part.parse::<u32>().map_err(|error| Why::Program(
            format!("invalid `rustc_legacy_const_generics` position `{part}`: {error}").into_boxed_str(), r,
        ))?;
        out.push_in(k);
    }
    Ok(())
}

/// The `const` qualifier and the cfg-expanded attributes used when typing and binding calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FnQualifiers(u16);

impl FnQualifiers {
    // Bit zero is free in the function subset of TypeAttrs.
    pub const CONST: Self = Self(1);
    const ATTRS: u64 = tc::TypeAttrs::PROMOTABLE | tc::TypeAttrs::INTRINSIC | tc::TypeAttrs::TARGET_FEATURE;
    const INTERNAL_SYMBOL: u16 = 1 << 1;
    const RENAMED_INTERNAL: u16 = 1 << 3;
    const WRITES_LIFETIMES: u16 = 1 << 6;
    const DEPRECATED_SAFE_2024: u16 = 1 << 7;
    /// `#[blaze::consumes]` (docs/plan/design/linear.md): the fn ends the linear values it
        /// takes by value, so its by-value parameters are not linear in its body.
    const CONSUMES: u16 = 1 << 8;
    /// `#[blaze::item_query]`: checked by `coarse-key-in-item-query` (`blaze-typeck`).
    const ITEM_QUERY: u16 = 1 << 9;
    /// `#[blaze::pure]`: pure function marker exposed on `TypeAttrs::PURE`.
    const PURE: u16 = 1 << 10;
    /// `#[rustc_const_stable(..)]` or `#[rustc_const_stable_indirect]`.
    const CONST_STABLE: u16 = 1 << 11;
    /// `#[rustc_do_not_const_check]`: hooked by const-eval (`core::panicking::panic_fmt`,
    /// intrinsic fallback bodies); skips const-checking of this body.
    const DO_NOT_CONST_CHECK: u16 = 1 << 12;
    /// Initializers discharge `?` at compile time. A const fn can still return a residual.
    const INITIALIZER: u16 = 1 << 13;
    const MODE_SHIFT: u32 = 14;
    const MODE_MASK: u16 = 3 << Self::MODE_SHIFT;

    pub fn fn_mode(self) -> tc::FnMode {
        sig::fn_mode(u32::from(self.0 >> Self::MODE_SHIFT) << sig::FN_MODE_SHIFT)
    }

    fn of_flags(flags: u32) -> Self {
        let mut bits = u16::from(flags & sig::CONST != 0);
        bits |= u16::from(super::head_record::fn_mode_byte(sig::fn_mode(flags))) << Self::MODE_SHIFT;
        if flags & sig::PURE != 0 {
            bits |= Self::PURE;
        }
        Self(bits)
    }

    /// Whether the declaration writes a lifetime (including `'_`). This is the borrow
    /// checker's callee flag. The original spelling matters even when lifetimes are erased.
    pub(super) fn note_lifetimes(mut self, text: &str) -> Self {
        let text = super::head_text::after_outer_trivia(text);
        let head = text.split('{').next().unwrap_or(text).as_bytes();
        if head.iter().enumerate().any(|(i, &byte)| byte == b'\'' && head.get(i + 1).is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_') && head.get(i + 2) != Some(&b'\'')) {
            self.0 |= Self::WRITES_LIFETIMES;
        }
        self
    }

    pub fn writes_lifetimes(self) -> bool {
        self.0 & Self::WRITES_LIFETIMES != 0
    }

    fn attribute(&mut self, path: &str) {
        const fn qualifier_bit(bit: u64) -> u16 {
            let [lo, hi, ..] = bit.to_le_bytes();
            u16::from_le_bytes([lo, hi])
        }
        const _: () = assert!(FnQualifiers::ATTRS <= 0xffff);
        use super::fn_attrs::{COMPTIME, DEPRECATED_SAFE_2024, INTRINSIC, PROMOTABLE, TARGET_FEATURE};
        if path == NON_CONST_TRAIT_METHOD_ATTR {
            self.0 &= !Self::CONST.0;
            return;
        }
        self.0 |= match path {
            PROMOTABLE => qualifier_bit(tc::TypeAttrs::PROMOTABLE),
            INTRINSIC => qualifier_bit(tc::TypeAttrs::INTRINSIC),
            TARGET_FEATURE => qualifier_bit(tc::TypeAttrs::TARGET_FEATURE),
            COMPTIME => Self::CONST.0,
            DEPRECATED_SAFE_2024 => Self::DEPRECATED_SAFE_2024,
            CONST_STABLE_ATTR | CONST_STABLE_INDIRECT_ATTR | INTRINSIC_CONST_STABLE_INDIRECT_ATTR => Self::CONST_STABLE,
            DO_NOT_CONST_CHECK_ATTR => Self::DO_NOT_CONST_CHECK,
            super::internal_symbol::ATTR => Self::INTERNAL_SYMBOL,
            _ if is_blaze_attr(path, "consumes") => Self::CONSUMES,
            _ if is_blaze_attr(path, "item_query") => Self::ITEM_QUERY,
            _ if is_blaze_attr(path, "pure") => Self::PURE,
            _ => 0,
        };
    }

    /// Marked `#[blaze::consumes]`: its by-value parameters are not linear in its body.
    pub fn consumes(self) -> bool {
        self.0 & Self::CONSUMES != 0
    }

    /// Marked `#[blaze::item_query]`.
    pub fn item_query(self) -> bool {
        self.0 & Self::ITEM_QUERY != 0
    }

    /// Marked `#[blaze::pure]`.
    pub fn pure(self) -> bool {
        self.0 & Self::PURE != 0
    }

    fn of(v: &ZirBodyView<'_>) -> Result<Self, Why> {
        let mut qualifiers = Self::of_flags(head_word(v, head::FLAGS)?).note_lifetimes(v.item());
        for &row in v.rows(v.list(head::ATTRS))? {
            qualifiers.attribute(v.text_at(v.attr(row)?.path)?.trim());
        }
        Ok(qualifiers)
    }

    pub(super) fn from_bits(bits: u16) -> Option<Self> {
        // All 16 bits are assigned. Mode 3 is reserved and must never reach the decoder.
        let valid_mode = bits & Self::MODE_MASK != Self::MODE_MASK;
        let valid_rename = bits & Self::RENAMED_INTERNAL == 0 || bits & Self::INTERNAL_SYMBOL != 0;
        (valid_mode && valid_rename).then_some(Self(bits))
    }

    pub(super) fn bits(self) -> u16 {
        self.0
    }

    pub fn typing(self) -> tc::TypeAttrs {
        let mut bits = u64::from(self.0) & Self::ATTRS;
        if self.0 & Self::DEPRECATED_SAFE_2024 != 0 {
            bits |= tc::TypeAttrs::DEPRECATED_SAFE_2024;
        }
        if self.0 & Self::ITEM_QUERY != 0 {
            bits |= tc::TypeAttrs::ITEM_QUERY;
        }
        if self.0 & Self::PURE != 0 {
            bits |= tc::TypeAttrs::PURE;
        }
        tc::TypeAttrs(bits)
    }

    pub fn internal_symbol(self) -> bool {
        self.0 & Self::INTERNAL_SYMBOL != 0
    }

    pub fn renamed_internal(self) -> bool {
        self.0 & Self::RENAMED_INTERNAL != 0
    }

    pub fn is_const(self) -> bool {
        self.0 & Self::CONST.0 != 0
    }

    /// Whether this fn carries `#[rustc_const_stable(..)]` or `#[rustc_const_stable_indirect]`.
    pub fn is_const_stable(self) -> bool {
        self.0 & Self::CONST_STABLE != 0
    }

    /// Whether this fn carries `#[rustc_do_not_const_check]`.
    pub fn do_not_const_check(self) -> bool {
        self.0 & Self::DO_NOT_CONST_CHECK != 0
    }

    pub fn is_initializer(self) -> bool {
        self.0 & Self::INITIALIZER != 0
    }
}

const CONST_STABLE_ATTR: &str = "rustc_const_stable";
const CONST_STABLE_INDIRECT_ATTR: &str = "rustc_const_stable_indirect";
const INTRINSIC_CONST_STABLE_INDIRECT_ATTR: &str = "rustc_intrinsic_const_stable_indirect";
const NON_CONST_TRAIT_METHOD_ATTR: &str = "rustc_non_const_trait_method";
const DO_NOT_CONST_CHECK_ATTR: &str = "rustc_do_not_const_check";
const CONST_UNSTABLE_ATTR: &str = "rustc_const_unstable";
const ALLOW_CONST_FN_UNSTABLE_ATTR: &str = "rustc_allow_const_fn_unstable";

/// Parses `#[rustc_allow_const_fn_unstable(feat1, feat2, ..)]` feature identifiers into `out`.
fn parse_allow_const_fn_unstable(args: &str, out: &mut OwnedVec<'static, Name>, seen: &mut blaze_hash::cap::Set<Name>) {
    use parser::SyntaxKind as K;
    let lexed = parser::LexedStr::new(parser::Edition::Edition2024, args);
    let alloc = *out.allocator();
    with alloc = alloc {
        for i in 0..lexed.len() {
            if lexed.kind(i) == K::IDENT && lexed.error(i).is_none() {
                let name = Name::of(lexed.text(i));
                if seen.insert(name) {
                    out.push_in(name);
                }
            }
        }
    }
}

/// Reads an optional `#[rustc_const_unstable(feature = "..", ..)]` from a container (`impl` or
/// `trait`) view so member fns inherit it unless they declare their own const stability.
fn const_unstable_of_view(v: &ZirBodyView<'_>) -> Result<Option<Unstable>, Why> {
    let mut found = None;
    for &row in v.rows(v.list(head::ATTRS))? {
        let attr = v.attr(row)?;
        if v.text_at(attr.path)?.trim() == CONST_UNSTABLE_ATTR {
            found = Some(Unstable::of_args(v.text_at(attr.args)?)?);
        }
    }
    Ok(found)
}

/// A fn's signature: generics `0..parent` are its trait's or impl's, `parent..parent + own` its
/// own; `text` is the item's text its body is lowered from.
pub struct FnHead<'n> {
    pub lib: LibKey,
    pub text: &'n str,
    /// Bytes before the function body or static initializer delimiter, or `None` for the whole item.
    pub text_prefix: Option<u32>,
    /// True when `text` is synthesized by the front end (e.g. RFC 3681 field defaults `const _: T = v;`)
    /// rather than borrowed from a source item in `names`, so the head record embeds the text inline.
    pub text_inline: bool,
    pub container: Option<ItemKey>,
    pub parent: u32,
    pub own: u32,
    /// The first `declared` of the `own` parameters are written in `<..>`; the rest are the
    /// anonymous parameters of its `impl Trait` arguments (`own - anon.len()`).
    pub declared: u32,
    pub self_param: bool,
    /// Its ABI and safety: the header of the fn pointer it reifies to.
    pub header: tc::FnPtrHeader,
    /// Written unsafe grant, including malformed and unscoped grants.
    pub unsafe_hazards: Option<blaze_zir::UnsafeHazards>,
    /// A C-variadic foreign fn (`...` last): `inputs` are the declared parameters only.
    pub c_variadic: bool,
    pub qualifiers: FnQualifiers,
    /// `#[rustc_const_unstable(feature = "..", implied_by = "..")]` on this fn (or inherited
    /// from its `const impl` / `const trait` container when unmarked), persisted in `K_FN`.
    pub const_unstable: Option<Unstable>,
    /// Feature names listed in `#[rustc_allow_const_fn_unstable(..)]` on this fn, persisted in `K_FN`.
    pub allow_const_fn_unstable: OwnedVec<'static, Name>,
    /// Opt-in checked complexity contract (`#[blaze::cost(...)]`), persisted in `K_FN` and
    /// exposed to `blaze-typeck` via `TypeAttrs::with_cost`.
    pub cost: tc::CostContract,
    /// The declared row and trailing capability slots are persisted together in K_FN.
    pub authority: FnAuthority<UsingParams<'static>>,
    /// Bitmask of generic type parameter indices (`0..64`, container params `0..parent` then own
    /// `parent..parent + declared`) marked `#[blaze::linear]` (docs/plan/design/linear.md).
        pub linear_type_params: u64,
    /// Bitmask of input parameter indices (`0..64`, including `self` at index 0) marked
    /// `#[blaze::consumes]`.
    pub consumes_params: u64,
    /// Declared partial-borrow field views `(param_idx, FieldView)` (`&self.{a, mut b}`,
    /// `&T.{a, mut b}`, `&self.{.. - b}`), sorted by `param_idx`; empty for non-view functions.
    pub param_views: OwnedVec<'static, (u16, tc::FieldView)>,
    /// Explicit function-pointer bounds by formal input slot, including any receiver.
    /// Equal portable pointer types can carry different bounds in distinct slots.
    pub fn_ptr_effects: OwnedVec<'static, (u32, blaze_effects::EffectSet)>,
    /// Effect bounds declared on generic type parameters `(param_index, row)` (`#[blaze::pure] F`,
    /// `#[blaze::expect(..)] F`, etc.), inherited from container + own generics.
    pub effect_type_params: OwnedVec<'static, (u32, blaze_effects::ItemRow)>,
    /// `#[rustc_legacy_const_generics(i, ..)]`'s positions, as written: the call argument at
    /// each is the next own const generic argument (blaze-typeck rules/legacy_const.rs). Empty
    /// for every other fn.
    pub legacy_const_generics: OwnedVec<'static, u32>,
    pub inputs: OwnedVec<'static, PTy>,
    /// Full signature column. Typeck slices off implicit receivers and capabilities.
    pub input_names: OwnedVec<'static, Option<Name>>,
    /// Hashed names alone cannot recover an underscore prefix.
    pub positional_opt_out: OwnedVec<'static, bool>,
    /// One flag per input, omitted for required-only signatures.
    pub param_defaults: OwnedVec<'static, bool>,
    /// Parallel to `param_defaults`. Only validated scalars can be omitted.
    pub default_scalars: OwnedVec<'static, Option<u128>>,
    /// Written capture modes and effect variables belong to the slot, not the interned type.
    pub param_callables: OwnedVec<'static, Option<tc::effect_row::Callable>>,
    pub output: PTy,
    /// Lexical region annotations on the return type (`-> T in r` or `-> (A in r1, B in r2)`),
    /// in left-to-right source order.
    pub return_regions: OwnedVec<'static, Name>,
    /// Lexical region annotations on parameter types (`(param_index, region_name)`), including
    /// multiple regions per parameter.
    pub param_regions: OwnedVec<'static, (u32, Name)>,
    pub has_body: bool,
    /// The names its body's types are read with, as its signature was: the module, every
    /// generic parameter in scope (the container's first, then its own), `Self` and the
    /// container's associated types. One home: a body is lowered in the env its head was.
    pub module: LibKey,
    pub params: OwnedVec<'static, (Name, u32)>,
    /// Which of those are const parameters, with their types ([`Env::consts`]).
    pub consts: OwnedVec<'static, (u32, PTy)>,
    /// The trait bounds on those parameters (the container's, then its own).
    pub bounds: OwnedVec<'static, ParamBound>,
    pub self_: SelfTy,
    pub self_assoc: OwnedVec<'static, (Name, PTy)>,
}

/// The environment in which a free item body is lowered. A local item's body belongs to
/// its enclosing module, even when a block module supplied its signature's names.
pub(super) struct FreeBodyHead<'s, 'n> {
    pub head: &'s FnHead<'n>,
    pub module: LibKey,
    pub marks: Option<TextMarks<'n>>,
}

impl<'n> FnHead<'n> {
    /// Both live and decoded heads retain the complete trailing capability column.
    pub(super) fn front_function(&self) -> FrontFunction<'_, UsingParams<'static>> {
        FrontFunction {
            param_names: self.input_names.as_slice(),
            authority: &self.authority,
            is_const_fn: self.qualifiers.is_const() && !self.qualifiers.is_initializer(),
            is_unsafe: self.header.safety == tc::Safety::Unsafe,
            is_initializer: self.qualifiers.is_initializer(),
        }
    }

    /// Anonymous constants have synthetic text and no written qualifiers.
    pub(super) fn inline_const(lib: LibKey, text: &'n str, module: LibKey, output: PTy, alloc: Alloc<'static>) -> Self {
        Self::constant(lib, text, module, output, FnQualifiers::CONST.note_lifetimes(text), alloc)
    }

    fn constant(lib: LibKey, text: &'n str, module: LibKey, output: PTy, qualifiers: FnQualifiers, alloc: Alloc<'static>) -> Self {
        Self {
            lib, text, module, output, text_prefix: None, text_inline: true, has_body: true,
            container: None, parent: 0, own: 0, declared: 0, self_param: false,
            header: tc::FnPtrHeader::RUST, unsafe_hazards: None, c_variadic: false,
            qualifiers: FnQualifiers(qualifiers.bits() | FnQualifiers::INITIALIZER),
            const_unstable: None,
            allow_const_fn_unstable: OwnedVec::new_in(alloc),
            cost: tc::CostContract::NONE,
            authority: FnAuthority::from_head(blaze_effects::ItemRow::Unmarked, None, UsingParams::new_in(alloc), false),
            linear_type_params: 0,
            consumes_params: 0,
            param_views: OwnedVec::new_in(alloc),
            fn_ptr_effects: OwnedVec::new_in(alloc),
            effect_type_params: OwnedVec::new_in(alloc),
            legacy_const_generics: OwnedVec::new_in(alloc),
            inputs: OwnedVec::new_in(alloc),
            input_names: OwnedVec::new_in(alloc),
            positional_opt_out: OwnedVec::new_in(alloc),
            param_defaults: OwnedVec::new_in(alloc),
            default_scalars: OwnedVec::new_in(alloc),
            param_callables: OwnedVec::new_in(alloc),
            return_regions: OwnedVec::new_in(alloc),
            param_regions: OwnedVec::new_in(alloc),
            params: OwnedVec::new_in(alloc),
            consts: OwnedVec::new_in(alloc),
            bounds: OwnedVec::new_in(alloc),
            self_: SelfTy::None,
            self_assoc: OwnedVec::new_in(alloc),
        }
    }

    fn associated_const(
        lib: LibKey, text: &'n str, output: PTy, (container, parent): (ItemKey, u32),
        (env, bounds): (&Env<'_>, &[ParamBound]), v: &ZirBodyView<'_>, alloc: Alloc<'static>,
    ) -> Result<Self, Why> {
        let qualifiers = FnQualifiers::of(v)?;
        Ok(Self {
            has_body: v.head.get(head::FLAGS).copied().unwrap_or(0) & sig::HAS_BODY != 0,
            text_inline: false, container: Some(container), parent,
            params: OwnedVec::from_slice_in(env.params, alloc), consts: OwnedVec::from_slice_in(env.consts, alloc),
            bounds: OwnedVec::from_slice_in(bounds, alloc), self_: env.self_, self_assoc: OwnedVec::from_slice_in(env.self_assoc, alloc),
            ..Self::constant(lib, text, env.module, output, qualifiers, alloc)
        })
    }
}

/// A populated scalar for these expressions came from a separately checked
/// constant body. Its path indices and dependencies belong to that body.
fn checked_default(expr: &str, node: PNode) -> bool {
    let expr = expr.trim();
    if !matches!(node, PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_))
        || matches!(expr, "true" | "false")
        || super::consts::primitive_bits(expr, node).is_some()
    {
        return false;
    }
    let literal = expr.strip_prefix('-').unwrap_or(expr).trim_start();
    !(matches!(node, PNode::Int(_) | PNode::Uint(_))
        && literal.as_bytes().first().is_some_and(u8::is_ascii_digit)
        && literal.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
}

impl FnHead<'_> {
    /// A thunk requires a registered, callable zero-argument function. An
    /// anonymous constant is a value dependency, never such a function.
    /// Non-scalar and parameter-dependent defaults have no lowering representation yet.
    pub(crate) fn param_default(&self, slot: usize) -> Option<blaze_build::ParamDefault> {
        self.default_scalars.as_slice().get(slot).copied().flatten().map(blaze_build::ParamDefault::Scalar)
    }

    /// Canonical lowering signature metadata projected from this function head.
    ///
    /// Every `Adts` / `FrontEnd` projection reads signature flags through this single home so
    /// `EffectLowerFacts`, `Front2Program`, and `LazyProgram` cannot drift on `c_variadic`,
    /// `legacy_const_generics`, or future signature flags.
    pub fn sig_meta(&self) -> blaze_build::FnSigMeta<'_> {
        blaze_build::FnSigMeta {
            fn_mode: self.qualifiers.fn_mode(),
            c_variadic: self.c_variadic.then(|| u32::try_from(self.inputs.len()).unwrap_or(u32::MAX)),
            legacy_const_generics: &self.legacy_const_generics,
        }
    }

    /// Canonical type-checker [`tc::FnSig`] view of this function head, destructuring
    /// [`Self::sig_meta`] exhaustively so no signature flag can be silently dropped.
    pub fn fn_sig<'s>(&'s self, output: PTy, types: tc::PTys<'s>) -> tc::FnSig<'s> {
        let blaze_build::FnSigMeta { fn_mode, c_variadic, legacy_const_generics } = self.sig_meta();
        tc::FnSig {
            fn_mode,
            parent_count: self.parent,
            own_count: self.own,
            declared_count: self.declared,
            self_param: self.self_param,
            header: self.header,
            c_variadic: c_variadic.is_some(),
            legacy_const_generics,
            param_views: &self.param_views,
            inputs: &self.inputs,
            output,
            types,
            using_params: self.authority.using_params(),
            explicit_empty_using: self.authority.explicit_empty_using(),
            return_region: self.return_regions.first().copied(),
            return_regions: &self.return_regions,
            param_regions: &self.param_regions,
        }
    }

    /// The constant evaluator asks this after resolving the callee. The intrinsic table and
    /// lang-item index supply its identity. Its qualifiers and body flag come from the head.
    pub(super) fn const_call<'n>(&self, names: impl NamesSource<'n>, index: &super::index::Index<'n>) -> blaze_consteval::FnKind {
        use blaze_consteval::{Fact, FnKind, Intrinsic};
        if index.lang_name_of(self.lib).is_some_and(super::consts::is_panic_lang) {
            return FnKind::Panic;
        }
        if self.qualifiers.typing().0 & tc::TypeAttrs::INTRINSIC != 0 {
            let Some(name) = super::consts::written_name(names, self.lib) else {
                return FnKind::Missing(Fact::IntrinsicName);
            };
            match Intrinsic::named(name) {
                Ok(intrinsic) => return FnKind::Intrinsic(intrinsic),
                Err(_) if !self.has_body => return FnKind::UnknownIntrinsic,
                // An intrinsic with a Rust definition uses that definition when the
                // evaluator has no built-in implementation of the named intrinsic.
                Err(_) => {}
            }
        }
        if self.qualifiers.is_const() { FnKind::Const } else { FnKind::NotConst }
    }
}

/// A tuple struct's or tuple variant's constructor fn (the Reference, "Struct expressions",
/// "Enumerated types"): its name in the value namespace is a fn from its fields, in order, to
/// the type, generic over the struct's or enum's parameters (`Ok::<T, E>: fn(T) -> Result<T,
/// E>`); its where-clauses are the type's. A unit struct or variant is a constant of the type
/// and a braced one has no value-namespace name: neither has a row.
pub struct CtorSig {
    pub adt: ItemKey,
    pub generics: u32,
    pub inputs: OwnedVec<'static, PTy>,
    pub output: PTy,
}

/// Keep signatures and per-owner cardinality together, even when the ADT
/// arrives after its constructors. Only Store publishes checked signatures.
pub struct Ctors {
    signatures: Rows<ItemKey, CtorSig>,
    counts: Rows<ItemKey, core::cell::Cell<usize>>,
    // Locate the const parameters and fields without scanning the enum for every import.
    tuples: Rows<ItemKey, (LibKey, usize)>,
}

impl Ctors {
    fn clear(&mut self) {
        self.signatures.clear();
        self.counts.clear();
        self.tuples.clear();
    }

    fn publish(&self, key: ItemKey, sig: CtorSig) -> Result<(), RowsError> {
        let owner = sig.adt;
        let count = self.counts.insert_absent(owner, core::cell::Cell::new(0))?
            .ok_or(RowsError::ReentrantInsert)?;
        if self.signatures.insert(key, sig)?.is_none() {
            count.set(count.get() + 1);
        }
        Ok(())
    }

    fn count_for(&self, owner: ItemKey) -> usize {
        self.counts.get(&owner).map_or(0, |count| count.get())
    }

    pub fn get(&self, key: &ItemKey) -> Option<&CtorSig> {
        self.signatures.get(key)
    }

    pub fn contains_key(&self, key: &ItemKey) -> bool {
        self.signatures.contains_key(key)
    }

    pub fn keys(&self) -> impl Iterator<Item = &ItemKey> + '_ {
        self.signatures.keys()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&ItemKey, &CtorSig)> + '_ {
        self.signatures.iter()
    }

    pub fn len(&self) -> usize {
        self.signatures.len()
    }

    pub fn is_empty(&self) -> bool {
        self.signatures.is_empty()
    }
}

impl CtorSig {
    /// Canonical type-checker [`tc::FnSig`] view of this tuple constructor.
    pub fn fn_sig<'s>(&'s self, types: tc::PTys<'s>) -> tc::FnSig<'s> {
        let blaze_build::FnSigMeta { fn_mode, c_variadic, legacy_const_generics } =
            blaze_build::FnSigMeta::default();
        tc::FnSig {
            fn_mode,
            parent_count: 0,
            own_count: self.generics,
            declared_count: self.generics,
            self_param: false,
            header: tc::FnPtrHeader::RUST,
            c_variadic: c_variadic.is_some(),
            legacy_const_generics,
            param_views: &[],
            inputs: &self.inputs,
            output: self.output,
            types,
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
        }
    }
}

/// An impl member fn's visibility as written (the Reference, "Visibility and privacy"), with
/// the module it is relative to left to the reader: the impl's module (its members' frame,
/// `MemberFrame::module`). Kept as written, so the head is a function of the impl's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemberVis {
    /// `pub`: anyone.
    Public,
    /// `pub(crate)`: the modules of the impl's crate.
    Crate,
    /// No visibility written, or `pub(self)`: the impl's module and the modules under it.
    SelfMod,
    /// `pub(super)`: the impl's module's parent and the modules under it.
    Super,
    /// `pub(in crate::a::b)`: the module `depth` normal modules below the crate's root on the
    /// impl's module's own chain (the Reference, "Visibility and privacy": "`pub(in path)`
    /// makes an item visible within the provided path. `path` must be an ancestor module of
    /// the item whose visibility is being declared"; rustc E0742 otherwise). Being an
    /// ancestor, the module is told by its depth alone, no name resolved (tempo
    /// `pub(in crate::follow::driver) fn identity`, depth 2).
    InCrate { depth: u8 },
    /// `pub(in super::super)`: the impl's module's `up`th normal ancestor (`pub(in self)` is
    /// [`MemberVis::SelfMod`], `pub(in super)` [`MemberVis::Super`]).
    Up { up: u8 },
    /// Any other `pub(in path)` (edition 2015's crate-relative `pub(in a::b)`, a path deeper
    /// than [`MOST_VIS_DEPTH`]): not told here. A body outside the impl's crate cannot see it;
    /// one inside is the world's gap naming the fn, never a guess.
    InPath,
}

/// The deepest `pub(in ..)` module a head record tells by depth: the bytes after
/// [`MemberVis::byte`]'s five plain forms (rule 18).
pub const MOST_VIS_DEPTH: u8 = 100;

impl MemberVis {
    /// The written form of a member's visibility, its `pub(in path)` read in `v`, the
    /// member's own lowering: `crate` and then names is [`MemberVis::InCrate`], `self` or
    /// `super`s alone [`MemberVis::Up`]. Read by the path's segment kinds only: the path must
    /// name an ancestor (above), so its names are not resolved (a wrong one is rustc's
    /// E0742, not this reader's to find).
    pub fn of_in(v: &ZirBodyView<'_>, vis: lf::Vis) -> Result<MemberVis, Why> {
        let p = match vis {
            lf::Vis::Pub => return Ok(MemberVis::Public),
            lf::Vis::Crate => return Ok(MemberVis::Crate),
            lf::Vis::Private | lf::Vis::SelfMod => return Ok(MemberVis::SelfMod),
            lf::Vis::Super => return Ok(MemberVis::Super),
            lf::Vis::In(p) => p,
        };
        let path = v.path(p)?;
        if path.absolute {
            return Ok(MemberVis::InPath);
        }
        let segments = v.segments(path)?;
        let Some((&first, rest)) = segments.split_first() else { return Ok(MemberVis::InPath) };
        let kind_of = |n| lf::Segment::decode(n).map(|s| s.kind);
        let (expected, depth) = match kind_of(first)? {
            lf::SegKind::Crate => (lf::SegKind::Ident, rest.len()),
            lf::SegKind::Super => (lf::SegKind::Super, segments.len()),
            lf::SegKind::SelfMod if rest.is_empty() => return Ok(MemberVis::SelfMod),
            lf::SegKind::SelfMod | lf::SegKind::Ident | lf::SegKind::SelfTy
            | lf::SegKind::DollarCrate | lf::SegKind::Anchor => return Ok(MemberVis::InPath),
        };
        for &n in rest {
            if kind_of(n)? != expected {
                return Ok(MemberVis::InPath);
            }
        }
        let Ok(depth) = u8::try_from(depth) else { return Ok(MemberVis::InPath) };
        if depth > MOST_VIS_DEPTH {
            return Ok(MemberVis::InPath);
        }
        Ok(if expected == lf::SegKind::Super {
            if depth == 1 { MemberVis::Super } else { MemberVis::Up { up: depth } }
        } else if depth == 0 {
            MemberVis::Crate
        } else {
            MemberVis::InCrate { depth }
        })
    }

    /// Its byte in a head record (head_record.rs, form 20): the five plain forms `0..=4`, then
    /// [`MemberVis::InCrate`] at `5 + depth`, then [`MemberVis::Up`] at `6 + MOST_VIS_DEPTH +
    /// up` (both at most [`MOST_VIS_DEPTH`], so the byte is at most 207).
    pub fn byte(self) -> u8 {
        match self {
            MemberVis::Public => 0,
            MemberVis::Crate => 1,
            MemberVis::SelfMod => 2,
            MemberVis::Super => 3,
            MemberVis::InPath => 4,
            MemberVis::InCrate { depth } => 5 + depth.min(MOST_VIS_DEPTH),
            MemberVis::Up { up } => 6 + MOST_VIS_DEPTH + up.min(MOST_VIS_DEPTH),
        }
    }

    /// What [`MemberVis::byte`] wrote; `None` for a byte that is no visibility.
    pub fn of_byte(byte: u8) -> Option<MemberVis> {
        const IN_CRATE_LAST: u8 = 5 + MOST_VIS_DEPTH;
        const UP_FIRST: u8 = 6 + MOST_VIS_DEPTH;
        const UP_LAST: u8 = 6 + 2 * MOST_VIS_DEPTH;
        Some(match byte {
            0 => MemberVis::Public,
            1 => MemberVis::Crate,
            2 => MemberVis::SelfMod,
            3 => MemberVis::Super,
            4 => MemberVis::InPath,
            5..=IN_CRATE_LAST => MemberVis::InCrate { depth: byte - 5 },
            UP_FIRST..=UP_LAST => MemberVis::Up { up: byte - UP_FIRST },
            _ => return None,
        })
    }
}

/// An impl's header: its self type, its trait and arguments, its associated types and fns.
pub struct ImplHead {
    pub generics: u32,
    pub self_ty: PTy,
    pub trait_: Option<ItemKey>,
    pub trait_args: tc::ArgsAfterSelf,
    pub assoc: OwnedVec<'static, (Name, PTy)>,
    /// Its fns by name and key. No signature is made with the head: each is its own
    /// [`Want::MemberFn`], made when the fn is used (work at item grain).
    pub fns: OwnedVec<'static, (Name, ItemKey)>,
    /// For each of `fns`, in its order: whether its first parameter is `self`, read from its
    /// text ([`member_fn::takes_self`]): what answering a name needs, without a signature.
    pub fn_self: OwnedVec<'static, bool>,
    /// For each of `fns`, in its order: its visibility as written ([`MemberVis`], read from
    /// its text like `fn_self`): what method lookup asks before it takes an inherent fn
    /// (`World::member_visible`). A trait impl's members are `Public` (they are as visible as
    /// the trait, which lookup reaches only when it is in scope).
    pub fn_vis: OwnedVec<'static, MemberVis>,
    /// An inherent impl's fns and constants that are unstable ([`Unstable`]: their own
    /// `#[unstable]`, or the impl's when they write no stability attribute), by name in
    /// member order; empty for a trait impl (lookup reaches a trait's member through the
    /// trait). What method and path lookup ask before taking an inherent candidate
    /// (`World::member_unstable`).
    pub unstable: OwnedVec<'static, (Name, Unstable)>,
    /// Its associated constants (the Reference, "Associated constants"), each with a row in
    /// `Store::fns` as the checker reads one: no inputs, its type the output, and its body
    /// where its value is written (`has_body`: what the constant evaluator lowers).
    pub consts: OwnedVec<'static, (Name, ItemKey)>,
    /// `impl !Trait for T` is negative (the Reference does not list negative impls: rustc's
    /// `negative_impls`, which core and alloc use); `#[rustc_reservation_impl]` reserves.
    pub polarity: tc::ImplPolarity,
}

/// What [`Store::ensure`] is asked to make.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Want {
    /// An ADT's generic count or a trait's head: what [`Builder`] reads.
    Head(LibKey),
    Adt(LibKey),
    Impl(LibKey),
    Fn(LibKey),
    /// A trait's predicates (supertraits, where clauses) and its fns' signatures: apart from
    /// its head, which they may need (`where Self::Item: Clone`).
    Members(LibKey),
    /// The signature of fn `.1` of impl `.0`: its own want, made after the impl's head and
    /// apart from it ([`member_fn`]), so naming a member never makes a signature.
    MemberFn(LibKey, ItemKey),
}

impl Want {
    /// The library key it is made from: an impl's fn's is its impl's.
    pub fn key(self) -> LibKey {
        match self {
            Want::Head(k) | Want::Adt(k) | Want::Impl(k) | Want::Fn(k) | Want::Members(k) | Want::MemberFn(k, _) => k,
        }
    }
}

/// A disagreement can leave the erased impl usable. A failed table write cannot.
#[derive(Debug)]
enum ContainerError {
    LifetimeCount(blaze_own::blaze_int::Narrowed),
    Disagree { what: &'static str, refusal: RegionsRefusal },
    Rows(RowsError),
}

impl From<&'static str> for ContainerError {
    fn from(what: &'static str) -> Self {
        Self::Disagree { what, refusal: RegionsRefusal::Disagree { what } }
    }
}

impl ContainerError {
    fn retain(self, store: &Store<'_>, key: ItemKey) -> Result<&'static str, FilingFailure> {
        match self {
            Self::Rows(error) => Err(FilingFailure::Rows(error)),
            Self::LifetimeCount(cause) => {
                // Even a scope without filed columns must number its declared names.
                let storage = store.region_gaps.insert(key, RegionGap::LifetimeCount(cause)).err();
                Err(FilingFailure::Detail(FilingCause::LifetimeCount { cause, storage }))
            }
            Self::Disagree { what, refusal } => {
                store.region_gaps.insert(key, RegionGap::Restore(refusal))
                    .map_err(|error| FilingFailure::Detail(FilingCause::GapStorage { refusal, error }))?;
                Ok(what)
            }
        }
    }

    fn fatal(self, store: &Store<'_>, key: ItemKey) -> FilingFailure {
        match self.retain(store, key) {
            Ok(what) => FilingFailure::Shape(what),
            Err(error) => error,
        }
    }
}

/// Why a made head has no regions filed (`Store::region_gaps`, rule 19).
#[derive(Debug)]
pub enum RegionGap {
    /// A region position the producer does not lay, named (types.rs [`RegionRefusal`]), and
    /// the part of the signature it was met in.
    Laid(RegionRefusal, SigPart),
    /// The laid regions the record's form refused ([`super::head_record::FiledRegions::new`]).
    Record(super::head_record::HeadRecordError),
    /// The clauses', fields', header's or captures' columns refused (heads_regions.rs, piece
    /// L1b), by the language's error or a construct by name.
    Clauses(RegionsRefusal),
    /// A restored container's regions disagree with its header.
    Restore(RegionsRefusal),
    /// The declared lifetime count does not fit the container group.
    LifetimeCount(blaze_own::blaze_int::Narrowed),
    /// The trait's clause count does not fit the stored column.
    ClauseCount(blaze_own::blaze_int::Narrowed),
    /// An associated type of a trait restored from a frozen head record whose regions could
    /// not be laid here ([`Store::ensure_assoc_regions`]): the step's error.
    Assoc(AssocRegionsFailed),
}

/// Why a restored trait's associated type has no regions ([`Store::ensure_assoc_regions`]):
/// only a completed refusal may mark the type's regions unlaid.
#[derive(Debug)]
pub enum AssocRegionsFailed {
    /// The trait's or the member's text did not lower, the trait's members did not list, or a
    /// head a bound needs was not made.
    Head(HeadError),
    /// A written part (a generic, a bound, the marks, an interned type) did not build.
    Built(Why),
    /// The member's marks were not read.
    Marks(super::item_site::MarksLost),
    /// The member's key could not be made.
    Key(KeyClash),
    /// The trait's or the member's lifetime scope refused.
    Scope(RegionsRefusal),
    /// Still asking for heads after 16 rounds (rule 18).
    Rounds,
    /// Refused with its trait's failure, which is filed under the associated type `first`.
    Trait { first: ItemKey },
}

impl AssocRegionsFailed {
    /// A failed read or publication leaves the associated type unfiled for retry.
    fn into_refusal(self, owner: LibKey) -> Result<Self, HeadError> {
        let error = match &self {
            Self::Head(error) => super::consts::head_infra_error(error),
            Self::Built(why) => super::consts::why_infra_head_error(why, owner),
            Self::Key(clash) if matches!(&clash.cause, super::keys::KeyFailure::Rows(_)) => Some(HeadError::key(clash.clone())),
            Self::Key(_) | Self::Marks(_) | Self::Scope(_) | Self::Rounds | Self::Trait { .. } => None,
        };
        match error {
            Some(error) => Err(error),
            None => Ok(self),
        }
    }
}

/// Building the written types may need another head. A refusal to lay their
/// regions is a soft gap filed with the member, distinct from that hard error.
type AssocLayout = Result<super::head_record::FiledRegions, RegionGap>;

fn identity_regions(count: u32, alloc: Alloc<'static>) -> OwnedVec<'static, Region> {
    let mut ident = OwnedVec::with_capacity_in(usize::try_from(count).unwrap_or(4096).min(4096), alloc);
    ident.extend((0..count).map(Region::Param));
    ident
}

fn assoc_layout<'n, S: NamesSource<'n>>(
    b: &Builder<'_, Maps, S>, tys: &mut PortableTys<'static>, env: &Env<'_>,
    v: &ZirBodyView<'_>, alias: PTy, preds: &Preds,
) -> Result<AssocLayout, Why> {
    let alloc = tys.alloc();
    let laid = lay_listed(b, tys, env, v, (preds, &[]), SelfGiven::NONE, Captures::NONE, alloc)?;
    let arity = HeadsArity { heads: b.heads, opaques: &[], names: b.resolver.names };
    let count = preds.scope.params();
    let ident = identity_regions(count, alloc);
    let made = [(alias, ident.as_slice())];
    let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope: &preds.scope, made: &made, alloc };
    let head = hreg::clause_regions(&cx, tys, preds, count, None).map_err(RegionGap::Clauses);
    Ok(head.and_then(|h| super::head_record::FiledRegions::new(h, &arity, tys.view(), alloc).map_err(RegionGap::Record)))
}

impl RegionGap {
    /// The making store's detail of the gap (rule 19), for a note: what was compared and where.
    /// A path written with another lifetime count (E0107) names the path, the count it declares
    /// and the count written; any other gap its refusal as made. `text` is the item's text its
    /// ranges are relative to (rule 71: the positions are printed only here). The cross-store
    /// answer stays the kind ([`super::head_record::Unlaid`]): this detail lives in the
    /// making store's [`Store::region_gaps`] only.
    pub fn say(&self, text: &str, out: &mut dyn core::fmt::Write) -> core::fmt::Result {
        let at_text = |at: Range| text.get(usize::try_from(at.start).ok()?..usize::try_from(at.end).ok()?);
        let compared = |out: &mut dyn core::fmt::Write, at: Range, want: u32, got: u32| match at_text(at) {
            Some(path) => write!(out, "`{path}` declares {want} lifetime parameter(s) and is written with {got} (E0107)"),
            None => write!(out, "the path at {}..{} of the item's text declares {want} lifetime parameter(s) and is written with {got} (E0107)", at.start, at.end),
        };
        match self {
            RegionGap::Laid(RegionRefusal::LifetimeArgs { at, want, got }, _) => compared(out, *at, *want, *got),
            RegionGap::Clauses(RegionsRefusal::LifetimeArgs { at, want, got }) => compared(out, *at, *want, *got),
            // The cause in Rust's words, in which part, and the text it is at (rule 19).
            RegionGap::Laid(RegionRefusal::NotLaid { why, at }, part) => match at_text(*at).filter(|t| !t.is_empty()) {
                Some(t) => write!(out, "{}, in {part}: `{t}`", why.text()),
                None => write!(out, "{}, in {part}", why.text()),
            },
            RegionGap::Laid(r, part) => write!(out, "{r}, in {part}"),
            RegionGap::Restore(why) => write!(out, "{why}"),
            RegionGap::LifetimeCount(why) => write!(out, "container lifetime count: {why}"),
            RegionGap::ClauseCount(why) => write!(out, "trait clause count: {why}"),
            other => write!(out, "{other:?}"),
        }
    }

    /// The gap of `why`, a refusal of the signature laid in `sink`: placed in the part the
    /// sink met its first refusal in when `why` is that one; an elided output lifetime the
    /// signature's own rule refused is the output's; any other check across the parts is the
    /// signature's as a whole.
    fn placed(sink: &RegionSink<'_>, why: RegionRefusal) -> RegionGap {
        let part = if sink.refused() == Some(why) {
            sink.refused_part()
        } else if matches!(why, RegionRefusal::NotLaid { why: NotLaidWhy::ElidedOutput | NotLaidWhy::OpaqueElided, .. }) {
            SigPart::Output
        } else {
            SigPart::Whole
        };
        RegionGap::Laid(why, part)
    }
}

/// A trait's or impl's lifetimes as its members' fns number them: the container group of
/// `regions::Numbering`, `Param(0..count)`. A trait's are its declared lifetimes; an impl's
/// are its declared ones, then one per lifetime its header elides (`impl Tr for &u8`, `impl
/// S<'_>`), in the self type's slot order. `self_regions` is the self type's column's slots
/// in those params (an impl's; a trait's `Self` is a type parameter and has none).
#[derive(Debug)]
pub struct ContainerRegions {
    pub names: OwnedVec<'static, Name>,
    pub count: u32,
    pub self_regions: Option<OwnedVec<'static, Region>>,
    /// The binder nodes of the self type (what a `self` input shifts the inputs after it by).
    pub self_binders: u32,
    /// A trait impl's trait reference's column in the same params (its trait's lifetimes as
    /// the header writes them first: what a member's `Self::Name` reads, types.rs
    /// `projection_slots`); `None` for a trait, an inherent impl, or before the header's
    /// regions are laid.
    pub trait_regions: Option<OwnedVec<'static, Region>>,
    /// Non-higher-ranked trait bounds on the container's own type parameters (`Param(p): Trait<..>`),
    /// extracted from the container's filed clause columns (numbered in `Param(0..count)`).
    pub param_bounds: OwnedVec<'static, ContainerParamBound>,
}

/// Read a non-higher-ranked trait clause on a bare type parameter.
fn param_trait<'t, A: core::alloc::Allocator>(
    tys: tc::PTys<'t>, c: &tc::region_facts::ClauseRegions<A>,
) -> Option<(u32, ItemKey, &'t [PTy])> {
    if c.binders != 0 {
        return None;
    }
    let PNode::ExTrait(trait_, args) = tys.node(c.col.ty()).ok()? else { return None };
    let list = tys.list(args).ok()?;
    let PNode::Param(param) = tys.node(*list.first()?).ok()? else { return None };
    Some((param, trait_, list))
}

fn extract_container_param_bounds<A: core::alloc::Allocator>(
    tys: tc::PTys<'_>,
    clauses: &[tc::region_facts::ClauseRegions<A>],
    alloc: Alloc<'static>,
) -> OwnedVec<'static, ContainerParamBound> {
    let mut out = OwnedVec::new_in(alloc);
    for c in clauses {
        if let Some((param, trait_, _)) = param_trait(tys, c) {
            out.push_in(ContainerParamBound { param, trait_, regions: OwnedVec::from_slice_in(c.col.as_slice(), alloc) });
        }
    }
    out
}

// Keep only boundaries in the work list. The output owns the flat column, with
// the trait's own lifetimes before args[0] and argument i in args[i]..args[i+1].
struct ElaboratedBoundWorkItem {
    row: usize,
    args: Guarded<'static, CapVec<usize>>,
}

fn map_bound_regions(
    source: &[Region], own: &[Region], flat: &mut OwnedVec<'static, Region>,
) -> Option<()> {
    for &r in source {
        flat.push_in(match r {
            Region::Static => Region::Static,
            Region::Param(i) => *own.get(usize::try_from(i).ok()?)?,
            Region::Late { .. } => return None,
        });
    }
    Some(())
}

fn has_unbound_clause(filed: &super::head_record::FiledRegions) -> bool {
    filed.regions().clauses.iter().any(|sc| sc.binders == 0)
}

/// Push direct and transitive supertrait bounds, substituting lifetime and type
/// arguments from each filed clause column in the same order as the slot walk.
pub(super) fn extract_elaborated_param_bounds<A: core::alloc::Allocator>(
    tys: tc::PTys<'_>,
    regions_store: &super::head_record::RegionTable,
    arity: &dyn tc::regions::Arity,
    clauses: &[tc::region_facts::ClauseRegions<A>],
    out: &mut OwnedVec<'static, ContainerParamBound>,
    alloc: Alloc<'static>,
) {
    with alloc = alloc {
        let mut work = guard(CapVec::new(), alloc);
        let mut expandable = guard(Map::new(), alloc);
        'direct: for c in clauses {
            let Some((param, trait_, list)) = param_trait(tys, c) else { continue };
            let col = c.col.as_slice();
            let row = out.len();
            out.push_in(ContainerParamBound { param, trait_, regions: OwnedVec::from_slice_in(col, alloc) });

            let Some(filed) = regions_store.made(trait_) else { continue };
            if !*expandable.0.entry(trait_).or_insert_with(|| has_unbound_clause(filed)) {
                continue;
            }
            let tc::regions::Count::Known(n) = arity.trait_lifetimes(trait_) else { continue };
            let Ok(mut off) = usize::try_from(n) else { continue };
            let mut args = guard(CapVec::with_capacity(list.len() + 1), alloc);
            args.0.push(off);
            for &a in list {
                let Ok(n) = tc::regions::slots(tys, a, arity, alloc) else { continue 'direct };
                let Some(end) = usize::try_from(n).ok().and_then(|len| off.checked_add(len)) else { continue 'direct };
                off = end;
                args.0.push(off);
            }
            if off == col.len() {
                work.0.push(ElaboratedBoundWorkItem { row, args });
            }
        }
        if work.0.is_empty() {
            return;
        }
        // Intern exact region prefixes so deduplication never scans the growing output.
        let mut prefixes = guard(Map::<(usize, Region), usize>::new(), alloc);
        let mut seen = guard(blaze_hash::cap::Set::new(), alloc);
        let mut fresh = |param: u32, trait_: ItemKey, regions: &[Region]| {
            with alloc = alloc {
                let mut id = 0;
                for &r in regions {
                    let next = prefixes.0.len() + 1;
                    id = *prefixes.0.entry((id, r)).or_insert(next);
                }
                seen.0.insert((param, trait_, id))
            }
        };
        for e in out.iter() {
            fresh(e.param, e.trait_, &e.regions);
        }
        for _ in 0..64 {
            let Some(item) = work.0.pop() else { break };
            let Some(entry) = out.as_slice().get(item.row) else { continue };
            let param = entry.param;
            let Some(filed) = regions_store.made(entry.trait_) else { continue };
            let tr_arity = filed.arity();
            'supertrait: for sc in filed.regions().clauses.iter() {
                let Some((0, sup, list)) = param_trait(tys, sc) else { continue };
                let tc::regions::Count::Known(n) = tr_arity.trait_lifetimes(sup) else { continue };
                let Ok(mut off) = usize::try_from(n) else { continue };
                let col = sc.col.as_slice();
                let Some(head) = col.get(..off) else { continue };
                let Some(parent) = out.as_slice().get(item.row).map(|e| &e.regions) else { continue };
                let Some(own) = item.args.0.first().and_then(|&end| parent.as_slice().get(..end)) else { continue };
                let mut flat = OwnedVec::with_capacity_in(col.len(), alloc);
                if map_bound_regions(head, own, &mut flat).is_none() {
                    continue;
                }
                let mut args = guard(CapVec::with_capacity(list.len() + 1), alloc);
                args.0.push(flat.len());
                for &arg in list {
                    let mut valid = true;
                    let walk = tc::regions::each_slot_node(tys, arg, tr_arity, alloc, &mut |_, node, count| {
                        if let PNode::Param(p) = node {
                            let Some(&[start, end, ..]) = usize::try_from(p).ok().and_then(|i| item.args.0.get(i..)) else {
                                valid = false;
                                return Ok(());
                            };
                            if let Some(run) = parent.as_slice().get(start..end) {
                                flat.extend_from_slice_in(run);
                            } else {
                                valid = false;
                            }
                        } else {
                            let Some(end) = usize::try_from(count).ok().and_then(|n| off.checked_add(n)) else {
                                valid = false;
                                return Ok(());
                            };
                            valid &= col.get(off..end).and_then(|rs| map_bound_regions(rs, own, &mut flat)).is_some();
                            off = end;
                        }
                        Ok(())
                    });
                    if walk.is_err() || !valid {
                        continue 'supertrait;
                    }
                    args.0.push(flat.len());
                }
                if off == col.len() && fresh(param, sup, &flat) {
                    work.0.push(ElaboratedBoundWorkItem { row: out.len(), args });
                    out.push_in(ContainerParamBound { param, trait_: sup, regions: flat });
                }
            }
        }
    }
}

impl ContainerRegions {
    /// The declared lifetimes of the header `v` (its GENERICS rows), in declaration order.
    pub fn of_header(v: &ZirBodyView<'_>, self_regions: Option<OwnedVec<'static, Region>>, alloc: Alloc<'static>) -> Result<ContainerRegions, Why> {
        let mut names = OwnedVec::new_in(alloc);
        lifetime_names(v, &mut names)?;
        let count = head_offset(0, names.len())?;
        Ok(ContainerRegions { names, count, self_regions, self_binders: 0, trait_regions: None, param_bounds: OwnedVec::new_in(alloc) })
    }

    /// What a member walk in `env` is given ([`SelfGiven`]): in an impl's member, `Self`'s
    /// regions, the trait column, and the container's parameter bounds; in a trait's member,
    /// the container's parameter bounds; elsewhere nothing.
    pub fn given<'c>(this: Option<&'c ContainerRegions>, env: &Env<'_>) -> SelfGiven<'c> {
        let Some(c) = this else { return SelfGiven::NONE };
        match env.self_ {
            SelfTy::Ty(..) => SelfGiven {
                self_: c.self_regions.as_deref().map(CapVec::as_slice),
                impl_trait: c.trait_regions.as_deref().map(CapVec::as_slice),
                param_bounds: &c.param_bounds,
            },
            SelfTy::Trait(_) | SelfTy::None => SelfGiven { param_bounds: &c.param_bounds, ..SelfGiven::NONE },
        }
    }

    /// The container param a lifetime written by name is, if the container declares it.
    pub fn named(&self, n: Name) -> Option<Region> {
        (0..self.count).zip(self.names.iter()).find_map(|(i, &name)| (name == n).then_some(Region::Param(i)))
    }
}

/// An impl's container group from its self type's slots (the one fragment `sink` holds): its
/// declared lifetimes, then one fresh parameter per elided lifetime of the self type in slot
/// order (the Reference, "Lifetime elision", "Impl headers"); a trait object's default at
/// the self type's root is `'static`. A fn pointer's or trait object's bound variable in the
/// self type is not laid yet (refused by name).
fn impl_container(v: &ZirBodyView<'_>, sink: &RegionSink<'_>, alloc: Alloc<'static>) -> Result<Result<ContainerRegions, RegionRefusal>, Why> {
    if let Some(why) = sink.refused() {
        return Ok(Err(why));
    }
    let mut c = ContainerRegions::of_header(v, None, alloc)?;
    let Some(&f) = sink.frags().last() else {
        return Ok(Err(RegionRefusal::not_laid(NotLaidWhy::Stack, Range::new(0, 0))));
    };
    let mut elided = guard(Map::<u32, u32>::new(), alloc);
    let mut regions = OwnedVec::with_capacity_in(sink.slots_of(f).len(), alloc);
    let declared = c.count;
    for s in sink.slots_of(f) {
        let r = match s.kind {
            SlotKind::Static | SlotKind::ObjectDefault(_) => Region::Static,
            SlotKind::Named(n, at) => match c.named(n) {
                Some(r) => r,
                None => return Ok(Err(RegionRefusal::Undeclared { at })),
            },
            SlotKind::Elided(id) => with alloc = alloc {
                let next = head_offset(0, elided.0.len())?;
                Region::Param(declared.checked_add(*elided.0.entry(id).or_insert(next)).ok_or(Why::Unsupported("too many impl lifetimes", Range::new(0, 0)))?)
            },
            SlotKind::Given(r) => r,
            SlotKind::Late { binder, var } => Region::Late { binder, var },
            SlotKind::Bound(_) => {
                return Ok(Err(RegionRefusal::not_laid(NotLaidWhy::BoundVariable, Range::new(0, 0))));
            }
        };
        regions.push_in(r);
    }
    c.count = head_offset(declared, elided.0.len())?;
    c.self_regions = Some(regions);
    c.self_binders = f.binders;
    Ok(Ok(c))
}

/// D148's join: the written types `types` (of the view `v`) walked again by `b` in `env`, each
/// with a sink of its own given `Self`'s regions and the impl's trait column (`given`) and the
/// item's opaques' captures, for the clause, field and header producers (heads_regions.rs
/// [`Laid`]). A need is passed up; any other error of the walk (which the head's own walk of
/// the same type did not meet) is that type's refusal, read by name only if a producer reads
/// the type.
#[expect(clippy::too_many_arguments, reason = "the walk's builder, env and view, and what each sink is given")]
fn lay_written<'n, H: Heads, S: NamesSource<'n>>(
    b: &Builder<'_, H, S>,
    tys: &mut PortableTys<'_>,
    env: &Env<'_>,
    v: &ZirBodyView<'_>,
    types: &[lf::TypeId],
    given: SelfGiven<'_>,
    opaques: Captures<'_>,
    alloc: Alloc<'static>,
) -> Result<Laid, Why> {
    let mut laid = Laid::new_in(alloc);
    for &t in types {
        if laid.has(t) {
            continue;
        }
        let mut sink = RegionSink::new_in(alloc);
        sink.set_given(given);
        sink.set_opaques(opaques);
        match b.ty_regions(tys, env, v, t, &mut sink) {
            // A type whose slots pass the table's u32 count is that type's refusal, not the
            // head's (its walk refused nothing).
            Ok(made) => {
                if laid.add(t, made, &sink).is_err() {
                    laid.refuse(t, RegionRefusal::not_laid(NotLaidWhy::TooMany, Range::new(0, 0)));
                }
            }
            Err(why) if propagate_before_gap(&why) => return Err(why),
            Err(_) => laid.refuse(t, RegionRefusal::not_laid(NotLaidWhy::Resolve, Range::new(0, 0))),
        }
    }
    Ok(laid)
}

/// A type alias's type `t` (of its view `v`) laid over the alias's own lifetimes (D148,
/// [`Heads::alias_slots`]): each slot in `each_slot_node`'s order, a name the alias declares
/// its index among them. `None` (the regions of a use refused by name, never guessed) where
/// the walk refused them, or a slot is one no alias's type may hold: an elided lifetime
/// ("Lifetime elision" gives a type alias's type no rule; rustc's E0106), a trait object's
/// default left to its context, or a name the alias does not declare (E0261). A need is
/// passed up; any other error of this second walk is the alias's regions', never its head's
/// (the head's own walk of the same type met none).
fn alias_slots<'n, H: Heads, S: NamesSource<'n>>(b: &Builder<'_, H, S>, tys: &mut PortableTys<'_>, env: &Env<'_>, v: &ZirBodyView<'_>, t: lf::TypeId, alloc: Alloc<'static>) -> Result<Option<AliasRegions>, Why> {
    let mut sink = RegionSink::new_in(alloc);
    match b.ty_regions(tys, env, v, t, &mut sink) {
        Ok(_) => {}
        Err(why) if propagate_before_gap(&why) => return Err(why),
        Err(_) => return Ok(None),
    }
    let ([f], None) = (sink.frags(), sink.refused()) else { return Ok(None) };
    let mut names = OwnedVec::new_in(alloc);
    lifetime_names(v, &mut names)?;
    let Ok(lifetimes) = u32::try_from(names.len()) else { return Ok(None) };
    let mut indices = guard(Map::new(), alloc);
    with alloc = alloc {
        for (i, &name) in (0..lifetimes).zip(names.iter()) {
            indices.0.entry(name).or_insert(i);
        }
    }
    let laid = sink.slots_of(*f);
    let mut slots = OwnedVec::with_capacity_in(laid.len(), alloc);
    for s in laid {
        slots.push_in(match s.kind {
            SlotKind::Static => AliasSlot::Static,
            SlotKind::Late { binder, var } => AliasSlot::Late { binder, var },
            SlotKind::ObjectDefault(_) => AliasSlot::ObjectDefault,
            SlotKind::Named(n, _) => match indices.0.get(&n) {
                Some(&i) => AliasSlot::Lifetime(i),
                None => return Ok(None),
            },
            SlotKind::Elided(_) | SlotKind::Bound(_) | SlotKind::Given(_) => return Ok(None),
        });
    }
    Ok(Some(AliasRegions { lifetimes, slots }))
}

/// An opaque type's regions (D148): `me` its type in the fn's head, `count` the fn's lifetimes
/// (its clause columns are in the fn's numbering), `captured` its captured lifetimes as the fn's
/// signature column lays them ([`Captures`]: `Param(0..count)` under the every-lifetime rule,
/// the listed ones under `use<..>` or a pre-2024 RPIT's named rule), `rule` and `elided` the
/// rule and the output rule's `'_` they were taken by. heads_regions.rs `captures` must say the
/// same where they meet; its own clauses are its bounds with it as `Self` (`op`), read in the
/// view `v` they are written in.
#[expect(clippy::too_many_arguments, reason = "the opaque's parts and the walk that reads its bounds")]
fn opaque_filed<'n, H: Heads, S: NamesSource<'n>>(
    b: &Builder<'_, H, S>,
    tys: &mut PortableTys<'_>,
    heads: &H,
    env: &Env<'_>,
    v: &ZirBodyView<'_>,
    (op, me): (&Preds, PTy),
    (count, captured, captures, written): (u32, &[Region], Captures<'_>, Option<(lf::TypeId, hreg::Capture, Option<Region>)>),
    (self_regions, scope): (SelfGiven<'_>, &Scope),
    alloc: Alloc<'static>,
) -> Result<Result<super::head_record::FiledRegions, RegionGap>, Why> {
    let laid = lay_listed(b, tys, env, v, (op, &[]), self_regions, captures, alloc)?;
    let arity = HeadsArity { heads, opaques: captures.counts, names: b.resolver.names };
    let made = [(me, captured)];
    let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope, made: &made, alloc };
    // A written opaque must agree with its capture rule. An async future
    // captures all lifetimes and has no written bound to check.
    if let Some((bounds, rule, elided)) = written {
        let mut by_rule = OwnedVec::new_in(alloc);
        if let Err(why) = hreg::captures(v, scope, alloc, Some(bounds), rule, count, elided, &mut by_rule) {
            return Ok(Err(RegionGap::Clauses(why)));
        }
        if by_rule.as_slice() != captured {
            return Ok(Err(RegionGap::Clauses(RegionsRefusal::Disagree { what: "an opaque type's captured lifetimes" })));
        }
    }
    let head = match hreg::opaque_regions(&cx, tys, op, count, captured) {
        Ok(h) => h,
        Err(why) => return Ok(Err(RegionGap::Clauses(why))),
    };
    let view = tys.view();
    Ok(super::head_record::FiledRegions::new(head, &arity, view, alloc).map_err(RegionGap::Record))
}

/// The written types of `more` and `preds`, for [`lay_written`], and why the listing stopped
/// short when a bound's path could not be read (a regions refusal, never the head's: the
/// head's own walk read the same bound).
fn written_of(v: &ZirBodyView<'_>, preds: &Preds, more: &[lf::TypeId], alloc: Alloc<'static>) -> (OwnedVec<'static, lf::TypeId>, Option<RegionsRefusal>) {
    let mut out = OwnedVec::new_in(alloc);
    with alloc = alloc {
        let mut seen = guard(blaze_hash::cap::Set::new(), alloc);
        for &t in more {
            if seen.0.insert(t) {
                out.push_in(t);
            }
        }
    }
    let unlisted = hreg::written_types(v, preds, &mut out).err();
    (out, unlisted)
}

/// Pre-lays non-higher-ranked `Param(p): Trait<...>` clauses of `preds` and merges them with
/// `given.param_bounds` so sibling clauses and fields in the same item (e.g.
/// `where M: MakeOutput<Writer<'writer>, Out>, M::Visitor: VisitFmt`) can read the bound's
/// trait lifetimes and type-argument regions via `SelfGiven::param_bounds`.
#[expect(clippy::too_many_arguments, reason = "lay_written's arguments plus scope and preds for pre-laying own param bounds")]
fn with_own_param_bounds<'n, H: Heads, S: NamesSource<'n>>(
    b: &Builder<'_, H, S>,
    tys: &mut PortableTys<'_>,
    regions_store: &super::head_record::RegionTable,
    arity: &dyn tc::regions::Arity,
    env: &Env<'_>,
    v: &ZirBodyView<'_>,
    preds: &Preds,
    scope: &Scope,
    given: SelfGiven<'_>,
    opaques: Captures<'_>,
    alloc: Alloc<'static>,
) -> Result<OwnedVec<'static, ContainerParamBound>, Why> {
    let mut merged: OwnedVec<'static, ContainerParamBound> = OwnedVec::with_capacity_in(given.param_bounds.len(), alloc);
    for pb in given.param_bounds {
        merged.push_in(ContainerParamBound { param: pb.param, trait_: pb.trait_, regions: OwnedVec::from_slice_in(&pb.regions, alloc) });
    }
    let has_own_param_bound = preds.clauses.iter().zip(preds.sources.iter()).any(|(&c, &src)| {
        matches!(src, hreg::Src::Trait { binders, .. } if binders == hreg::Binders::NONE)
            && matches!(c, PClause::Trait { args, .. } if tys.view().list(args).ok().and_then(|l| l.first()).is_some_and(|&f| matches!(tys.view().node(f), Ok(PNode::Param(_)))))
    });
    if !has_own_param_bound {
        return Ok(merged);
    }
    let mut ptypes: OwnedVec<'static, lf::TypeId> = OwnedVec::new_in(alloc);
    hreg::param_bound_types(v, tys.view(), preds, &mut ptypes).map_err(Why::Regions)?;
    let laid = lay_written(b, tys, env, v, &ptypes, given, opaques, alloc)?;
    let cx = hreg::Cx { v, facts: arity, supers: None, written: &laid, scope, made: &[], alloc };
    let mut cols: OwnedVec<'static, tc::region_facts::ClauseRegions<Alloc<'static>>> = OwnedVec::new_in(alloc);
    hreg::param_bound_clauses(&cx, tys, preds, &mut cols);
    extract_elaborated_param_bounds(tys.view(), regions_store, arity, &cols, &mut merged, alloc);
    Ok(merged)
}

/// [`written_of`] then [`lay_written`]: each type listed is laid, and a type the listing
/// stopped before is refused with its reason when a producer reads it (the regions refused,
/// the head made).
#[expect(clippy::too_many_arguments, reason = "lay_written's, and what is listed")]
fn lay_listed<'n, H: Heads, S: NamesSource<'n>>(
    b: &Builder<'_, H, S>,
    tys: &mut PortableTys<'_>,
    env: &Env<'_>,
    v: &ZirBodyView<'_>,
    (preds, more): (&Preds, &[lf::TypeId]),
    given: SelfGiven<'_>,
    opaques: Captures<'_>,
    alloc: Alloc<'static>,
) -> Result<Laid, Why> {
    let (types, unlisted) = written_of(v, preds, more, alloc);
    let mut laid = lay_written(b, tys, env, v, &types, given, opaques, alloc)?;
    if let Some(why) = unlisted {
        laid.unlisted(why);
    }
    Ok(laid)
}

/// No row means the trait's own columns were unavailable. A failed derivation
/// from valid columns belongs to the members and carries its original refusal.
fn trait_columns<'a>(
    rows: &'a Rows<ItemKey, HeadRegions<Alloc<'static>>>,
    refusals: &Rows<ItemKey, RegionsRefusal>,
    key: ItemKey,
) -> Result<Option<&'a HeadRegions<Alloc<'static>>>, RegionsRefusal> {
    match refusals.get(&key) {
        Some(why) => Err(*why),
        None => Ok(rows.get(&key)),
    }
}

/// An associated constant's type and its regions (D148), from one walk of its written type
/// `t`: laid as a fn's with no inputs, over `FnPtr((), T)` ([`fn_regions`] with
/// `FnSig::item_fn` false, so an elided lifetime is `'static`, "Static lifetime elision"),
/// numbered in its container's group (`container`, or the container whose group is not filed),
/// its clauses (all inherited: a constant has no generics of its own) given their container's
/// columns as filed (`container_heads`, heads_regions.rs `fill_clauses`). The head record's Fn
/// form carries a constant's regions as it carries a fn's; without this producer every
/// associated constant's record had none (head_tests.rs
/// `a_frozen_head_carries_the_store_s_side_tables`). A refusal of the regions is the gap
/// returned beside the type, never the head's.
#[expect(clippy::too_many_arguments, reason = "the constant's parts and its container's")]
fn const_regions<'n, H: Heads, S: NamesSource<'n>>(
    b: &Builder<'_, H, S>,
    tys: &mut PortableTys<'_>,
    env: &Env<'_>,
    v: &ZirBodyView<'_>,
    t: lf::TypeId,
    (container, scope, counts): (Result<&ContainerRegions, ItemKey>, &Scope, Option<&dyn tc::regions::Arity>),
    (preds, container_heads): (&Preds, Result<Option<&HeadRegions<Alloc<'static>>>, RegionsRefusal>),
    alloc: Alloc<'static>,
) -> Result<(PTy, Result<super::head_record::FiledRegions, RegionGap>), Why> {
    let whole = v.site(v.type_range(t)?)?;
    let mut sink = RegionSink::new_in(alloc);
    let container = match container {
        Ok(c) => Some(c),
        Err(c) => {
            sink.refuse(RegionRefusal::NoContainer { container: c });
            None
        }
    };
    // `Self`'s regions are its self type's and `Self::Name`'s trait lifetimes the impl's trait
    // column, as a member fn's walk is given them (`impl<'de> Tr<'de> for X { const C:
    // Self::Value = ..; }`).
    let given = ContainerRegions::given(container, env);
    sink.set_given(given);
    // A constant's type is its signature's output (`FnPtr(() -> T)` below).
    sink.set_part(SigPart::Output);
    let output = b.ty_regions(tys, env, v, t, &mut sink)?;
    sink.set_part(SigPart::Whole);
    if let Some(c) = container {
        if c.count != scope.params() {
            sink.refuse(RegionRefusal::not_laid(NotLaidWhy::ContainerDisagree, whole));
        }
    }
    let numbering = Numbering { container: container.map_or(0, |c| c.count), own: 0, elided: 0 };
    let elided = guard(Map::new(), alloc);
    let sig = FnSig { numbering, own: &[], elided: &elided.0, container, inputs_laid: 0, receiver: false, item_fn: false, is_async: false, whole };
    let io = intern_list(tys, &[output])?;
    let sig_ty = intern(tys, PNode::FnPtr(io, tc::FnPtrHeader::RUST))?;
    let filed = match fn_regions(v, &sink, &sig, alloc)? {
        Err(why) => Err(RegionGap::placed(&sink, why)),
        Ok((_, _, Some(_))) => Err(RegionGap::Laid(RegionRefusal::not_laid(NotLaidWhy::OutOfStep, whole), SigPart::Output)),
        Ok((params, sig_slots, None)) => {
            let arity = MemberArity { container: counts, heads: HeadsArity { heads: b.heads, opaques: &[], names: b.resolver.names } };
            match RegionCol::lay(&tys.view(), sig_ty, &arity, &sig_slots.0, alloc) {
                Err(e) => Err(RegionGap::Laid(RegionRefusal::Regions(e), SigPart::Output)),
                Ok(sig_col) => {
                    let mut hr = HeadRegions::new_in(params, alloc);
                    hr.sig = Some(sig_col);
                    let laid = lay_listed(b, tys, env, v, (preds, &[]), given, Captures::NONE, alloc)?;
                    let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope, made: &[], alloc };
                    match container_heads.and_then(|columns| hreg::fill_clauses(&cx, tys, preds, columns, &mut hr)) {
                        Ok(()) => super::head_record::FiledRegions::new(hr, &arity, tys.view(), alloc).map_err(RegionGap::Record),
                        Err(why) => Err(RegionGap::Clauses(why)),
                    }
                }
            }
        }
    };
    Ok((output, filed))
}

/// The one region counter's facts for a member of a container whose regions are filed (D148):
/// every DECLARED count (an ADT's, a trait's, an associated type's) from the names (D155,
/// [`HeadsArity`]: its crate's items record, the same in every store); an opaque's captures
/// as the container's own record counted them (`FiledRegions::arity`) first, then as the
/// heads filed them. Before D155 the declared counts were asked of the container's record,
/// then of the heads this store had made, and a store that filed an item from its record
/// counted what a lowering store did not (the derive's `fn clone(&self) -> Self` refused
/// `Counts` in a fresh store; `a_seeded_freeze_lowers_each_item_once`,
/// `a_member_counts_a_restored_trait_s_lifetimes`).
struct MemberArity<'h, H: Heads + ?Sized, S> {
    container: Option<&'h dyn tc::regions::Arity>,
    heads: HeadsArity<'h, H, S>,
}

impl<'n, H: Heads + ?Sized, S: NamesSource<'n>> tc::regions::Arity for MemberArity<'_, H, S> {
    fn adt_lifetimes(&self, adt: ItemKey) -> tc::regions::Count {
        tc::regions::Arity::adt_lifetimes(&self.heads, adt)
    }
    fn opaque_captures(&self, opaque: ItemKey) -> tc::regions::Count {
        if let Some(c) = self.container {
            if let tc::regions::Count::Known(n) = c.opaque_captures(opaque) {
                return tc::regions::Count::Known(n);
            }
        }
        tc::regions::Arity::opaque_captures(&self.heads, opaque)
    }
    fn alias_lifetimes(&self, trait_: ItemKey, name: Name) -> tc::regions::Count {
        tc::regions::Arity::alias_lifetimes(&self.heads, trait_, name)
    }
    fn trait_lifetimes(&self, trait_: ItemKey) -> tc::regions::Count {
        tc::regions::Arity::trait_lifetimes(&self.heads, trait_)
    }
}

impl<'n, H: Heads + ?Sized, S: NamesSource<'n>> hreg::SuperSlots for MemberArity<'_, H, S> {
    fn resolve(
        &self,
        sub: ItemKey,
        sup: ItemKey,
        sub_slots: &[Region],
        out: &mut OwnedVec<'static, Region>,
    ) -> bool {
        hreg::SuperSlots::resolve(&self.heads, sub, sup, sub_slots, out)
    }
}

/// What a head's regions are filed as: made, or its gap.
fn file_regions(store: &Store<'_>, key: ItemKey, filed: Result<super::head_record::FiledRegions, RegionGap>) -> Result<(), RowsError> {
    match filed {
        Ok(f) => {
            store.regions.file(key, f)?;
            store.region_gaps.remove(&key);
        }
        // A soft refusal: the head is filed whole, its regions refused by the gap's kind, by
        // name (not `HeadRefused`: the head is not), the same answer its record carries to
        // another store (tables/head.rs form 11).
        Err(gap) => {
            let kind = gap.unlaid();
            store.region_gaps.insert(key, gap)?;
            store.regions.file_unlaid(key, kind, kind.name())?;
        }
    }
    Ok(())
}

impl RegionGap {
    /// The kind a reader is told ([`super::head_record::Unlaid`]).
    pub fn unlaid(&self) -> super::head_record::Unlaid {
        use super::head_record::Unlaid;
        match self {
            RegionGap::Laid(r, part) => match *r {
                RegionRefusal::NotLaid { why, .. } => Unlaid::NotLaid { why, part: *part },
                RegionRefusal::Regions(_) => Unlaid::Counts,
                RegionRefusal::NoContainer { .. } => Unlaid::NoContainer,
                RegionRefusal::Undeclared { .. } => Unlaid::Undeclared,
                RegionRefusal::LifetimeArgs { .. } => Unlaid::LifetimeArgs,
                RegionRefusal::ObjectDefault { .. } => Unlaid::ObjectDefault,
                RegionRefusal::NoType { .. } => Unlaid::NoType,
            },
            RegionGap::Record(_) => Unlaid::Form,
            RegionGap::Restore(_) => Unlaid::Disagree,
            RegionGap::LifetimeCount(_) | RegionGap::ClauseCount(_) => Unlaid::Counts,
            RegionGap::Clauses(_) => Unlaid::Columns,
            // The head (restored) is made and its regions are not: the kind a frozen cell's
            // producer gap is told by (D148), its cause in this store's `region_gaps`.
            RegionGap::Assoc(_) => Unlaid::NotMade,
        }
    }
}

/// A `self` input's fragment: `own` (a `&self`'s reference slot), then `Self`'s regions.
fn push_self_slots(sink: &mut RegionSink<'_>, env: &Env<'_>, own: Option<SlotKind>, given: &[Region], binders: u32, alloc: Alloc<'static>) {
    with alloc = alloc {
        let mut slots = guard(CapVec::with_capacity(given.len() + 1), alloc);
        if let Some(o) = own {
            slots.0.push(Slot::written(o));
        }
        if let SelfTy::Ty(..) = env.self_ {
            for &g in given {
                slots.0.push(Slot::quiet(SlotKind::from_given(g)));
            }
        }
        let binders = if let SelfTy::Ty(..) = env.self_ { binders } else { 0 };
        sink.push(&slots.0, binders);
    }
}

/// The slot a lifetime written by name gives (`'_`: elided; `'static`; a name).
fn written_lifetime(v: &ZirBodyView<'_>, n: lf::NameIdx, sink: &mut RegionSink<'_>) -> Result<SlotKind, Why> {
    let text = v.name_text(n)?;
    let at = v.site(v.name_range(n)?)?;
    Ok(match text.strip_prefix('\'').unwrap_or(text) {
        "_" => sink.new_elided(at),
        "static" => SlotKind::Static,
        _ => SlotKind::Named(Name(v.name(n)?), at),
    })
}

/// RegionSink appends and rewinds fragments and their slots together. The
/// input prefix therefore occupies one contiguous run, including empty inputs.
fn input_slots<'s>(sink: &'s RegionSink<'_>, inputs: &[super::types::Frag]) -> &'s [Slot] {
    let Some(&last) = inputs.last() else { return &[] };
    sink.slots_of(super::types::Frag { start: 0, len: last.start + last.len, binders: 0 })
}

/// What [`fn_regions`] numbers a fn's laid slots by.
struct FnSig<'s> {
    numbering: Numbering,
    /// The fn's own lifetimes as declared: each name and its text without the `'`.
    own: &'s [(Name, &'s str)],
    /// The elided input lifetimes' ids, in input slot order (the elided group).
    elided: &'s Map<u32, u32>,
    container: Option<&'s ContainerRegions>,
    /// How many fragments on the sink are inputs (the one after them is the return type's).
    inputs_laid: usize,
    /// Input 0 is a `self` receiver whose wrapper chain around `Self` contains exactly one
    /// reference (`&self`, `&mut self`, `self: &Self`, `self: &Arc<Self>`, `self: Pin<&mut Self>`,
    /// ...: elision's receiver rule).
    receiver: bool,
    /// A fn (a constant's or static's type elides to `'static`).
    item_fn: bool,
    /// An `async fn`: its output is its future (the captures), its written return type a
    /// column of its own.
    is_async: bool,
    whole: Range,
}

impl FnSig<'_> {
    /// A written or elided lifetime of the signature as a region: a name by its container's or
    /// own group, an elided input lifetime by the elided group (`'static` for a constant's or
    /// static's type).
    fn resolve(&self, sink: &RegionSink<'_>, k: SlotKind) -> Result<Region, RegionRefusal> {
        let n = self.numbering;
        Ok(match k {
            SlotKind::Static | SlotKind::ObjectDefault(_) => Region::Static,
            SlotKind::Named(nm, at) => match self.container.and_then(|c| c.named(nm)) {
                Some(r) => r,
                None => match self.own.iter().position(|&(x, _)| x == nm) {
                    Some(i) => n.own(u32::try_from(i).unwrap_or(u32::MAX))?,
                    None => return Err(RegionRefusal::Undeclared { at }),
                },
            },
            SlotKind::Elided(_) if !self.item_fn => Region::Static,
            SlotKind::Elided(id) => match self.elided.get(&id) {
                Some(&j) => n.elided(j)?,
                None => return Err(RegionRefusal::not_laid(NotLaidWhy::ElidedOutput, sink.elided_at(id).unwrap_or(self.whole))),
            },
            SlotKind::Late { binder, var } => Region::Late { binder, var },
            SlotKind::Given(r) => r,
            SlotKind::Bound(_) => return Err(RegionRefusal::not_laid(NotLaidWhy::BoundVariable, self.whole)),
        })
    }

    /// The output rule (the Reference, "Lifetime elision in functions"): an elided output
    /// lifetime is the receiver's (`&self`, `&mut self`, `self: &Self`) if there is one, else
    /// the one lifetime the inputs `inputs` use; [`Used::None`] or [`Used::Many`] when neither.
    fn output_rule(&self, sink: &RegionSink<'_>, inputs: &[Slot]) -> Used {
        let frags = sink.frags();
        let receiver = match (self.receiver, frags.first()) {
            (true, Some(&f)) => sink.slots_of(f).first().map(|s| s.kind),
            (false, _) | (true, None) => None,
        };
        match receiver {
            Some(k) => Used::One(k),
            None => used_lifetimes(inputs, |_| false),
        }
    }

    /// What `'_` in a return opaque's bound names (`-> impl Iterator<Item = &u8> + '_`): the
    /// output rule's region. With no single candidate the opaque's regions are refused by name
    /// (soft: the head is made, rule 3 holds by the name), never E0106 ([`missing_lifetime`]
    /// is for a plain elided reference or path of the return type alone).
    fn opaque_elided(&self, sink: &RegionSink<'_>) -> Result<Region, RegionRefusal> {
        if let Some(why) = sink.refused() {
            return Err(why);
        }
        let inputs = sink.frags().get(..self.inputs_laid).ok_or(RegionRefusal::not_laid(NotLaidWhy::Stack, self.whole))?;
        match self.output_rule(sink, input_slots(sink, inputs)) {
            Used::One(k) => self.resolve(sink, k),
            Used::None | Used::Many => Err(RegionRefusal::not_laid(NotLaidWhy::OpaqueElided, self.whole)),
        }
    }
}

/// Whether a `self` parameter's type `ty` wraps `self_ty` in a pointer/reference chain containing
/// **exactly one** `&` / `&mut` (and only zero-lifetime wrapper ADTs like `Box`, `Rc`, `Arc`,
/// `Pin` before that reference), so rustc's receiver lifetime elision rule applies (the Reference,
/// "Lifetime elision in functions"; RFC 2394): `&self`, `&mut self`, `self: &Self`,
/// `self: &Arc<Self>`, `self: Pin<&mut Self>`, `self: Box<&Self>`, `self: Pin<&Arc<Self>>`,
/// `self: &Arc<S<'a>>`, etc.
///
/// Rejects zero references (`self`, `self: Box<Self>`, `self: Arc<S<'a>>`,
/// `impl Tr for &T { fn f(self, ...) }`) and two or more references (`self: &'a &'b Self`,
/// `self: &mut Pin<&mut Self>`). Because every wrapper ADT peeled before the reference has 0
/// lifetime parameters, slot 0 of input 0's region fragment is guaranteed to be that single
/// reference's lifetime.
fn receiver_has_single_ref(tys: tc::PTys<'_>, mut ty: PTy, self_ty: PTy, arity: &dyn tc::regions::Arity) -> bool {
    const MAX_DEPTH: usize = 16;
    let mut refs = 0u32;
    for _ in 0..MAX_DEPTH {
        if ty == self_ty {
            return refs == 1;
        }
        match tys.node(ty) {
            Ok(PNode::Ref(_, inner)) => {
                refs += 1;
                if refs > 1 {
                    return false;
                }
                ty = inner;
            }
            Ok(PNode::Adt(adt, args)) => {
                if refs == 0 && !matches!(arity.adt_lifetimes(adt), tc::regions::Count::Known(0)) {
                    return false;
                }
                let Ok(list) = tys.list(args) else { return false };
                let Some(&first) = list.first() else { return false };
                ty = first;
            }
            Err(_) | Ok(
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
                | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::OutRef(_) | PNode::Ptr(..)
                | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(_) | PNode::Foreign(_)
            ) => return false,
        }
    }
    false
}

/// E0106, the one place it is the PROGRAM's error (a hard [`Why::Program`], the head refused):
/// a plain elided reference or path lifetime (`&T`, `&'_ T`, `Foo<'_>`, `Foo` with a hidden
/// lifetime) in a fn's return type, where the output rule ([`FnSig::output_rule`]) finds no
/// candidate (`Used::None`) or several and no receiver (`Used::Many`). Every other `'_` or
/// elided lifetime the regions cannot place (an opaque's or a `dyn`'s bound, a clause, a
/// field the walk refused) is a regions refusal by name, the head made.
fn missing_lifetime(one: &Used, at: Range) -> Why {
    let why = if matches!(one, Used::None) {
        "missing lifetime specifier: this fn's return type elides a lifetime, and it has no input lifetime to take it from (E0106)"
    } else {
        "missing lifetime specifier: this fn's return type elides a lifetime, and its inputs have more than one lifetime and no `&self` (E0106)"
    };
    Why::Program(why.into(), at)
}

/// A fn's lifetime parameters and its signature's slots as regions: over `FnPtr(inputs..,
/// output)` (the root fn pointer is binder 0, so every input's bound variable is shifted past
/// it), and an `async fn`'s written return type's on its own. Elision (the Reference,
/// "Lifetime elision in functions"): each elided input lifetime is a parameter of its own; an
/// elided output lifetime is the receiver's (`&self`) if there is one, else the one lifetime
/// the inputs use, else E0106 (a program error, the head's). A constant's or static's elided
/// lifetime is `'static` ("Static lifetime elision"). Late-bound ("Generic parameters",
/// rustc's rule): an own lifetime its inputs use that no bound or where clause names, and every
/// elided input lifetime.
fn fn_regions(v: &ZirBodyView<'_>, sink: &RegionSink<'_>, sig: &FnSig<'_>, alloc: Alloc<'static>) -> Result<Result<(LifetimeParams<Alloc<'static>>, Guarded<'static, CapVec<Region>>, Option<Guarded<'static, CapVec<Region>>>), RegionRefusal>, Why> {
    with alloc = alloc {
        if let Some(why) = sink.refused() {
            return Ok(Err(why));
        }
        let frags = sink.frags();
        let Some((&last, inputs)) = frags.split_last().filter(|(_, inputs)| inputs.len() == sig.inputs_laid) else {
            return Ok(Err(RegionRefusal::not_laid(NotLaidWhy::Stack, sig.whole)));
        };
        let n = sig.numbering;
        let count = match n.count() { Ok(count) => count, Err(why) => return Ok(Err(why.into())) };
        let slots = input_slots(sink, inputs);
        let output = sink.slots_of(last);
        // E0106 must precede soft input refusals. All elided output slots share one rule.
        let mut elision = None;
        if sig.item_fn {
            if let Some(id) = output.iter().find_map(|s| { if let SlotKind::Elided(id) = s.kind { Some(id) } else { None } }) {
                let one = sig.output_rule(sink, slots);
                let Used::One(k) = one else { return Err(missing_lifetime(&one, sink.elided_at(id).unwrap_or(sig.whole))) };
                elision = Some(k);
            }
        }

        // The fn pointer is binder zero. An async written output stands alone,
        // while the future in the fn signature captures the numbered parameters.
        let resolve = |kind: SlotKind, shift: u32| {
            sig.resolve(sink, match kind {
                SlotKind::Late { binder, var } => SlotKind::Late { binder: binder + shift, var },
                SlotKind::Static | SlotKind::Named(..) | SlotKind::Elided(_) | SlotKind::Bound(_)
                | SlotKind::Given(_) | SlotKind::ObjectDefault(_) => kind,
            })
        };
        let output_len = if sig.is_async { usize::try_from(count).unwrap_or(4096).min(4096) } else { output.len() };
        let mut sig_slots = guard(CapVec::with_capacity(slots.len() + output_len), alloc);
        let mut used = guard(blaze_hash::cap::Set::new(), alloc);
        let mut shift = 1u32;
        for f in inputs {
            for s in sink.slots_of(*f) {
                sig_slots.0.push(match resolve(s.kind, shift) { Ok(slot) => slot, Err(why) => return Ok(Err(why.into())) });
                if let SlotKind::Named(name, _) = s.kind {
                    used.0.insert(name);
                }
            }
            shift += f.binders;
        }
        let mut written = if sig.is_async {
            for i in 0..count {
                sig_slots.0.push(Region::Param(i));
            }
            shift = 0;
            Some(guard(CapVec::with_capacity(output.len()), alloc))
        } else {
            None
        };
        let dest = match &mut written {
            Some(w) => &mut w.0,
            None => &mut sig_slots.0,
        };
        for s in output {
            let k = if let (SlotKind::Elided(_), Some(k)) = (s.kind, elision) { k } else { s.kind };
            dest.push(match resolve(k, shift) { Ok(slot) => slot, Err(why) => return Ok(Err(why.into())) });
        }
        let mut params = LifetimeParams::new_in(count, alloc);
        let bounded = bounded_lifetimes(v, sig.own)?;
        for (i, (&(nm, _), &bound)) in sig.own.iter().zip(bounded.0.iter()).enumerate() {
            if used.0.get(&nm).is_some() && !bound {
                if let Err(why) = params.set_late(head_offset(n.container, i)?) { return Ok(Err(why.into())); }
            }
        }
        for j in 0..n.elided {
            if let Err(why) = params.set_late(n.container + n.own + j) { return Ok(Err(why.into())); }
        }
        Ok(Ok((params, sig_slots, written)))
    }
}

/// The own lifetimes (by index in `own`) that a bound or where clause of `v` names: a
/// lifetime's own bounds (`'a: 'b` names both), a where clause `'a: 'b`, and a type
/// parameter's bound or a type's where clause whose text writes `'a`.
fn bounded_lifetimes<'a>(v: &ZirBodyView<'_>, own: &[(Name, &str)]) -> Result<Guarded<'a, CapVec<bool>>, Why>
using alloc: Alloc<'a>
{
    let mut out = guard(CapVec::with_capacity(own.len()), alloc);
    out.0.resize(own.len(), false);
    let mut names = guard(Map::new(), alloc);
    let mut edges = guard(Map::<(usize, u8), usize>::new(), alloc);
    let mut ends = guard(CapVec::with_capacity(own.len()), alloc);
    for (i, &(name, spelling)) in own.iter().enumerate() {
        names.0.entry(name).or_insert(i);
        let mut prefix = 0;
        for byte in spelling.bytes() {
            let next = edges.0.len() + 1;
            prefix = *edges.0.entry((prefix, byte)).or_insert(next);
        }
        ends.0.push(prefix);
    }
    let mark = |nm: Name, out: &mut CapVec<bool>| {
        if let Some(flag) = names.0.get(&nm).and_then(|&i| out.get_mut(i)) {
            *flag = true;
        }
    };
    // Match every declared spelling in one pass over the bound. A quote
    // starts a name, and only ASCII alphanumerics and '_' prevent an end.
    let mut mentioned = guard(CapVec::new(), alloc);
    if !own.is_empty() {
        mentioned.0.resize(edges.0.len() + 1, false);
    }
    let mut by_text = |text: &str| {
        if own.is_empty() {
            return;
        }
        let mut prefix: Option<usize> = None;
        for b in text.bytes() {
            if let Some(i) = prefix {
                if !(b.is_ascii_alphanumeric() || b == b'_') {
                    if let Some(flag) = mentioned.0.get_mut(i) { *flag = true; }
                }
                prefix = edges.0.get(&(i, b)).copied();
            }
            if b == b'\'' {
                prefix = Some(0);
            }
        }
        if let Some(i) = prefix {
            if let Some(flag) = mentioned.0.get_mut(i) { *flag = true; }
        }
    };
    let generics = v.list(head::GENERICS);
    for (k, &row) in v.rows(generics)?.iter().enumerate() {
        match lf::GenericParam::decode(row)? {
            lf::GenericParam::Lifetime { name, bounds } => {
                for &b in v.rows(bounds)? {
                    if let lf::Bound::Lifetime(other) = lf::Bound::decode(b)? {
                        mark(Name(v.name(name)?), &mut out.0);
                        mark(Name(v.name(other)?), &mut out.0);
                    }
                }
            }
            lf::GenericParam::Type { .. } | lf::GenericParam::Const { .. } => by_text(v.text_at(v.row_range(head_offset(generics.start, k)?)?)?),
        }
    }
    let wheres = v.list(head::WHERE);
    for (k, &row) in v.rows(wheres)?.iter().enumerate() {
        match lf::WherePred::decode(row)? {
            lf::WherePred::Lifetime { name, bounds } => {
                mark(Name(v.name(name)?), &mut out.0);
                for &b in v.rows(bounds)? {
                    if let lf::Bound::Lifetime(other) = lf::Bound::decode(b)? {
                        mark(Name(v.name(other)?), &mut out.0);
                    }
                }
            }
            lf::WherePred::Type { .. } | lf::WherePred::ForFields { .. } => by_text(v.text_at(v.row_range(head_offset(wheres.start, k)?)?)?),
            lf::WherePred::Const { .. } => {}
        }
    }
    for (bound, &end) in out.0.iter_mut().zip(ends.0.iter()) {
        *bound |= *mentioned.0.get(end).ok_or(Why::Unsupported("invalid lifetime prefix", Range::new(0, 0)))?;
    }
    Ok(out)
}

/// The lifetimes the header `v` declares (its GENERICS rows), in declaration order.
fn lifetime_names(v: &ZirBodyView<'_>, out: &mut OwnedVec<'static, Name>) -> Result<(), Why> {
    for &row in v.rows(v.list(head::GENERICS))? {
        if let lf::GenericParam::Lifetime { name, .. } = lf::GenericParam::decode(row)? {
            out.push_in(Name(v.name(name)?));
        }
    }
    Ok(())
}

/// The lowered heads, by key, and the type table they are in.
///
/// The tables a body's check borrows its answers from (`adts`, `field_defaults`, `impls`,
/// `fns`, `preds`, `trait_defs`, `ctors`) are [`Rows`]: each row filed once at an address that
/// holds until the store drops, filed through `&self`, so a row filed during a check moves no
/// row an earlier answer of that check holds (front2 rows.rs says why that is sound).
/// An impl constant whose row waits on a constant leaf being evaluated ([`Store::impl_`]): its
/// impl, its name, and the leaf's need key (front2/const_inherent.rs `need_key`).
///
/// Why (turso's divan, `impl KnownCounterKind { const COUNT: usize = 4; const ALL: [Self;
/// Self::COUNT] = ..; }`): finding the leaf `KnownCounterKind::COUNT` makes the impl's header,
/// which made every constant's row, and `ALL`'s type needs `COUNT`'s value, which was being
/// evaluated: the impl was refused as a cycle, and every head naming `COUNT` with it. The
/// Reference, "Associated Items": a path to an associated item is the type's path and the
/// item's name, so finding `COUNT` reads the impls' names, never `ALL`'s type; "Constant
/// evaluation" refuses only a constant that needs ITSELF.
#[derive(Clone, Copy, Debug)]
pub struct ConstWait {
    pub impl_: LibKey,
    pub name: Name,
    pub need: LibKey,
}

/// A trait impl whose header (`generics`, `self_ty`, `trait_`, `trait_args`, `preds`, `fns`,
/// `consts`, `polarity`) has been lowered while one or more of its associated types
/// (`type Name = ..;`) is waiting on a constant (`Why::NeedConst`).
///
/// Kept apart from [`Store::impls`] (never frozen or encoded as a head record) and visible
/// only while constant evaluation is running (`Maps::evaluating > 0`), so evaluating the
/// constant can prove `T: Trait` (e.g. `itoa`'s `Integer: private::Sealed` where `impl Sealed
/// for i128` writes `type Buffer = [MaybeUninit<u8>; Self::MAX_STR_LEN]`, or a same-trait
/// `impl Tr for T` with `type Buf = [u8; Self::N]`) without re-entering the pending
/// associated type. Removed as soon as `Store::impl_` finishes or fails the impl, or when the
/// waited-on constant finishes.
pub struct ProvisionalImpl {
    pub head: ImplHead,
    pub pending_assoc: OwnedVec<'static, Name>,
    pub waiting_const: LibKey,
}

/// A queued `where const { COND }` evaluation request captured by `BodyWorld::const_holds`
/// while holding only `&Store`, drained by `check::eval_where_const` between check rounds.
pub struct PendingConstHolds {
    pub cond: ItemKey,
    pub digest: u64,
    pub tys: PortableTys<'static>,
    pub args: OwnedVec<'static, PTy>,
}

/// Result of probing a lazily-populated partial cache (Rule 54).
///
/// `CacheHit::Unknown` means the item's head has NOT been loaded into the store yet — it does NOT
/// mean the item is absent or not a trait. To test whether a container is a trait, call
/// [`is_trait_container`] (which consults `NamesSource`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CacheHit<T> {
    Loaded(T),
    Unknown,
}

impl<T> CacheHit<T> {
    /// Returns the loaded entry, or `None` when the cache has not loaded this key yet.
    #[inline]
    pub fn loaded(self) -> Option<T> {
        match self {
            CacheHit::Loaded(v) => Some(v),
            CacheHit::Unknown => None,
        }
    }
}

mod partial_trait_cache {
    use blaze_own::Alloc;
    use blaze_typeck::ItemKey;

    use super::{CacheHit, Rows, RowsError, TraitExtra};

    /// Encapsulated lazily-populated cache of trait `TraitExtra` heads (Rule 54).
    ///
    /// Deliberately does NOT expose `.contains_key(&ItemKey) -> bool`: on a partial cache a
    /// `false` result means "not loaded yet", NEVER "not a trait". Callers checking whether a
    /// container is a trait MUST call [`super::is_trait_container`]; callers checking whether to
    /// populate a missing head MUST inspect [`Self::probe`] (`CacheHit::Loaded` vs
    /// `CacheHit::Unknown`).
    pub struct PartialTraitDefCache {
        rows: Rows<ItemKey, TraitExtra>,
    }

    impl PartialTraitDefCache {
        pub(super) fn new_in(alloc: Alloc<'static>) -> Self {
            Self { rows: Rows::new_in(alloc) }
        }

        /// Probes whether `key`'s trait extra head is already loaded in this partial cache.
        #[inline]
        pub fn probe(&self, key: ItemKey) -> CacheHit<&TraitExtra> {
            match self.rows.get(&key) {
                Some(extra) => CacheHit::Loaded(extra),
                None => CacheHit::Unknown,
            }
        }

        /// Iterates the keys of trait heads currently loaded in this partial cache.
        #[inline]
        pub fn loaded_keys(&self) -> impl Iterator<Item = &ItemKey> {
            self.rows.keys()
        }

        #[inline]
        pub(super) fn insert(&self, key: ItemKey, extra: TraitExtra) -> Result<(), RowsError> {
            self.rows.insert(key, extra)?;
            Ok(())
        }

        #[inline]
        pub(super) fn len(&self) -> usize {
            self.rows.len()
        }

        #[inline]
        pub(super) fn clear(&mut self) {
            self.rows.clear();
        }
    }
}

pub use partial_trait_cache::PartialTraitDefCache;

/// Canonical total predicate for whether `container` is a trait (Rule 30, Rule 54):
/// returns `true` when `container`'s trait head is already loaded in `store.trait_defs`, OR when
/// `container` resolves to a library item whose trait head is filed in `store.maps.traits` or
/// whose surface kind in `names` is `ItemKind::Trait` (even on a cold cached-`Typed` run where
/// `Want::Members` has not loaded `store.trait_defs` yet).
pub fn is_trait_container<'n, S: NamesSource<'n>>(
    names: S,
    keys: &Keys,
    store: &Store<'_>,
    container: ItemKey,
) -> bool {
    matches!(store.trait_defs.probe(container), CacheHit::Loaded(_))
        || keys.library_in(names, container).is_some_and(|lib| {
            store.maps.traits.contains_key(&lib)
                || names.kind_of_item(lib) == Some(blaze_surface::ItemKind::Trait)
        })
}

pub struct Store<'n> {
    /// Only installed by a head freeze. Its checked bodies refer to this
    /// store's types and its inputs belong to that one recording owner.
    pub(super) freeze_consts: Option<Box<super::consts::Consts<'n>, Alloc<'static>>>,
    pub(super) method_views: super::borrows::LocalMethodViews,
    pub tys: PortableTys<'static>,
    /// Retained across resets because clearing columns cannot change their storage kind.
    stable_tys_error: Option<Box<tc::CheckError>>,
    /// Per-body scratch allocator (`BODY_SCRATCH` during stretch reuse; equal to `tys.alloc()`
    /// otherwise). Persistent head rows always allocate in `tys.alloc()`; per-body temporary
    /// worklists, lowerings, and checker arenas allocate in `work_alloc()`.
    work: Alloc<'static>,
    pub maps: Maps,
    /// Evaluated `where const { COND }` condition answers, keyed by `(cond_item, ground_args_digest)`.
    pub where_const_answers: Rows<(ItemKey, u64), tc::ConstHolds>,
    /// Queued `where const { COND }` condition requests waiting to be evaluated between rounds.
    pub(super) where_const_pending: core::cell::RefCell<OwnedVec<'static, PendingConstHolds>>,
    /// Installed only for the synchronous semantic pass of one finished body.
    pub(super) lint_reads: core::cell::RefCell<Option<super::world_items::LintReads>>,
    /// Maps a `PClause::Const` condition key loaded from a frozen `HeadRecord` back to its
    /// owning item (`Want`) so its synthetic `FnHead` can be reconstructed on demand.
    pub(super) where_const_owners: Rows<ItemKey, Want>,
    pub adts: Rows<ItemKey, AdtRow>,
    /// Every variant key maps to its owner, marker and shape, including unmarked
    /// variants and the synthetic variant of a struct or union.
    pub(super) variant_non_exhaustive: Rows<ItemKey, (ItemKey, bool, tc::CtorKind)>,
    /// Each ADT's Blaze-edition automatic structural-trait eligibility and `no_auto` suppression
    /// bits, kept in a side table so `AdtRow` and `head_record::VERSION` stay untouched.
    pub(crate) auto_copy_pub: Rows<ItemKey, AutoPubFlags>,
    /// Each ADT's `#[blaze::hot_state]` / `#[hot_state]` marker, kept in a side table so `AdtRow`
    /// and `head_record::VERSION` stay untouched.
    pub hot_state: Rows<ItemKey, bool>,
    /// Made by `Want::Head`, including when a field type needs its own ADT's inherent constant.
    pub adt_declarations: Rows<ItemKey, AdtDeclaration>,
    /// Each ADT's field defaults (`struct S { a: u8 = 1 }`, RFC 3681), made with its head in
    /// `adts`: one per field of `AdtRow::fields`, the key of the default's head in `fns` (an
    /// anonymous constant of the field's type over the ADT's generics), or `None`; empty when
    /// no field has one. A head record carries them (head_record.rs, form 8); a row filed
    /// without its entry is the world's gap `field_defaults`, never "no defaults".
    pub field_defaults: Rows<ItemKey, OwnedVec<'static, Option<ItemKey>>>,
    pub impls: Rows<ItemKey, ImplHead>,
    /// Trait impls whose header is lowered while one of their associated types waits on a
    /// constant ([`ProvisionalImpl`]). Visible only while that impl's `waiting_const` is on
    /// `active_consts` (currently being evaluated).
    pub provisional_impls: Rows<ItemKey, ProvisionalImpl>,
    /// Provisional impl keys read during the current body check or projection normalization
    /// (`BodyWorld::impl_header_once`, `BodyWorld::assoc_item_once`).
    pub(super) provisional_used: core::cell::RefCell<OwnedVec<'static, ItemKey>>,
    /// `NeedConst` keys currently on the constant evaluation stack; a provisional impl is
    /// visible only while its `waiting_const` is in this stack.
    pub(super) active_consts: core::cell::RefCell<OwnedVec<'static, LibKey>>,
    pub fns: Rows<ItemKey, FnHead<'n>>,
    /// Checked metadata follows the immutable fn row, including across temporary overrides.
    pub(super) parametric: Rows<usize, super::parametric::ParametricHead>,
    /// Each head's regions (D148), by [`super::head_record::regions_key`]: a fn's made by
    /// [`Store::fn_head`] in the walk that makes its types, or filed from its record.
    pub regions: super::head_record::RegionTable,
    /// Why a head that was made has no regions (rule 19): a region position this producer
    /// does not lay, named; the erased head stands, and a reader of its regions is told.
    pub region_gaps: Rows<ItemKey, RegionGap>,
    /// Each trait's and impl's lifetimes as its members' fns number them (the container
    /// group of `regions::Numbering`), by its checker key: filed by `trait_head` and `impl_`.
    pub container_regions: Rows<ItemKey, ContainerRegions>,
    /// Each trait's and impl's lifetimes by name, as its members' clauses name them
    /// (heads_regions.rs [`Scope`]): its declared ones `Param(0..)`, numbering
    /// `container_regions`' count. Filed for every trait and impl made or read from its record,
    /// even one whose regions are refused, so a member's `where T: 'a` still reads `'a`.
    pub container_scopes: Rows<ItemKey, Scope>,
    /// Each trait's clauses' columns as its members inherit them (heads_regions.rs
    /// `trait_inherited`: `Self: Trait<params>` first, in `Store::trait_members`' `inherited`
    /// order), by the trait's checker key. An impl's members read the impl's own filed regions.
    pub trait_inherits: Rows<ItemKey, HeadRegions<Alloc<'static>>>,
    /// Derivation failures for traits whose own columns were available.
    trait_inherit_refusals: Rows<ItemKey, RegionsRefusal>,
    /// Each ADT's, trait's, impl's and fn's where-clauses, own and inherited (a fn's from its
    /// trait or impl), with its `where const` conditions.
    pub preds: Rows<ItemKey, Preds>,
    /// The `sized` lang trait: each own type parameter's implied bound.
    pub sized: Option<LibKey>,
    /// Cached `LangItem::From` trait key (`None` = not yet looked up, `Some(k)` = looked up).
    pub(super) from_trait: core::cell::Cell<Option<Option<LibKey>>>,
    /// Cached `alloc_shim::bound` targets by `Shim` ordinal (`None` = not yet looked up).
    pub(super) alloc_shims: core::cell::Cell<[Option<Option<ItemKey>>; 6]>,
    /// The library's `Box`, `Rc`, `Arc` and `Pin`, a trait method's typed receiver is read
    /// against for dyn compatibility ([`super::receiver::Pointers::find`]; set by the maker of
    /// the store: [`Store::new`] leaves them not looked up, so every such receiver is a gap).
    pub pointers: super::receiver::Pointers,
    /// Each trait's parts of the checker's `TraitDef` that need its members lowered, encapsulated
    /// behind [`PartialTraitDefCache`] so raw `.contains_key()` on a partial cache cannot compile
    /// (Rule 54).
    pub trait_defs: PartialTraitDefCache,
    /// The member fns whose signature could not be made, by why: their container's head is
    /// made without them, and a body that uses one gets [`super::world_items::Gap::FnHead`]
    /// (a trait's head does not depend on its fns' signatures: `FnMut` and `extern "rust-call"`).
    /// Filed from a frozen record too ([`Store::file_heads`], head_record.rs form 13), through
    /// `&self` as the other rows are.
    pub fn_gaps: Rows<ItemKey, Why>,
    /// Each generic associated type's const parameters as the checker sees them, keyed by the
    /// associated type item. The stored GAT declaration row numbers its own parameters from zero.
    /// This derived row numbers them after `Self` and all trait parameters, as `ConstParams`
    /// requires.
    pub gat_const_params: Rows<ItemKey, OwnedVec<'static, (u32, PTy)>>,
    /// Each impl's frame its fns' signatures are made in ([`member_fn::MemberFrame`]), kept
    /// when its head is made, by the impl's checker key.
    member_frames: Rows<ItemKey, member_fn::MemberFrame>,
    /// The impl constants whose row waits on a constant leaf being evaluated now, by the
    /// constant's key ([`ConstWait`], [`Store::impl_`]); each is made again when its leaf is
    /// answered ([`Store::remake_waiting`]).
    const_waits: Rows<ItemKey, ConstWait>,
    /// Each tuple struct's and tuple variant's constructor fn, by the variant's key: made with
    /// its ADT's head.
    pub ctors: Ctors,
    /// Each static whose head is made (its type is its [`FnHead`] of no inputs, as a const's),
    /// with its mutability (`static mut`): the checker's `Def::Static`.
    pub statics: Rows<ItemKey, tc::Mutbl>,
    /// Each opaque type a fn's head made (an `impl Trait` in its return type, an `async fn`'s
    /// `impl Future`), by its key ([`super::keys::opaque_key`]): its fn and its index. Its
    /// bounds are in `preds` under the same key, with the opaque type as `Self`.
    pub opaques: Rows<ItemKey, (ItemKey, u32)>,
    /// Each trait's associated types with a synthetic one per `impl Trait` at a place of a fn's
    /// return type ([`super::rpitit`], Rust's model of `impl Trait` in traits), made on a
    /// world's first ask from heads alone (a trait with none has an empty row once scanned).
    pub rpitit_traits: Rows<ItemKey, super::rpitit::TraitRows>,
    /// The default of each such type of a provided fn, by its key ([`super::rpitit::Twin`]):
    /// an opaque no head made, filed with its trait's rows; its hidden type is its source's.
    pub rpitit_defaults: Rows<ItemKey, super::rpitit::Twin>,
    /// Each impl of such a trait: its associated types with the synthetic ones' values (its
    /// fns' return types), made with the first ask of its header ([`super::rpitit::impl_assoc`]).
    pub rpitit_impls: Rows<ItemKey, OwnedVec<'static, (Name, PTy)>>,
    /// The hidden types of the opaques defined by the bodies checked clean in this command,
    /// and the running check's leak list ([`super::opaque_auto`]).
    pub hidden: super::opaque_auto::HiddenTable<'static>,
    /// The items declared inside the bodies lowered so far, kept in the command's frame: a
    /// local item's head is made from its row ([`super::locals`]).
    pub locals: super::locals::Locals<'n>,
    /// `anon::file_asked` files the column beside the synthetic head for `body::lower_member`
    /// to read by that head's key. Both borrow the store's frame. Each pooled body check
    /// creates its own store, so its columns are visible only within that check.
    pub(super) anon_marks: super::anon::Columns<'n>,
    /// Each head's lifetime part, made when first asked for ([`super::lifetimes`]:
    /// `Store::fn_life`, `Store::adt_life`, `Store::container_life`): what the erased types
    /// above leave out and the borrow check reads.
    pub lives: super::lifetimes::Lives,
    /// The run's sources a body's macro calls expand with ([`super::body_host::BodyHost`]:
    /// the crate's environment, its texts, the proc-macro runner), the same item-level
    /// expansion reads. `None` (as [`Store::new`] makes it): every `env!`, include and proc
    /// macro in a body is refused by name. The command sets it once, before any body.
    pub sources: Option<&'n dyn super::body_host::BodySources>,
    /// The command's prepared macro table, kept beside `sources` so lowering a defining body
    /// (for an `impl Trait` auto-trait reveal or `_`-returning fn inference) still has prepared
    /// macros even while `&mut Consts` is borrowed by an active constant evaluation (`const_at`,
    /// `eval_len`, `eval_where_const`).
    pub(crate) prepared: Option<&'n blaze_scope::body_macros::Prepares<'n>>,
    /// Each body checked clean in this run: its read list's digest, by owner, filed where the
    /// check finished (front2 body_reads.rs); the list itself is dropped there.
    pub reads: super::body_reads::Digests,
    /// Each closure of each body checked clean in this run (its kind and signature, in `tys`),
    /// filed beside `reads`: what the world answers a closure of ANOTHER body from
    /// ([`super::foreign_closures`]).
    pub closures: super::foreign_closures::ClosureRows<'static>,
    /// Each fn whose signature writes a type that names nothing (E0412, [`HeadMiss`]), by the
    /// fn's checker key: the type is the error type in its head, so the fn's callers are checked
    /// against the rest of it; the fn's own body check says the error (front2 check.rs), in
    /// the store the head was made in or one filed from its record (`file_heads`: the record
    /// carries them; the engine's body stores hold no head made from text, so a miss kept only
    /// here was said by nothing once blaze-cli body_types/heads.rs went). Replaced whenever the
    /// head is made or filed again.
    pub type_misses: Rows<ItemKey, OwnedVec<'static, HeadMiss>>,
    /// The body task's meter (front2 tables/cost.rs), when one measures: a measurement only.
    pub cost: Option<&'n super::tables::cost::Cost<'n>>,
    pub(super) round_watch: Option<super::check::RoundWatch>,
    /// The request's table of trait goals shared by every body (front2 tables/goals.rs,
    /// blaze-solve share.rs), when the body task shares them; `None` solves every goal here.
    pub goals: Option<&'n dyn blaze_solve::share::GoalShare>,
    /// The shared goals the last check round of the body took (blaze-solve `GoalHit`): the
    /// one read each names, for the body's result (tables/task.rs `BodyOut::goal_hits`).
    pub goal_hits: OwnedVec<'static, blaze_solve::share::GoalHit>,
    /// A measurement for tests, off unless set: the trait goals each check round's solver
    /// traces (blaze-solve witness.rs, "the trait-goal trace"), and the last round's trace.
    pub trace: Option<blaze_solve::witness::TraceAsk>,
    pub traced: Option<blaze_solve::witness::Trace<'static>>,
    /// The needs a step met beside the one it stopped at (`trait_members`), taken by the
    /// next step of [`Store::ensure_noting`].
    more_needs: Covariant<'static, CapVec<LibKey>>,
    /// Resolved concrete return types (in `self.tys`) for functions whose written return
    /// signature contained one or more `_` placeholders (`-> _`, `-> Option<_>`, `-> Result<T, _>`),
    /// populated once each function's body has been checked.
    pub inferred_outputs: HashMap<ItemKey, PTy, Alloc<'static>>,
    /// Active worklist stack of functions whose return-type `_` placeholders are currently being
    /// inferred (used to detect mutual recursion cycles without native recursion).
    pub(crate) inferring_output_stack: OwnedVec<'static, ItemKey>,
    /// Next unresolved `_`-returning callee discovered while inferring a function on the worklist.
    pub(crate) inferred_output_wanted: Option<ItemKey>,
    /// Mutual recursion cycle `(caller, callee)` discovered while inferring `_`-returning functions.
    pub(crate) inferred_output_cycle: Option<(ItemKey, ItemKey)>,
    /// True during the pre-unroll `inline for` probe check (allows downstream diagnostics that
    /// depend on the unexpanded loop body and skips filing `inferred_outputs`).
    pub(crate) inline_for_probe: bool,
    /// True if `inline_for` unrolling or specialization ran during the current body check
    /// (taints a stretch-reused store so synthetic heads never leak across bodies).
    pub(crate) inline_for_ran: bool,
    /// How a trait's members' needs are met: the seam the cost test proves equal.
    pub needs: NeedsMet,
    /// A body task's frozen heads (front2 tables/seeds.rs): with one, every head
    /// [`Store::ensure`] needs, the asked one first, is filed from its frozen record, never
    /// lowered; `None` lowers (today's path, and a store that freezes).
    pub seeds: Option<&'n dyn super::tables::seeds::HeadSeed<'n>>,
    /// Why the last seed failed ([`HeadError::Seed`] names the need; this, why).
    pub seed_error: Option<super::tables::seeds::SeedError>,
    /// The wants this store made by lowering (a step that made its want: `Store::step`),
    /// not counting those filed from frozen records ([`Store::file_heads`]): the measure a
    /// seeded freeze is held to (front2/tables/head_tests.rs).
    pub lowered: u32,
    /// The cells a body's world imported while a check ran (front2 world_items.rs
    /// `BodyWorld::store_want`, a store with `seeds`): a question that met one is asked
    /// again at once, never in a round more (`BodyWorld::again`).
    /// LISTED FOR DELETION with `AsksMet::Again` (front2 asks.rs, D161 step 3).
    pub imported: core::cell::Cell<u64>,
    /// How the store's world meets a head it lacks (front2 asks.rs [`AsksMet`](super::asks::AsksMet),
    /// the seam the oracle runs both ways): `Again` here, `Once` with its board when set.
    pub asks: super::asks::Asks,
    /// What the one ask counted in this store (blaze-ask `Counts`): under `Once`, its `made`
    /// is the count `Store::imports` watches in place of `imported`.
    pub asked: core::cell::RefCell<blaze_ask::Counts>,
    /// The gate of the body being checked (front2 asks.rs [`Gate`](super::asks::Gate)).
    pub gate: core::cell::RefCell<super::asks::Gate>,
    /// Stretch-reused [`tc::infer::FactCache`] attached by `StretchStore` (strictly single-threaded
    /// inside one worker's stretch; moved into `RoundCx` during each round and restored afterward,
    /// so recursive `check_rounds_as` sees `None` and uses a fresh cache with zero TLS/statics).
    pub(crate) stretch_facts: Option<tc::infer::FactCache<'static>>,
    /// Crate index that owns [`Self::stretch_facts`]: `check::run_one_round` only reuses
    /// `stretch_facts` when checking a body in this exact crate, so callee checks in `core`/`alloc`
    /// or other dependencies can never read or pollute another crate's `ImplsOf` cache.
    pub(crate) stretch_facts_crate: Option<usize>,
    /// Whether [`Store::ensure_noting`] delegates to `self.seeds` (`true` for body tasks backed
    /// by frozen head records; `false` for `LazyProgram`, which lowers directly into `&mut self`
    /// and uses `self.seeds` only for `&Store` on-the-spot queries from `BodyWorld`).
    pub(crate) seed_on_ensure: bool,
    /// Reusable per-store scratch `Frame` for signature lowering (`lower_alloc_here` /
    /// `with_lowered_in`), rolled back via `Frame::scope` after every item so repeated head
    /// lowerings never trigger `blaze_mem::frame::task` reserve/reset churn.
    parse_scratch: core::cell::RefCell<Option<blaze_mem::Frame>>,
    /// Reusable per-round scratch `Frame` for `InferCtx` during `check_rounds_as`, rolled back
    /// after every check round so multi-round bodies and transitive `opaque_auto` defining-body
    /// checks do not accumulate dead `InferCtx`/`Solver`/`Terms` arenas in `BODY_SCRATCH`.
    pub(crate) round_scratch: Option<blaze_mem::Frame>,
    /// Borrow lowering spans nested inference rounds and DropWith queries. Roll it
    /// back separately for each owner, including local functions in the same item.
    pub(crate) borrow_scratch: Option<blaze_mem::Frame>,
}

/// How [`Store::ensure`] meets the needs of a trait's members (front2_tables_cost.rs runs
/// every body both ways and asserts equal bytes and read lists).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NeedsMet {
    /// Every member's need met before the trait is made again.
    All,
    /// The trait made again after each need (quadratic; the default again since clap-root's
    /// cycle under `All`, see `Store::new`).
    First,
}

/// A trait's implied clauses (on `Self`, and its header's associated type bounds:
/// `Preds::predicates_implying`) and its associated types with their keys and defaults (in
/// the store's table); made with its members ([`Want::Members`]).
pub struct TraitExtra {
    pub supertraits: OwnedVec<'static, PClause>,
    pub assoc: OwnedVec<'static, tc::AssocTyDef>,
    /// Its associated constants, declared or defaulted (the Reference, "Associated
    /// Constants"), in the order written: each with a row in `Store::fns` as an impl's has
    /// ([`ImplHead::consts`]); the row's `has_body` says a default is written.
    pub consts: OwnedVec<'static, (Name, ItemKey)>,
}

impl TraitExtra {
    /// A repeated name resolves to its first declaration.
    fn assoc_items(&self, work: Alloc<'static>) -> Guarded<'static, Map<Name, ItemKey>> {
        let mut items = guard(Map::new(), work);
        with alloc = work {
            for assoc in &self.assoc {
                items.0.entry(assoc.name).or_insert(assoc.item);
            }
        }
        items
    }
}

/// The step's result: done, the head it needs first, or the want it needs first (an impl's
/// head before one of its fns' signatures).
enum Step {
    Done,
    Need(LibKey),
    First(Want),
}

/// A want parked on [`Store::ensure_seeded`]'s stack (end-state.md D161): the want
/// and, once a step reached its text, that text's lowering, kept until the want is made.
pub(super) struct HeadFrame<'n> {
    want: Want,
    /// True when this frame only computes a trait's supertraits (`trait_supers`) after
    /// `maps.traits` is already filed, without lowering member signatures.
    supers_only: bool,
    lowered: Option<FrameLowering<'n>>,
}

impl<'n> HeadFrame<'n> {
    pub(super) fn new(want: Want) -> HeadFrame<'n> {
        HeadFrame { want, supers_only: false, lowered: None }
    }
}

/// The item's detail, text, names scope and lowering. A member frame retains only the
/// selected signature: retries still visit candidates and read their signatures in order.
struct FrameLowering<'n> {
    detail: ItemDetail,
    text: &'n str,
    /// The names module for a top-level item, the member's library key for a member.
    scope: LibKey,
    low: ZirBody<'static, 'n>,
    // A marked head can participate in recursive variance constraints before
    // it is eligible for publication. Keep it on its resumable frame.
    pending_adt: Option<(Box<AdtRow>, PTy)>,
}

fn cycle(stack: &[HeadFrame<'_>]) -> Vec<LibKey, Global> {
    let mut out = Vec::with_capacity_in(stack.len(), Global);
    out.extend(stack.iter().map(|f| f.want.key()));
    out
}

fn bad(key: LibKey) -> impl Fn(Why) -> HeadError {
    move |why| HeadError::item(key, why)
}


/// The fn's anonymous type parameters (the Reference, "Impl trait", "Anonymous type
/// parameters"): each `impl Trait` in a parameter's type, numbered from `base` (after the
/// declared generics) in order of appearance in the text, an outer one before those in its
/// bounds' type arguments (`impl Into<impl Show>`: the `Into` one first), and then those in its
/// bounds' associated type bindings (`impl IntoIterator<Item = impl Into<u64>>`: the
/// `IntoIterator` one, then the `Into<u64>` one; clap's `ArgGroup::args(self, ns: impl
/// IntoIterator<Item = impl Into<Id>>)`). The Reference, "Impl trait": "`impl Trait` can only
/// appear as a parameter or return type of a non-extern function": the inner one is in the
/// parameter's type, so it is an anonymous type parameter too; its bounds are filed by
/// `Preds::impl_bounds` from this list and the binding lowers to its `Param(i)` through
/// `env.anon`. A binding's type follows the path's type arguments, which is text order: a
/// binding is written after every argument of its segment, and only on a trait path's last
/// segment. Not walked to, so refused where made ("an `impl Trait` type outside a fn's
/// parameters and return type"): an `impl` in a parenthesized `Fn(..) -> ..` bound, in a
/// binding's own arguments (`Out<impl X> = Y`) or under an associated type bound
/// (`Item: Into<impl X>`). Note: `impl Into<impl Show>` is accepted here and refused by rustc
/// (E0666); left as it is. A work list, no recursion.
pub(super) fn anon_params(v: &ZirBodyView<'_>, base: u32, out: &mut OwnedVec<'static, (lf::TypeId, u32)>, alloc: Alloc<'static>) -> Result<(), Why> {
    with alloc = alloc {
        let mut todo = guard(CapVec::new(), alloc);
        let mut kids = guard(CapVec::new(), alloc);
        for &n in v.rows(v.list(head::PARAMS))?.iter().rev() {
            todo.0.extend_from_iter(lf::Param::decode(n)?.ty);
        }
        while let Some(t) = todo.0.pop() {
            kids.0.clear();
            if let lf::TypeRef::Impl(bounds) = v.ty(t)? {
                out.push_in((t, head_offset(base, out.len())?));
                for &b in v.rows(bounds)? {
                    if let lf::Bound::Trait { ty, .. } = lf::Bound::decode(b)? {
                        // The path's type arguments, then its bindings' types; an associated type
                        // bound (`Error: Into<E>`) holds no type of the path: its bounds are
                        // clauses lowered by `Builder::bound` (bound_kids.rs). A bound that is no
                        // path is walked as a type.
                        if !super::bound_kids::bound_path_kids(v, ty, &mut ExtendScratch(&mut kids.0, alloc))? {
                            kids.0.push(ty);
                        }
                    }
                }
            } else {
                super::types::children_into(v, t, &mut |id| {
                    with alloc = alloc {
                        kids.0.push(id);
                    }
                })?;
            }
            todo.0.extend_from_iter(kids.0.iter().rev().copied());
        }
        Ok(())
    }
}

/// What `param_names` does with a const generic parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Consts {
    /// Leave its name out (its index is still taken): the caller asks only which names are
    /// type parameters (filing an impl by its header, where a const parameter is never a type).
    Skip,
    /// Name it with its index, as a type parameter is ([`own_generics`] says which are const).
    Keep,
}

/// The generic type parameters of `v`'s item from index `base`, by name; their count.
pub(super) fn param_names<E: Extend<(Name, u32)>>(v: &ZirBodyView<'_>, base: u32, out: &mut E, consts: Consts) -> Result<u32, Why> {
    let mut i = base;
    let list = v.list(head::GENERICS);
    for &n in v.rows(list)? {
        match lf::GenericParam::decode(n)? {
            lf::GenericParam::Lifetime { .. } => {}
            lf::GenericParam::Type { name, .. } => {
                out.extend(core::iter::once((Name(v.name(name)?), i)));
                i += 1;
            }
            lf::GenericParam::Const { name, .. } => {
                if consts == Consts::Keep {
                    out.extend(core::iter::once((Name(v.name(name)?), i)));
                }
                i += 1;
            }
        }
    }
    Ok(i - base)
}

/// A fn's written ABI: none is Rust's, a bare `extern` is C's; any other than "C", "C-unwind",
/// "system", "system-unwind" and "Rust" is refused.
fn abi_of(v: &ZirBodyView<'_>, whole: Range) -> Result<tc::Abi, Why> {
    if head_word(v, head::ABI)? == u32::MAX {
        return Ok(tc::Abi::Rust);
    }
    let Some(r) = v.abi() else { return Ok(tc::Abi::C) };
    super::types::fn_ptr_abi(v.text_at(r)?, whole)
}

/// Both the declared parameters and the sparse const column are ordered by
/// index. Move the cursor once across the column, including any parent prefix.
fn const_at(consts: &[(u32, PTy)], cursor: &mut usize, i: u32) -> Option<PTy> {
    while let Some(&(index, ty)) = consts.get(*cursor) {
        if index >= i {
            return (index == i).then_some(ty);
        }
        *cursor += 1;
    }
    None
}

fn param_node(consts: &[(u32, PTy)], cursor: &mut usize, i: u32) -> PNode {
    if const_at(consts, cursor, i).is_some() { PNode::ConstParam(i) } else { PNode::Param(i) }
}

/// `Param(from)..Param(to)` as one list, a const parameter's as `ConstParam`.
fn params(tys: &mut PortableTys<'_>, from: u32, to: u32, consts: &[(u32, PTy)]) -> Result<List, Why> {
    with alloc = tys.alloc() {
        let mut l = guard(CapVec::with_capacity(usize::try_from(to.saturating_sub(from)).unwrap_or(4096).min(4096)), alloc);
        let mut cursor = 0;
        for i in from..to {
            let n = param_node(consts, &mut cursor, i);
            l.0.push(intern(tys, n)?);
        }
        intern_list(tys, &l.0)
    }
}

// Reborrow the container for the member's scratch slices. Updating the captured
// Env directly can tie the slices to the enclosing lowering callback's lifetime.
fn member_env<'e, 'outer: 'e>(parent: &Env<'outer>, params: &'e [(Name, u32)], consts: &'e [(u32, PTy)]) -> Env<'e> {
    let base: Env<'e> = *parent;
    Env { params, consts, ..base }
}

// BodyScope uses one lifetime for the borrow and the data inside Locals.
// Shorten the covariant data to the signature walk before building its Env.
fn signature_scope<'e, 'n: 'e>(locals: &'e super::locals::Locals<'n>, owner: ItemKey, module: LibKey, alloc: Alloc<'static>) -> super::block_type_uses::BodyScope<'e> {
    let locals: &'e super::locals::Locals<'e> = locals;
    let alloc: Alloc<'e> = alloc;
    super::block_type_uses::BodyScope { locals, owner, module, alloc }
}

/// The generic parameters of `v`'s item from index `base` (the Reference, "Generic
/// parameters"): each type and const parameter by name into `ps`, and each const parameter's
/// index and declared type into `consts` (its type is read in the item's module with no
/// parameters in scope: a const parameter's type may not name one, E0770). The type is any
/// the pinned core's `ConstParamTy_` impls can cover (integers, `char`, `bool`, a struct or
/// enum, tuples and arrays of those, `&T`, `&str`, `&[T]`: [`super::const_param_ty::admits`],
/// which refuses every other type by name). Their count.
pub(super) fn own_generics<'n, S: NamesSource<'n>, P: Extend<(Name, u32)>, C: Extend<(u32, PTy)>>(b: &Builder<'_, Maps, S>, tys: &mut PortableTys<'_>, module: LibKey, v: &ZirBodyView<'_>, base: u32, ps: &mut P, consts: &mut C) -> Result<u32, Why> {
    let n = param_names(v, base, ps, Consts::Keep)?;
    let env = Env { module, params: &[], bounds: Bounds::Done(&[]), self_: SelfTy::None, self_assoc: &[], anon: &[], consts: &[], body: None };
    let mut i = base;
    let list = v.list(head::GENERICS);
    for (k, &row) in v.rows(list)?.iter().enumerate() {
        match lf::GenericParam::decode(row)? {
            lf::GenericParam::Lifetime { .. } => {}
            lf::GenericParam::Type { .. } => i += 1,
            lf::GenericParam::Const { ty, .. } => {
                let t = b.ty(tys, &env, v, ty)?;
                // By the type's shape (const_param_ty.rs): `const ASSUME: Assume` (a struct,
                // core's `TransmuteFrom`), `const ORD: AtomicOrdering` (a fieldless enum),
                // `const FIELDS: &'static str`. A VALUE of a non-scalar type is refused where it
                // is read (types.rs `const_term`), never here.
                let scratch = tys.alloc();
                if let Err(no) = super::const_param_ty::admits(tys, t, scratch) {
                    let r = v.site(v.row_range(head_offset(list.start, k)?)?)?;
                    return Err(Why::Unsupported(no.text(), r));
                }
                consts.extend(core::iter::once((i, t)));
                i += 1;
            }
        }
    }
    Ok(n)
}

/// Reads `#[blaze::linear]` and effect attributes (`#[blaze::pure]`, `#[blaze::expect(..)]`,
/// `noalloc`, `nopanic`, `nonblocking`) off the generic type parameters of `v`'s item starting
/// at parameter index `base` (skipping lifetimes; const parameters advance the index).
fn type_param_marks(
    v: &ZirBodyView<'_>,
    base: u32,
    linear_out: &mut u64,
    effects_out: &mut OwnedVec<'static, (u32, blaze_effects::ItemRow)>,
) -> Result<(), Why> {
    let mut idx = base;
    for &row in v.rows(v.list(head::GENERICS))? {
        match lf::GenericParam::decode(row)? {
            lf::GenericParam::Lifetime { .. } => {}
            lf::GenericParam::Type { attrs, .. } => {
                let mut mr = blaze_effects::MarksReader::new();
                for &an in v.rows(attrs)? {
                    let a = v.attr(an)?;
                    let path = v.text_at(a.path)?.trim();
                    if is_blaze_attr(path, "linear") && idx < 64 {
                        *linear_out |= 1u64 << idx;
                    }
                    let mark_args = match a.meta {
                        lf::AttrMeta::Path => blaze_effects::Args::None,
                        lf::AttrMeta::Tokens => blaze_effects::Args::Tokens(v.text_at(a.args)?),
                        lf::AttrMeta::KeyValue | lf::AttrMeta::Unsafe => blaze_effects::Args::Other,
                    };
                    mr.read(path, mark_args);
                }
                let item_row = mr.finish();
                if item_row != blaze_effects::ItemRow::Unmarked {
                    effects_out.push_in((idx, item_row));
                }
                idx += 1;
            }
            lf::GenericParam::Const { .. } => {
                idx += 1;
            }
        }
    }
    Ok(())
}

/// The type `t` of a signature, or, where its path names nothing and the names library decided
/// so (front2 type_miss.rs), the error type, its miss pushed on `misses`: the head is made, its
/// callers checked against the rest of it, and the fn's `Signature` task says the E0412. `text`
/// is the text `v`'s ranges are relative to.
/// Its region slots go on `sink` as one fragment (types.rs `Builder::ty_regions`); a missed
/// type's fragment is empty and the sink refuses the head's regions by its site.
#[expect(clippy::too_many_arguments, reason = "one signature type: its builder, text, misses and region sink")]
fn ty_or_miss<'n, S: NamesSource<'n>>(
    b: &Builder<'_, Maps, S>, tys: &mut PortableTys<'_>, env: &Env<'_>, v: &ZirBodyView<'_>,
    t: lf::TypeId, parameter: Option<&str>, text: &str, misses: &mut OwnedVec<'static, TypeMiss>, sink: &mut RegionSink<'_>,
) -> Result<PTy, Why> {
    let mark = sink.mark();
    match b.walk_ty(tys, env, v, t, parameter, Some(sink)) {
        Err(Why::Resolve(crate::resolve::ResolveError::Path(e), r)) => match TypeMiss::of(b.resolver.names, text, e, r, tys.alloc()) {
            Some(miss) => {
                misses.push_in(miss);
                sink.reset(mark);
                sink.refuse(RegionRefusal::NoType { at: r });
                sink.push(&[], 0);
                intern(tys, PNode::Error)
            }
            None => Err(Why::Resolve(crate::resolve::ResolveError::Path(e), r)),
        },
        other => other,
    }
}

/// Each own generic parameter's default from index `base`, in order (the Reference, "Generic
/// parameters": a type parameter's is a type, a const parameter's a constant of its type), read
/// in `env` (the parameters before it in scope); `None` where none is written.
fn own_defaults<'n, S: NamesSource<'n>, O: Extend<Option<PTy>>>(b: &Builder<'_, Maps, S>, tys: &mut PortableTys<'_>, env: &Env<'_>, v: &ZirBodyView<'_>, base: u32, out: &mut O) -> Result<(), Why> {
    let mut i = base;
    let mut cursor = 0;
    for &row in v.rows(v.list(head::GENERICS))? {
        match lf::GenericParam::decode(row)? {
            lf::GenericParam::Lifetime { .. } => continue,
            lf::GenericParam::Type { default, .. } => out.extend(core::iter::once(match default {
                Some(t) => Some(b.ty(tys, env, v, t)?),
                None => None,
            })),
            lf::GenericParam::Const { default, .. } => out.extend(core::iter::once(match default {
                Some(c) => {
                    let at = v.const_range(c)?;
                    let r = v.site(at)?;
                    let want = const_at(env.consts, &mut cursor, i)
                        .ok_or_else(|| Why::Program("a const parameter with no type".into(), r))?;
                    Some(b.const_term(tys, env, v.text_at(at)?, r, &|_| Ok(want))?)
                }
                None => None,
            })),
        }
        i += 1;
    }
    Ok(())
}

/// One item's signature, lowered from `text` under its crate's cfg into `alloc`.
pub(super) fn lower_alloc<'n, S: super::source::NamesSource<'n>>(names: S, key: LibKey, text: &'n str, alloc: Alloc<'static>) -> Result<ZirBody<'static, 'n>, HeadError> {
    blaze_mem::frame::task(blaze_mem::Tag::Parse, |frame| {
        let scratch = blaze_own::Erased::new(frame);
        lower_in_with_scratch(names, key, text, blaze_zir::body::ItemContext::TopLevel, alloc, scratch.handle())
    })
}

fn lower_in_with_scratch<'a, 's, 'n, S: super::source::NamesSource<'n>>(
    names: S,
    key: LibKey,
    text: &'n str,
    context: blaze_zir::body::ItemContext,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> Result<ZirBody<'a, 'n>, HeadError> {
    let (cfg, edition, extensions) = signature_settings(names, key)?;
    let mut cfg = cfg.for_parser();
    HeadLowerings::starting(names);
    let low = blaze_zir::body::lower_signature_in_context_with_extensions_and_scratch(
        text, edition, context, extensions, &mut cfg, alloc, scratch,
    ).map_err(|need| HeadError::lowering(key, need.atoms.as_slice()))?;
    // Functions retain malformed rows for the effect checker. Reject them on other
    // signatures here, before alias recovery or member lowering can lose the row.
    let view = low.view();
    if !view.cfg_out() && !view.types.is_empty()
        && view.head_opt(head::SYNTAX) != Some(u32::from(u16::from(parser::SyntaxKind::FN)))
    {
        let krate = names.crate_of(key).ok_or(HeadError::NoText(key))?;
        let effects = effect_edition(names.blaze_edition(krate));
        if let Some((error, range)) = pointer_row_error(&view, effects).map_err(|why| HeadError::item(key, why))? {
            return Err(HeadError::item(key, Why::Program(format!("{error}").into_boxed_str(), range)));
        }
    }
    Ok(low)
}

/// Repeat these reads even when reusing a lowering. They can record dependencies or
/// report a missing source, independently of the parser.
fn signature_settings<'n, S: NamesSource<'n>>(names: S, key: LibKey) -> Result<(CrateCfg<'n>, blaze_surface::Edition, parser::Extensions), HeadError> {
    let krate = names.crate_of(key).ok_or(HeadError::NoText(key))?;
    // Over records a crate with no items record has no atoms and no edition: the source filed
    // why (`source::SourceError::NoRecord`), and the item has no text to lower.
    let atoms = names.cfg_atoms(krate).ok_or(HeadError::NoText(key))?;
    let cfg = CrateCfg::of(names, krate, atoms);
    let edition = names.edition_of(krate).ok_or(HeadError::NoText(key))?;
    let extensions = super::body_host::item_extensions(names, krate, key);
    Ok((cfg, edition, extensions))
}

/// Lowers `text` into a short-lived scratch `blaze_mem::Frame` (zero `Global` allocations for
/// lowering columns and temporary machine stacks) and passes its `ZirBodyView` to `f`.
pub(super) fn with_lowered<'n, S: super::source::NamesSource<'n>, R>(
    names: S,
    key: LibKey,
    text: &'n str,
    f: impl FnOnce(&ZirBodyView<'_>) -> R,
) -> Result<R, HeadError> {
    with_lowered_in_context(names, key, text, blaze_zir::body::ItemContext::TopLevel, f)
}

fn pointer_marks(
    view: &ZirBodyView<'_>,
    edition: blaze_effects::EffectEdition,
    pure: bool,
    effects: Option<lf::RowIdx>,
) -> Result<blaze_effects::ItemRow, Why> {
    let mut pointer = blaze_effects::MarksReader::for_edition(edition);
    if pure {
        pointer.read_sig_pure();
    }
    if let Some(row) = effects {
        let _base = read_effect_row(view, view.effect_row(row)?, &mut pointer)?;
    }
    Ok(pointer.finish())
}

/// Concrete aliases and defaults carry bounds resolved in their defining module.
/// A parameter target already persists its index in the alias's portable type.
/// Follow explicit arguments in the caller's scope, descending one written type per step.
fn pointer_bound<'n, S: NamesSource<'n>>(
    b: &Builder<'_, Maps, S>,
    tys: tc::PTys<'_>,
    env: &Env<'_>,
    v: &ZirBodyView<'_>,
    mut tid: lf::TypeId,
    edition: blaze_effects::EffectEdition,
) -> Result<Option<blaze_effects::EffectSet>, Why> {
    use crate::resolve::{Kind, Ns};
    'resolve: for _ in 0..v.types.len() {
        let written = v.ty(tid)?;
        if let lf::TypeRef::FnPtr { pure, effects, .. } = written
            && (pure || effects.is_some())
            && let blaze_effects::ItemRow::Declared(blaze_effects::Declared::Bound(bound)) =
                pointer_marks(v, edition, pure, effects)?
        {
            return Ok(Some(bound));
        }
        let lf::TypeRef::Path(path) = written else { return Ok(None) };
        let (abs, texts, segments, site) = super::types::path_texts(v, path)?;
        if segments.first().is_some_and(|s| s.kind == lf::SegKind::Anchor)
            || (!abs && texts.first() == Some(&"Self"))
        {
            return Ok(None);
        }
        let target = b.resolve_at(env, v, path, abs, &texts, Ns::Type, site)?;
        if target.kind != Kind::TypeAlias || usize::try_from(target.consumed) != Ok(texts.len()) {
            return Ok(None);
        }
        if let Some((_, ty)) = b.heads.alias(target.key).flatten()
            && let Some(&PNode::Param(mut slot)) = tys.get(ty)
            && let Some(seg) = segments.last().filter(|s| s.has_args)
        {
            for &row in v.rows(seg.args)? {
                match lf::GenericArg::decode(row)? {
                    lf::GenericArg::Type(t) if slot == 0 => {
                        tid = t;
                        continue 'resolve;
                    }
                    lf::GenericArg::Const(_) if slot == 0 => return Ok(None),
                    lf::GenericArg::Type(_) | lf::GenericArg::Const(_) => slot -= 1,
                    lf::GenericArg::Lifetime(_) | lf::GenericArg::AssocType { .. }
                    | lf::GenericArg::AssocConst { .. } | lf::GenericArg::AssocBound { .. } => {}
                }
            }
        }
        return Ok(b.heads.alias_effects.get(&target.key).copied());
    }
    Err(Why::Unsupported("cyclic callback type argument", v.site(v.type_range(tid)?)?))
}

/// A pointer's bound never changes the effects of its enclosing function.
/// Both signature and body lowering can introduce nested pointer types.
pub(super) fn pointer_row_error(
    view: &ZirBodyView<'_>,
    edition: blaze_effects::EffectEdition,
) -> Result<Option<(blaze_effects::MarkError, Range)>, Why> {
    if !edition.forbids_capability_effects() {
        return Ok(None);
    }
    for index in 0..view.types.len() {
        let index = u32::try_from(index)
            .map_err(|_| Why::Unsupported("type index out of range", Range::new(0, 0)))?;
        if let lf::TypeRef::FnPtr { effects: Some(row), pure, .. } = view.ty(lf::TypeId(index))? {
            if let blaze_effects::ItemRow::Malformed(error) = pointer_marks(view, edition, pure, Some(row))? {
                return Ok(Some((error, view.site(view.row_range(row.0)?)?)));
            }
        }
    }
    Ok(None)
}

/// Function heads, pointer types and closure expressions share the same row vocabulary and bounds.
pub(super) fn read_effect_row(
    v: &ZirBodyView<'_>,
    row_ref: lf::EffectRowRef,
    effect_marks: &mut blaze_effects::MarksReader,
) -> Result<Option<blaze_effects::EffectSet>, Why> {
    let mut concrete = blaze_effects::EffectSet::PURE;
    let mut has_row_var = row_ref.is_var;
    let mut error = None;
    for &row_node in v.rows(row_ref.entries)? {
        let entry = v.effect_entry(row_node)?;
        match entry.kind {
            lf::EffectEntryKind::RowVar => has_row_var = true,
            lf::EffectEntryKind::Concrete => {
                use blaze_effects::EffectSet;
                use blaze_zir::body::machine::CapabilityWord;

                let word = v.name_text(entry.name)?.trim();
                let effect = match CapabilityWord::parse(word) {
                    Some(CapabilityWord::Alloc) => Some(EffectSet::ALLOC),
                    Some(CapabilityWord::Fs) => Some(EffectSet::FS),
                    Some(CapabilityWord::Net) => Some(EffectSet::NET),
                    None => EffectSet::from_row_word(word),
                };
                let Some(bit) = effect else {
                    error = Some(blaze_effects::MarkError::UnknownWord);
                    break;
                };
                if blaze_effects::EffectSet::contains(concrete, bit) {
                    error = Some(blaze_effects::MarkError::RepeatedWord);
                    break;
                }
                concrete = concrete.union(bit);
            }
        }
    }
    match error {
        Some(e) => effect_marks.read_sig_error(e),
        None if row_ref.is_slash => effect_marks.read_slash_effect_row(concrete, has_row_var),
        None => effect_marks.read_sig_effect_row(concrete, has_row_var),
    }
    Ok((error.is_none() && has_row_var).then_some(concrete))
}

fn signature_capability(view: &ZirBodyView<'_>) -> Result<Option<Range>, Why> {
    for diag in view.diags() {
        let diag = diag?;
        if diag.kind == lf::DiagKind::CapabilityInEffectRow {
            return Ok(Some(view.site(diag.range)?));
        }
    }
    Ok(None)
}

/// Body lowering skips signature rows. Recover the offending word only on the
/// error path, including when the malformed mark came from a frozen head.
#[cold]
pub(super) fn capability_effect_span<'n, S: NamesSource<'n>>(
    names: S,
    head: &FnHead<'n>,
) -> Result<Option<Range>, HeadError> {
    let context = if matches!(head.self_, SelfTy::Trait(_)) {
        blaze_zir::body::ItemContext::Trait
    } else {
        blaze_zir::body::ItemContext::TopLevel
    };
    with_lowered_in_context(names, head.lib, head.text, context, signature_capability)?
        .map_err(|why| HeadError::item(head.lib, why))
}

/// [`with_lowered`] in an explicit [`blaze_zir::body::ItemContext`] (e.g. `ItemContext::Trait` for
/// trait members so Rust 2015 anonymous method parameters parse as types).
pub(super) fn with_lowered_in_context<'n, S: super::source::NamesSource<'n>, R>(
    names: S,
    key: LibKey,
    text: &'n str,
    context: blaze_zir::body::ItemContext,
    f: impl FnOnce(&ZirBodyView<'_>) -> R,
) -> Result<R, HeadError> {
    blaze_mem::frame::task(blaze_mem::Tag::Parse, |frame| {
        let erased = blaze_own::Erased::new(frame);
        let low = lower_in_with_scratch(names, key, text, context, erased.handle(), erased.handle())?;
        Ok(f(&low.view()))
    })
}

/// Lowers `text` using a reusable scratch `Frame` rolled back via `Frame::scope`, avoiding
/// per-item `blaze_mem::frame::task` reserve/reset churn across member loops.
fn with_lowered_in<'n, S: super::source::NamesSource<'n>, R>(
    scratch: &mut Option<blaze_mem::Frame>,
    names: S,
    key: LibKey,
    text: &'n str,
    context: blaze_zir::body::ItemContext,
    f: impl FnOnce(&ZirBodyView<'_>) -> R,
) -> Result<R, HeadError> {
    if scratch.is_none() {
        if let Ok(frame) = blaze_mem::Frame::new(blaze_mem::Tag::Parse) {
            *scratch = Some(frame);
        }
    }
    if let Some(frame) = scratch.as_mut() {
        frame.scope(|frame| {
            let erased = blaze_own::Erased::new(frame);
            let low = lower_in_with_scratch(names, key, text, context, erased.handle(), erased.handle())?;
            Ok(f(&low.view()))
        })
    } else {
        with_lowered_in_context(names, key, text, context, f)
    }
}

/// A member of a trait or an impl: its name, kind and text, as the names library lists it.
struct Member<'n> {
    lib: LibKey,
    name: &'n str,
    detail: ItemDetail,
    text: &'n str,
    /// The macro call in the container's body whose expansion it is in (its tokens' marks are
    /// that expansion's: front2 item_site.rs `member_marks`).
    written_by: Option<LibKey>,
    /// True when `text` is synthesized inline (e.g. a trait-delegation forwarding method).
    text_inline: bool,
}

impl Member<'_> {
    /// Records the signature read for a function member before lowering its text:
    /// `NameCell::Members` (`blaze-scope/src/names_cells.rs` `members_digest`) intentionally
    /// skips `member.text` for `ItemKind::Function` so body edits do not invalidate `Members`,
    /// relying on every head lowerer that parses a function member's text to record its
    /// signature (`TableRead::Signature` or `NameCell::Expansion` when macro-written; rule 21).
    #[inline]
    fn record_signature_if_fn<'n, S: super::source::NamesSource<'n>>(&self, names: S) {
        if matches!(self.detail, ItemDetail::Fn { .. }) {
            names.read_member_signature(self.lib, self.written_by);
        }
    }
}

/// The members of trait or impl `key` from `Names::members`: those written in its body and
/// those a macro call there expands to (core's `impl u32 { uint_impl! { .. } }`), one list.
fn members<'a, 'n, S: super::source::NamesSource<'n>>(names: S, key: LibKey) -> Result<Guarded<'a, CapVec<Member<'n>>>, HeadError>
using alloc: Alloc<'a>
{
    names.crate_of(key).ok_or(HeadError::NoText(key))?;
    if !names.has_text(key) {
        return Err(HeadError::NoText(key));
    }
    let mut out = guard(CapVec::new(), alloc);
    // A member of a kind whose detail the source cannot give (over records: one that holds
    // ranges of its text; the source filed the gap).
    let mut no_detail = false;
    // A container with no member has no row in the library's members table.
    names.each_member(key, &mut |m| {
        // The call itself: its expansion's members are listed beside it (`written_by`).
        if m.kind == blaze_surface::ItemKind::MacroCall {
            return;
        }
        match m.detail {
            Some(detail) => with alloc = alloc {
                out.0.push(Member { lib: m.key, name: m.name.unwrap_or(""), detail, text: m.text, written_by: m.written_by, text_inline: false });
            },
            None => {
                names.gap("a member's outline detail beyond its kind (heads.rs: members)", Some(m.key));
                no_detail = true;
            }
        }
    });
    if no_detail {
        return Err(HeadError::NoText(key));
    }
    Ok(out)
}

/// Counts of persistent head tables captured at the start of a body check over a stretch-reused
/// [`Store`], used by [`Store::end_body_reuse`] to detect whether any body-local lowering added
/// rows outside the surgically cleaned fn/static/pred tables.
#[derive(Clone, Copy, Debug)]
pub(super) struct ReuseSnapshot {
    opaques: usize,
    adts: usize,
    impls: usize,
    trait_defs: usize,
    aliases: usize,
    trait_aliases: usize,
}

/// Whether a stretch-reused [`Store`] remains clean after checking a body or must be dropped and
/// its heads frame reset before the next body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ReuseStatus {
    Clean,
    Tainted,
}

#[derive(Clone, Copy)]
enum DefaultEntry {
    None,
    Inherited(ItemKey),
    Written(lf::TypeId, lf::ConstIdx),
}

impl<'n> Store<'n> {
    /// Per-body scratch allocator (`BODY_SCRATCH` during stretch reuse; equal to `tys.alloc()`
    /// for standalone stores). Use for temporary worklists, lowerings, and checker arenas; keep
    /// persistent head-table rows on `self.tys.alloc()`.
    #[inline]
    pub fn work_alloc(&self) -> Alloc<'static> {
        self.work
    }

    /// Runs `f` with this store's reusable parse scratch `Frame` rolled back via `Frame::scope`
    /// on return, avoiding per-item `blaze_mem::frame::task` reserve/reset churn.
    fn with_parse_scratch<R>(&self, f: impl FnOnce(&blaze_mem::Frame) -> R) -> R {
        if let Ok(mut slot) = self.parse_scratch.try_borrow_mut() {
            if slot.is_none() {
                if let Ok(frame) = blaze_mem::Frame::new(blaze_mem::Tag::Parse) {
                    *slot = Some(frame);
                }
            }
            if let Some(frame) = slot.as_mut() {
                return frame.scope(f);
            }
        }
        blaze_mem::frame::task(blaze_mem::Tag::Parse, f)
    }

    fn take_parse_scratch(&self) -> Option<blaze_mem::Frame> {
        self.parse_scratch.try_borrow_mut().ok().and_then(|mut slot| slot.take())
    }

    fn put_parse_scratch(&self, frame: Option<blaze_mem::Frame>) {
        if let Some(frame) = frame {
            if let Ok(mut slot) = self.parse_scratch.try_borrow_mut() {
                if slot.is_none() {
                    *slot = Some(frame);
                }
            }
        }
    }

    /// One item's signature lowered from `text` into `alloc` using this store's reusable scratch
    /// frame (zero `blaze_mem::frame::task` churn).
    fn lower_alloc_here<S: super::source::NamesSource<'n>>(&self, names: S, key: LibKey, text: &'n str, alloc: Alloc<'static>) -> Result<ZirBody<'static, 'n>, HeadError> {
        self.lower_alloc_in_context_here(names, key, text, blaze_zir::body::ItemContext::TopLevel, alloc)
    }

    fn lower_alloc_in_context_here<S: super::source::NamesSource<'n>>(
        &self,
        names: S,
        key: LibKey,
        text: &'n str,
        context: blaze_zir::body::ItemContext,
        alloc: Alloc<'static>,
    ) -> Result<ZirBody<'static, 'n>, HeadError> {
        self.with_parse_scratch(|frame| {
            let scratch = blaze_own::Erased::new(frame);
            lower_in_with_scratch(names, key, text, context, alloc, scratch.handle())
        })
    }

    /// An empty store; `sized` is the program's `#[lang = "sized"]` trait (none in a
    /// `no_core` rung that declares none).
    /// `frame` is the command's ([`super::Front2::frame`]), where bodies' local items are kept.
    /// `alloc` is the check's allocator, handed down from the program's entry: the tables are
    /// in it, and `tys.alloc()` gives it to everything the store keeps for the check.
    pub fn new(sized: Option<LibKey>, frame: &'n blaze_mem::Frame, alloc: Alloc<'static>) -> Store<'n> {
        let (tys, stable_tys_error) = match super::rows::stable_tys(alloc) {
            Ok(tys) => (tys, None),
            // Keep an empty allocation owner for cleanup. Head creation and import
            // must report the original refusal before using the table.
            Err(error) => (PortableTys::new_in(alloc), Some(Box::new(error))),
        };
        Store {
            method_views: super::borrows::LocalMethodViews::new(alloc),
            freeze_consts: None,
            tys,
            stable_tys_error,
            work: alloc,
            maps: Maps::new_in(alloc),
            where_const_answers: Rows::new_in(alloc),
            where_const_pending: core::cell::RefCell::new(OwnedVec::new_in(alloc)),
            lint_reads: core::cell::RefCell::new(None),
            where_const_owners: Rows::new_in(alloc),
            adts: Rows::new_in(alloc),
            variant_non_exhaustive: Rows::new_in(alloc),
            auto_copy_pub: Rows::new_in(alloc),
            hot_state: Rows::new_in(alloc),
            adt_declarations: Rows::new_in(alloc),
            field_defaults: Rows::new_in(alloc),
            impls: Rows::new_in(alloc),
            provisional_impls: Rows::new_in(alloc),
            provisional_used: core::cell::RefCell::new(OwnedVec::new_in(alloc)),
            active_consts: core::cell::RefCell::new(OwnedVec::new_in(alloc)),
            fns: Rows::new_in(alloc),
            parametric: Rows::new_in(alloc),
            regions: super::head_record::RegionTable::new_in(alloc),
            region_gaps: Rows::new_in(alloc),
            container_regions: Rows::new_in(alloc),
            container_scopes: Rows::new_in(alloc),
            trait_inherits: Rows::new_in(alloc),
            trait_inherit_refusals: Rows::new_in(alloc),
            preds: Rows::new_in(alloc),
            sized,
            from_trait: core::cell::Cell::new(None),
            alloc_shims: core::cell::Cell::new([None; 6]),
            pointers: super::receiver::Pointers::NOT_LOOKED_UP,
            trait_defs: PartialTraitDefCache::new_in(alloc),
            fn_gaps: Rows::new_in(alloc),
            gat_const_params: Rows::new_in(alloc),
            member_frames: Rows::new_in(alloc),
            const_waits: Rows::new_in(alloc),
            ctors: Ctors { signatures: Rows::new_in(alloc), counts: Rows::new_in(alloc), tuples: Rows::new_in(alloc) },
            statics: Rows::new_in(alloc),
            opaques: Rows::new_in(alloc),
            rpitit_traits: Rows::new_in(alloc),
            rpitit_defaults: Rows::new_in(alloc),
            rpitit_impls: Rows::new_in(alloc),
            hidden: super::opaque_auto::HiddenTable::new_in(alloc),
            locals: super::locals::Locals::new(frame, alloc),
            anon_marks: HashMap::new_in(frame),
            lives: super::lifetimes::Lives::new_in(alloc),
            sources: None,
            prepared: None,
            reads: super::body_reads::Digests::new_in(alloc),
            closures: super::foreign_closures::ClosureRows::new_in(alloc),
            type_misses: Rows::new_in(alloc),
            cost: None,
            round_watch: None,
            goals: None,
            goal_hits: OwnedVec::new_in(alloc),
            trace: None,
            traced: None,
            more_needs: Covariant::new(CapVec::new(), alloc),
            inferred_outputs: HashMap::new_in(alloc),
            inferring_output_stack: OwnedVec::new_in(alloc),
            inferred_output_wanted: None,
            inferred_output_cycle: None,
            inline_for_probe: false,
            inline_for_ran: false,
            seeds: None,
            seed_error: None,
            // `First` until `All` is proven on clap-root: under `All`, clap's `Cmd` was refused
            // with a cycle among core's `Iterator`, `Rev`, `DoubleEndedIterator`,
            // `ExactSizeIterator`, `FnMut`, `TrustedRandomAccessNoCoerce` (lane FL, 2026-11-17;
            // not reproduced by head_tests.rs `traits_naming_each_other_are_made_under_both_
            // strategies` nor by the cost test's real core).
            needs: NeedsMet::First,
            lowered: 0,
            imported: core::cell::Cell::new(0),
            asks: super::asks::Asks::Again,
            asked: core::cell::RefCell::new(blaze_ask::Counts::default()),
            gate: core::cell::RefCell::new(super::asks::Gate::Off),
            stretch_facts: None,
            stretch_facts_crate: None,
            seed_on_ensure: true,
            parse_scratch: core::cell::RefCell::new(None),
            round_scratch: None,
            borrow_scratch: None,
        }
    }

    /// Resets the store to the exact initial state of [`Store::new`] while retaining bounded
    /// backing allocations (the `Box<Store>`, `PortableTys` columns/index, `Rows` first segments
    /// and index maps) so repeated per-cell freezes avoid re-allocating them.
    pub fn reset(&mut self, sized: Option<LibKey>, pointers: super::receiver::Pointers) {
        let heads_alloc = self.tys.alloc();
        let Store {
            freeze_consts,
            method_views,
            stable_tys_error: _,
            tys, work, maps, where_const_answers, where_const_pending, lint_reads, where_const_owners,
            adts, variant_non_exhaustive, auto_copy_pub, hot_state, adt_declarations, field_defaults,
            impls, provisional_impls, provisional_used, active_consts, fns, parametric,
            regions, region_gaps, container_regions, container_scopes, trait_inherits, trait_inherit_refusals, preds,
            sized: sized_slot, from_trait, alloc_shims, pointers: pointers_slot,
            trait_defs, fn_gaps, gat_const_params, member_frames, const_waits,
            ctors, statics, opaques, rpitit_traits, rpitit_defaults, rpitit_impls, hidden,
            locals, anon_marks, lives, sources, prepared, reads, closures, type_misses,
            cost, round_watch, goals, goal_hits, trace, traced, more_needs,
            inferred_outputs, inferring_output_stack, inferred_output_wanted, inferred_output_cycle,
            inline_for_probe, inline_for_ran, needs, seeds, seed_error, lowered, imported,
            asks, asked, gate, stretch_facts, stretch_facts_crate, seed_on_ensure,
            parse_scratch, round_scratch, borrow_scratch,
        } = self;
        *freeze_consts = None;
        method_views.clear();
        *stretch_facts = None;
        *stretch_facts_crate = None;
        *seed_on_ensure = true;
        if let Some(frame) = parse_scratch.get_mut().as_mut() {
            frame.reset();
        }
        for frame in [round_scratch, borrow_scratch].into_iter().filter_map(Option::as_mut) {
            frame.reset();
            frame.trim(8 << 20);
        }
        *work = heads_alloc;
        tys.clear();
        maps.clear();
        where_const_answers.clear();
        where_const_pending.get_mut().clear();
        *lint_reads.get_mut() = None;
        where_const_owners.clear();
        adts.clear();
        variant_non_exhaustive.clear();
        auto_copy_pub.clear();
        hot_state.clear();
        adt_declarations.clear();
        field_defaults.clear();
        impls.clear();
        provisional_impls.clear();
        provisional_used.get_mut().clear();
        active_consts.get_mut().clear();
        fns.clear();
        parametric.clear();
        regions.clear();
        region_gaps.clear();
        container_regions.clear();
        container_scopes.clear();
        trait_inherits.clear();
        trait_inherit_refusals.clear();
        preds.clear();
        *sized_slot = sized;
        from_trait.set(None);
        alloc_shims.set([None; 6]);
        *pointers_slot = pointers;
        trait_defs.clear();
        fn_gaps.clear();
        gat_const_params.clear();
        member_frames.clear();
        const_waits.clear();
        ctors.clear();
        statics.clear();
        opaques.clear();
        rpitit_traits.clear();
        rpitit_defaults.clear();
        rpitit_impls.clear();
        hidden.clear();
        locals.clear();
        anon_marks.clear();
        lives.clear();
        *sources = None;
        *prepared = None;
        reads.clear();
        closures.clear();
        type_misses.clear();
        *cost = None;
        *round_watch = None;
        *goals = None;
        goal_hits.clear();
        *trace = None;
        *traced = None;
        more_needs.clear();
        inferred_outputs.clear();
        inferring_output_stack.clear();
        *inferred_output_wanted = None;
        *inferred_output_cycle = None;
        *inline_for_probe = false;
        *inline_for_ran = false;
        *needs = NeedsMet::First;
        *seeds = None;
        *seed_error = None;
        *lowered = 0;
        imported.set(0);
        *asks = super::asks::Asks::Again;
        *asked.get_mut() = blaze_ask::Counts::default();
        *gate.get_mut() = super::asks::Gate::Off;
    }

    /// Rebinds every per-body field on [`Store`], [`Maps`], and [`Keys`] to `work` (the body's
    /// resettable scratch frame) before checking a body over a stretch-reused store, leaving
    /// persistent head tables in `self.tys.alloc()`.
    pub(super) fn begin_body_reuse(&mut self, work: Alloc<'static>, keys: &mut Keys) -> ReuseSnapshot {
        let snapshot = ReuseSnapshot {
            opaques: self.opaques.len(),
            adts: self.adts.len(),
            impls: self.impls.len(),
            trait_defs: self.trait_defs.len(),
            aliases: self.maps.aliases.len(),
            trait_aliases: self.maps.trait_aliases.len(),
        };
        self.work = work;
        self.maps.rebind_body(work);
        keys.begin_body_reuse(work);
        self.locals.begin_body_reuse(work);
        self.rebind_body(work);
        snapshot
    }

    /// Entry and exit must replace the same tables before the old arena is reset.
    fn rebind_body(&mut self, work: Alloc<'static>) {
        self.where_const_answers = Rows::new_in(work);
        *self.where_const_pending.get_mut() = OwnedVec::new_in(work);
        self.auto_copy_pub = Rows::new_in(work);
        self.hot_state = Rows::new_in(work);
        self.provisional_impls = Rows::new_in(work);
        *self.provisional_used.get_mut() = OwnedVec::new_in(work);
        *self.active_consts.get_mut() = OwnedVec::new_in(work);
        self.from_trait.set(None);
        self.alloc_shims.set([None; 6]);
        self.const_waits = Rows::new_in(work);
        self.hidden = super::opaque_auto::HiddenTable::new_in(work);
        self.anon_marks.clear();
        self.reads = super::body_reads::Digests::new_in(work);
        self.closures = super::foreign_closures::ClosureRows::new_in(work);
        self.cost = None;
        self.round_watch = None;
        self.goals = None;
        self.goal_hits = OwnedVec::new_in(work);
        self.trace = None;
        self.traced = None;
        self.more_needs = Covariant::new(CapVec::new(), work);
        self.inferred_outputs = HashMap::new_in(work);
        self.inferring_output_stack = OwnedVec::new_in(work);
        self.inferred_output_wanted = None;
        self.inferred_output_cycle = None;
        self.inline_for_probe = false;
        self.inline_for_ran = false;
        self.sources = None;
        self.seeds = None;
        self.seed_error = None;
        self.lowered = 0;
        self.imported.set(0);
        self.asks = super::asks::Asks::Again;
        *self.asked.get_mut() = blaze_ask::Counts::default();
        *self.gate.get_mut() = super::asks::Gate::Off;
    }

    /// Inspects hard-taint conditions, surgically removes body-local keys filed during the body
    /// check, and swaps every per-body field back to a zero-capacity shell in `self.tys.alloc()`
    /// so zero bytes of `HEADS_STRETCH_FRAME` are spent on per-body fields and zero pointers into
    /// `work` survive `scratch.reset()`.
    pub(super) fn end_body_reuse(&mut self, snapshot: ReuseSnapshot, keys: &mut Keys) -> ReuseStatus {
        let heads_alloc = self.tys.alloc();
        for frame in [&mut self.round_scratch, &mut self.borrow_scratch].into_iter().filter_map(Option::as_mut) {
            frame.reset();
            frame.trim(8 << 20);
        }
        let lowered_non_fn = self.lowered > 0
            && (self.seeds.is_none()
                || self.opaques.len() != snapshot.opaques
                || self.adts.len() != snapshot.adts
                || self.impls.len() != snapshot.impls
                || self.trait_defs.len() != snapshot.trait_defs
                || self.maps.aliases.len() != snapshot.aliases
                || self.maps.trait_aliases.len() != snapshot.trait_aliases);
        let maps_tainted = self.maps.end_body_reuse(heads_alloc);
        let tainted = maps_tainted
            || self.seed_error.is_some()
            || !self.anon_marks.is_empty()
            || !self.where_const_answers.is_empty()
            || !self.where_const_pending.get_mut().is_empty()
            || !self.provisional_impls.is_empty()
            || !self.const_waits.is_empty()
            || self.inline_for_ran
            || lowered_non_fn;
        for ck in keys.local_keys() {
            self.fns.remove(&ck);
            self.fn_gaps.remove(&ck);
            self.statics.remove(&ck);
            self.preds.remove(&ck);
            self.type_misses.remove(&ck);
            self.region_gaps.remove(&ck);
            if let Some(super::keys::Origin::Item(lib)) = keys.origin(ck) {
                self.maps.const_params.remove(lib);
            }
        }
        keys.end_body_reuse(heads_alloc);
        self.locals.end_body_reuse(heads_alloc);
        self.rebind_body(heads_alloc);
        self.work = heads_alloc;
        if tainted { ReuseStatus::Tainted } else { ReuseStatus::Clean }
    }

    /// The frame impl `ck`'s member fns are made in, kept when its head was made (head
    /// records carry it, form 9).
    pub fn member_frame(&self, ck: ItemKey) -> Option<&MemberFrame> {
        self.member_frames.get(&ck)
    }

    fn record_where_const_owners(&self, owner: Want, clauses: &[PClause]) -> Result<(), RowsError> {
        for c in clauses {
            if let PClause::Const { cond, .. } = *c {
                self.where_const_owners.insert(cond, owner)?;
            }
        }
        Ok(())
    }

    fn where_const_member_name(k: usize, site: Option<super::anon::HeadSite<'_>>, alloc: Alloc<'static>) -> Guarded<'static, CapString> {
        match site {
            Some(s) => format_scratch(alloc, format_args!("where const {k} @{}:{}:{}", s.line, s.col, s.file.unwrap_or(""))),
            None => format_scratch(alloc, format_args!("where const {k}")),
        }
    }

    fn field_default_member_name(
        vi: usize,
        j: usize,
        ty_text: &str,
        value_text: &str,
        site: Option<super::anon::HeadSite<'_>>,
        alloc: Alloc<'static>,
    ) -> Covariant<'static, CapString> {
        field_default_name(vi, j, field_default_text(ty_text, value_text, site, alloc).as_str(), alloc)
    }

    fn record_default_member_name(
        owner: LibKey,
        j: usize,
        ty_text: &str,
        value_text: &str,
        site: Option<super::anon::HeadSite<'_>>,
        alloc: Alloc<'static>,
    ) -> Guarded<'static, CapString> {
        match site {
            Some(s) => format_scratch(alloc, format_args!("record default {owner:x} {j}: {ty_text} = {value_text} @{}:{}:{}", s.line, s.col, s.file.unwrap_or(""))),
            None => format_scratch(alloc, format_args!("record default {owner:x} {j}: {ty_text} = {value_text}")),
        }
    }

    fn owner_item_marks<S: NamesSource<'n>>(&self, names: S, item: LibKey, owner_text: &'n str) -> Option<TextMarks<'n>> {
        if names.seeded_text_of(item).is_some() {
            return self.marks(names, item, owner_text).ok().flatten();
        }
        let (container, _) = names.member_owner(item)?;
        let mut found = None;
        names.each_member(container, &mut |m| {
            if found.is_none() && m.key == item {
                found = m.name.map(|name| (name, m.kind, m.text));
            }
        });
        let (name, kind, text) = found?;
        super::item_site::head_marks(names, container, name, kind, text).ok().flatten()
    }

    /// A condition assumes the owner's clauses except its own obligation.
    fn condition_preds(scope: Scope, clauses: &[PClause], key: ItemKey) -> Preds {
        let mut preds = Preds::new_in(scope);
        for &c in clauses {
            if !matches!(c, PClause::Const { cond, .. } if cond == key) {
                preds.push(c, hreg::Src::Derived);
            }
        }
        preds
    }

    /// Lowers every `where const { COND }` collected in `preds.conds` into a `PClause::Const`
    /// clause + synthetic `bool`-returning constant `FnHead` in `fns` so `World::const_holds`
    /// can evaluate the condition at arbitrary ground generic arguments.
    /// Takes individual store fields so callers can invoke it while a `Builder` borrows `self.maps`.
    #[expect(clippy::too_many_arguments, reason = "owner item head context for synthetic const fn")]
    fn file_where_consts<S: NamesSource<'n>>(
        names: S,
        tys: &mut PortableTys<'static>,
        locals: &super::locals::Locals<'n>,
        anon_marks: &mut super::anon::Columns<'n>,
        fns: &Rows<ItemKey, FnHead<'n>>,
        preds_table: &Rows<ItemKey, Preds>,
        owner_ck: ItemKey,
        lib: LibKey,
        owner: Option<(LibKey, &'n str)>,
        marks: Option<TextMarks<'_>>,
        module: LibKey,
        v: &ZirBodyView<'_>,
        env: &Env<'_>,
        bounds: &[ParamBound],
        total_generics: u32,
        keys: &Keys,
        preds: &mut Preds,
    ) -> Result<Guarded<'static, CapVec<(ItemKey, super::anon::HeadOwner, u32)>>, Why> {
        let alloc = tys.alloc();
        if preds.conds.is_empty() {
            return Ok(guard(CapVec::new(), alloc));
        }
        let bool_ty = intern(tys, PNode::Bool)?;
        let args = params(tys, 0, total_generics, env.consts)?;
        let conds = core::mem::replace(&mut preds.conds, OwnedVec::new_in(alloc));
        let mut made = with alloc = alloc {
            guard(CapVec::with_capacity(conds.len()), alloc)
        };
        let mut anons = guard(CapVec::new(), alloc);
        let prefix_usize = "const _: bool = ".len();
        let prefix = u32::try_from(prefix_usize).ok();
        let owner_pair = owner.or_else(|| super::locals::owner_scanned_text(names, lib).map(|t| (lib, t)));
        for (k, &cond) in conds.iter().enumerate() {
            let at = v.const_range(cond)?;
            let r = v.site(at)?;
            let written = v.text_at(at)?.trim();
            let body_expr = match written.strip_prefix("const") {
                Some(rest) => rest.trim_start(),
                None => written,
            };
            let located = owner_pair.and_then(|(owner_item, owner_text)| {
                blaze_scope::expansion_origins::offset_in(owner_text, body_expr).map(|offset| (owner_item, offset))
            });
            let site = located.and_then(|(owner_item, offset)| super::anon::head_site_of(names, owner_item, offset, body_expr));
            let member_name = Self::where_const_member_name(k, site, alloc);
            let cond_key = keys
                .member(owner_ck, MemberKind::Anon, member_name.0.as_str())
                .map_err(|error| member_key_why(lib, error, r))?;
            let decl = format_scratch(alloc, format_args!("const _: bool = {body_expr};"));
            let text: &'n str = locals.keep_text(decl.0.as_str());
            super::anon::file_parts_marks(anon_marks, cond_key, text, marks, &[(prefix_usize, body_expr)], alloc)
                .map_err(|e| Why::Program(format_scratch(alloc, format_args!("{e}")).0.as_str().into(), r))?;
            if let (Some((owner_item, offset)), Some(prefix)) = (located, prefix) {
                if blaze_zir::nested::may_write_block(body_expr) {
                    if let Ok(len) = u32::try_from(body_expr.len()) {
                        with alloc = alloc {
                            anons.0.push((cond_key, super::anon::HeadOwner { item: owner_item, offset, len, expansion: None }, prefix));
                        }
                    }
                }
            }
            preds.push(PClause::Const { cond: cond_key, args }, super::heads_regions::Src::Derived);
            with alloc = alloc {
                made.0.push((cond_key, text));
            }
        }
        for &(cond_key, text) in made.0.iter() {
            preds_table.insert(cond_key, Self::condition_preds(preds.scope.clone_in(alloc), &preds.clauses, cond_key))?;
            fns.insert(cond_key, FnHead {
                own: total_generics,
                params: OwnedVec::from_slice_in(env.params, alloc),
                consts: OwnedVec::from_slice_in(env.consts, alloc),
                bounds: OwnedVec::from_slice_in(bounds, alloc),
                self_: env.self_,
                self_assoc: OwnedVec::from_slice_in(env.self_assoc, alloc),
                ..FnHead::inline_const(lib, text, module, bool_ty, alloc)
            })?;
        }
        Ok(anons)
    }

    /// Reconstructs the synthetic `FnHead` + `Preds` for a `where const` condition key whose
    /// owning item's head was imported from a frozen `HeadRecord` (which carries `PClause::Const`
    /// in its predicates without duplicating the synthetic `const _: bool = ...;` fn head).
    pub(super) fn ensure_where_const_head<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, cond: ItemKey) -> Result<bool, HeadError> {
        if self.fns.contains_key(&cond) {
            return Ok(true);
        }
        let Some(&owner_want) = self.where_const_owners.get(&cond) else {
            return Ok(false);
        };
        let alloc = self.tys.alloc();
        // Rows stay valid when inserting the reconstructed heads. Borrow the owner's
        // columns directly, materializing only names absent from ADT/trait records.
        let mut names_buf = OwnedVec::new_in(alloc);
        let own_params: &[(Name, u32)];
        let own_consts: &[(u32, PTy)];
        let own_bounds: &[ParamBound];
        let own_assoc: &[(Name, PTy)];
        let clauses: &[PClause];
        let mut lowered_owner = None;
        let (owner_ck, lib, owner_lib, module, text, total_generics, self_) = match owner_want {
            Want::Impl(lib) => {
                let ck = checker_of(lib);
                let Some(it) = names.signature_text_of(lib) else { return Ok(false) };
                let Some(frame) = self.member_frames.get(&ck) else { return Ok(false) };
                let Some(imp) = self.impls.get(&ck) else { return Ok(false) };
                let Some(p) = self.preds.get(&ck) else { return Ok(false) };
                own_params = &frame.params;
                own_consts = &frame.consts;
                own_bounds = &frame.bounds;
                own_assoc = &imp.assoc;
                clauses = &p.clauses;
                (ck, lib, Some(lib), frame.module, it.text, frame.generics, frame.self_)
            }
            Want::Fn(lib) | Want::MemberFn(lib, _) => {
                let fk = if let Want::MemberFn(_, fk) = owner_want { fk } else { checker_of(lib) };
                let Some(f) = self.fns.get(&fk) else { return Ok(false) };
                let Some(p) = self.preds.get(&fk) else { return Ok(false) };
                own_params = &f.params;
                own_consts = &f.consts;
                own_bounds = &f.bounds;
                own_assoc = &f.self_assoc;
                clauses = &p.clauses;
                let owner = if matches!(owner_want, Want::Fn(_)) {
                    Some(lib)
                } else {
                    keys.source_member(names, fk, f.text).map(|(_, m)| m.key)
                };
                (fk, lib, owner, f.module, f.text, f.parent + f.own, f.self_)
            }
            Want::Adt(lib) => {
                let ck = checker_of(lib);
                let Some(it) = names.signature_text_of(lib) else { return Ok(false) };
                let Some(module) = names.home_of(lib) else { return Ok(false) };
                let Some(adt) = self.adts.get(&ck) else { return Ok(false) };
                let Some(p) = self.preds.get(&ck) else { return Ok(false) };
                own_consts = self.maps.const_params.get(&lib).map_or(&[] as &[(u32, PTy)], |cs| cs.as_slice());
                own_bounds = &[];
                own_assoc = &[];
                clauses = &p.clauses;
                let low = self.lower_alloc_here(names, lib, it.text, alloc)?;
                let v = low.view();
                param_names(&v, 0, &mut names_buf, Consts::Keep).map_err(|w| HeadError::item(lib, w))?;
                own_params = &names_buf;
                let self_args = params(&mut self.tys, 0, adt.generics, own_consts).map_err(|w| HeadError::item(lib, w))?;
                let self_ty = intern(&mut self.tys, PNode::Adt(ck, self_args)).map_err(|w| HeadError::item(lib, w))?;
                lowered_owner = Some(low);
                (ck, lib, Some(lib), module, it.text, adt.generics, SelfTy::Ty(self_ty, None))
            }
            Want::Members(lib) => {
                let ck = checker_of(lib);
                let Some(it) = names.signature_text_of(lib) else { return Ok(false) };
                let Some(module) = names.home_of(lib) else { return Ok(false) };
                let Some(tr) = self.maps.traits.get(&lib) else { return Ok(false) };
                let Some(p) = self.preds.get(&ck) else { return Ok(false) };
                own_consts = self.maps.const_params.get(&lib).map_or(&[] as &[(u32, PTy)], |cs| cs.as_slice());
                own_bounds = &[];
                own_assoc = &[];
                clauses = &p.clauses;
                let low = self.lower_alloc_here(names, lib, it.text, alloc)?;
                let v = low.view();
                param_names(&v, 1, &mut names_buf, Consts::Keep).map_err(|w| HeadError::item(lib, w))?;
                own_params = &names_buf;
                lowered_owner = Some(low);
                (ck, lib, Some(lib), module, it.text, tr.generics, SelfTy::Trait(lib))
            }
            Want::Head(_) => return Ok(false),
        };
        let header_off = match owner_want {
            Want::Impl(impl_lib) => names
                .seeded_text_of(impl_lib)
                .and_then(|it| it.impl_header.and_then(|hdr| blaze_scope::expansion_origins::offset_in(it.text, hdr)))
                .unwrap_or(0),
            Want::Fn(_) | Want::MemberFn(..) | Want::Members(_) | Want::Adt(_) | Want::Head(_) => 0,
        };
        let prefix_usize = "const _: bool = ".len();
        let prefix = u32::try_from(prefix_usize).ok();
        let owner_marks = owner_lib.and_then(|oi| self.owner_item_marks(names, oi, text));
        let low = match lowered_owner {
            // Preserve the second lowering's source reads after owner_item_marks.
            Some(low) => signature_settings(names, lib).map(|_| low),
            None => self.lower_alloc_here(names, lib, text, alloc),
        }?;
        let v = low.view();
        let rows = v.rows(v.list(head::WHERE)).map_err(|b| HeadError::item(lib, Why::from(b)))?;
        let bool_ty = intern(&mut self.tys, PNode::Bool).map_err(|w| HeadError::item(lib, w))?;
        let mut k = 0usize;
        for &n in rows {
            let lf::WherePred::Const { cond: c } = lf::WherePred::decode(n).map_err(|b| HeadError::item(lib, Why::from(b)))? else {
                continue;
            };
            let at = v.const_range(c).map_err(|b| HeadError::item(lib, Why::from(b)))?;
            let written = v.text_at(at).map_err(|b| HeadError::item(lib, Why::from(b)))?.trim();
            let body_expr = match written.strip_prefix("const") {
                Some(rest) => rest.trim_start(),
                None => written,
            };
            let offset = blaze_scope::expansion_origins::offset_in(text, body_expr).and_then(|raw_off| raw_off.checked_sub(header_off));
            let site = owner_lib.and_then(|owner_item| offset.and_then(|off| super::anon::head_site_of(names, owner_item, off, body_expr)));
            let member_name = Self::where_const_member_name(k, site, alloc);
            let cond_key = keys.member(owner_ck, MemberKind::Anon, member_name.0.as_str()).map_err(HeadError::key)?;
            k += 1;
            if let (Some(owner_item), Some(offset), Some(prefix)) = (owner_lib, offset, prefix) {
                if blaze_zir::nested::may_write_block(body_expr) {
                    if let Ok(len) = u32::try_from(body_expr.len()) {
                        self.locals.file_head_anon(cond_key, super::anon::HeadOwner { item: owner_item, offset, len, expansion: None }, None, &[], prefix);
                    }
                }
            }
            if self.fns.contains_key(&cond_key) {
                continue;
            }
            let decl_buf = format_scratch(alloc, format_args!("const _: bool = {body_expr};"));
            let decl: &'n str = self.locals.keep_text(decl_buf.0.as_str());
            if let Err(e) = super::anon::file_parts_marks(&mut self.anon_marks, cond_key, decl, owner_marks, &[(prefix_usize, body_expr)], alloc) {
                return Err(HeadError::item(lib, Why::Program(crate::format_covariant(alloc, format_args!("{e}")).as_str().into(), Range::new(0, 0))));
            }
            self.preds.insert(cond_key, Self::condition_preds(Scope::new_in(alloc), clauses, cond_key)).map_err(|e| HeadError::rows(owner_want, e))?;
            self.fns.insert(cond_key, FnHead {
                own: total_generics,
                params: OwnedVec::from_slice_in(own_params, alloc),
                consts: OwnedVec::from_slice_in(own_consts, alloc),
                bounds: OwnedVec::from_slice_in(own_bounds, alloc),
                self_,
                self_assoc: OwnedVec::from_slice_in(own_assoc, alloc),
                ..FnHead::inline_const(lib, decl, module, bool_ty, alloc)
            }).map_err(|e| HeadError::rows(owner_want, e))?;
        }
        Ok(self.fns.contains_key(&cond))
    }

    /// Deterministic non-zero 64-bit owner-scoped defaults tag for structural record type `ti`
    /// inside `owner_ck`, carried through `PortableTys`, `blaze-ty`, and `blaze-solve` so
    /// distinct aliases/types with identical structural schemas keep isolated defaults in
    /// `Store::field_defaults` (`RecordSchema::scoped_defaults_key`).
    pub(super) fn scoped_record_defaults_tag(owner_ck: ItemKey, schema: tc::RecordSchema, ti: u32, alloc: Alloc<'_>) -> u64 {
        let label = format_scratch(alloc, format_args!("record defaults {:016x} #{ti}", schema.0));
        let k = super::keys::member_key_of(owner_ck, MemberKind::Anon, label.0.as_str());
        let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = k.0.to_le_bytes();
        u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]) | 1
    }

    /// Registers `HeadAnon` alignment and remapped hygiene `anon_marks` for a frozen/seeded
    /// inline field default (`text_inline: true`) — both nominal ADT field defaults (keyed under
    /// `checker_of(item)`) and structural record field defaults (keyed under
    /// `RecordSchema::defaults_key()`) — when lowered in a fresh store whose `locals.head_anons`
    /// and `anon_marks` were not populated by `Store::adt` / `Store::register_record_defaults`.
    ///
    /// Returns `Err` if a frozen nominal field default's key disagrees with the current source's
    /// observable placement (e.g. a `line!()` default shifted to another line), refusing to attach
    /// moved coordinates to a stale key.
    pub(super) fn ensure_field_default_site<S: NamesSource<'n>>(&mut self, names: S, item: LibKey, owner: ItemKey, text: &'n str) -> Result<(), Why> {
        if self.locals.head_anon(owner).is_some() || self.locals.head(owner).is_some() || self.anon_marks.contains_key(&owner) {
            return Ok(());
        }
        if !self.fns.get(&owner).is_some_and(|h| h.text_inline) {
            return Ok(());
        }
        enum DefaultKind {
            Nominal(usize),
            Record(ItemKey, usize),
        }
        let item_ck = checker_of(item);
        let kind = if let Some(field_idx) = self.field_defaults.get(&item_ck).and_then(|ds| ds.iter().position(|d| *d == Some(owner))) {
            DefaultKind::Nominal(field_idx)
        } else if let Some((rk, rec_idx)) = self
            .field_defaults
            .iter()
            .find_map(|(&rk, ds)| (rk != item_ck).then(|| ds.iter().position(|d| *d == Some(owner)).map(|j| (rk, j))).flatten())
        {
            DefaultKind::Record(rk, rec_idx)
        } else {
            return Ok(());
        };
        let Some(owner_text) = super::locals::owner_scanned_text(names, item) else {
            return Ok(());
        };
        let lower_key = if names.crate_of(item).is_some() { item } else { names.member_owner(item).map_or(item, |(c, _)| c) };
        let alloc = self.tys.alloc();
        let low = self.lower_alloc_here(names, lower_key, owner_text, alloc).map_err(HeadError::lowering_why)?;
        let v = low.view();
        let mut found: Option<(&str, &str)> = None;
        match kind {
            DefaultKind::Nominal(field_idx) => {
                let mut seen = 0usize;
                let mut located_field: Option<(usize, usize, &str, &str)> = None;
                let is_enum = matches!(names.detail_of(item), Some(ItemDetail::Enum));
                if is_enum {
                    if let Ok(variants) = v.rows(v.list(head::FIELDS)) {
                        'outer: for (vi, &vn) in variants.iter().enumerate() {
                            let Ok(var) = lf::Variant::decode(vn) else { continue };
                            let Ok(rows) = v.rows(var.fields) else { continue };
                            for (j, &fn_row) in rows.iter().enumerate() {
                                if seen == field_idx {
                                    if let Ok(f) = lf::Field::decode(fn_row) {
                                        if let Some(c) = f.default {
                                            if let Ok(ty_at) = v.type_range(f.ty) {
                                                if let Ok(ty_s) = v.text_at(ty_at) {
                                                    if let Ok(at) = v.const_range(c) {
                                                        if let Ok(val) = v.text_at(at) {
                                                            located_field = Some((vi, j, ty_s.trim(), val.trim()));
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    break 'outer;
                                }
                                seen += 1;
                            }
                        }
                    }
                } else if let Ok(rows) = v.rows(v.list(head::FIELDS)) {
                    if let Some(&fn_row) = rows.get(field_idx) {
                        if let Ok(f) = lf::Field::decode(fn_row) {
                            if let Some(c) = f.default {
                                if let Ok(ty_at) = v.type_range(f.ty) {
                                    if let Ok(ty_s) = v.text_at(ty_at) {
                                        if let Ok(at) = v.const_range(c) {
                                            if let Ok(val) = v.text_at(at) {
                                                located_field = Some((0, field_idx, ty_s.trim(), val.trim()));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some((vi, j, ty_text, value_text)) = located_field {
                    let site = blaze_scope::expansion_origins::offset_in(owner_text, value_text)
                        .and_then(|off| super::anon::head_site_of(names, item, off, value_text));
                    let label = Self::field_default_member_name(vi, j, ty_text, value_text, site, alloc);
                    if super::keys::member_key_of(item_ck, MemberKind::Anon, label.as_str()) != owner {
                        return Err(Why::Program(
                            "a frozen field default's key disagrees with its current source placement".into(),
                            Range::new(0, 0),
                        ));
                    }
                    found = Some((ty_text, value_text));
                }
            }
            DefaultKind::Record(_, rec_idx) => {
                'records: for i in 0..v.types.len() {
                    let Ok(ti) = u32::try_from(i) else { break };
                    let Ok(lf::TypeRef::Record(fields)) = v.ty(lf::TypeId(ti)) else { continue };
                    let Ok(rows) = v.rows(fields) else { continue };
                    for &row in rows {
                        let Ok(f) = lf::Field::decode(row) else { continue };
                        let Some(c) = f.default else { continue };
                        let (Ok(ty_at), Ok(val_at)) = (v.type_range(f.ty), v.const_range(c)) else { continue };
                        let (Ok(ty_s), Ok(val_s)) = (v.text_at(ty_at), v.text_at(val_at)) else { continue };
                        let (ty_text, value_text) = (ty_s.trim(), val_s.trim());
                        let site = blaze_scope::expansion_origins::offset_in(owner_text, value_text)
                            .and_then(|off| super::anon::head_site_of(names, item, off, value_text));
                        let label = Self::record_default_member_name(item, rec_idx, ty_text, value_text, site, alloc);
                        if self
                            .field_defaults
                            .iter()
                            .any(|(&rk, ds)| rk != item_ck && ds.as_slice().get(rec_idx) == Some(&Some(owner)) && super::keys::member_key_of(rk, MemberKind::Anon, label.0.as_str()) == owner)
                        {
                            found = Some((ty_text, value_text));
                            break 'records;
                        }
                    }
                }
            }
        }
        let Some((ty_text, value_text)) = found else { return Ok(()) };
        let ty_prefix = "const _: ".len();
        let val_prefix = ty_prefix + ty_text.len() + " = ".len();
        if blaze_zir::nested::may_write_block(value_text) {
            if let Some(offset) = blaze_scope::expansion_origins::offset_in(owner_text, value_text) {
                if let (Ok(len), Ok(prefix)) = (u32::try_from(value_text.len()), u32::try_from(val_prefix)) {
                    self.locals.file_head_anon(owner, super::anon::HeadOwner { item, offset, len, expansion: None }, None, &[], prefix);
                }
            }
        }
        if let Some(marks) = self.owner_item_marks(names, item, owner_text) {
            super::anon::file_parts_marks(&mut self.anon_marks, owner, text, Some(marks), &[(ty_prefix, ty_text), (val_prefix, value_text)], alloc)
                .map_err(|e| Why::Program(format!("{e}").into_boxed_str(), Range::new(0, 0)))?;
        }
        Ok(())
    }

    /// Blaze-edition automatic structural-trait flags (`AutoPubFlags`) for ADT `item`.
    /// Cached in `self.auto_copy_pub` so `AdtRow` and `head_record::VERSION` stay untouched; for
    /// an ADT loaded from a frozen head record, Rust-edition crates immediately answer and cache
    /// [`AutoPubFlags::NONE`] without lowering text.
    pub(crate) fn auto_pub_flags<S: NamesSource<'n>>(&self, names: S, keys: &Keys, item: ItemKey) -> AutoPubFlags {
        if let Some(&v) = self.auto_copy_pub.get(&item) {
            return v;
        }
        let Some(row) = self.adts.get(&item) else {
            return AutoPubFlags::NONE;
        };
        let flags = if row.kind == tc::AdtKind::Struct {
            keys.library_in(names, item).map_or(AutoPubFlags::NONE, |lib| {
                let Some(krate) = names.crate_of(lib) else { return AutoPubFlags::NONE };
                if !matches!(names.std_is(krate), Some(blaze_unit_graph::StdIs::Bstd(_))) {
                    return AutoPubFlags::NONE;
                }
                let Some(text) = names.signature_text_of(lib) else { return AutoPubFlags::NONE };
                let Ok(low) = self.lower_alloc_here(names, lib, text.text, self.work_alloc()) else {
                    return AutoPubFlags::NONE;
                };
                let view = low.view();
                if !is_auto_copy_pub_view(names, lib, lib, tc::AdtKind::Struct, &view).is_ok_and(|x| x) {
                    return AutoPubFlags::NONE;
                }
                let mut bits = AutoPubFlags::STRUCTURAL;
                if !row.linear.linear() && !row.linear.must_handle() && !row.immovable {
                    bits |= AutoPubFlags::COPY_CLONE;
                }
                if let Ok(attr_rows) = view.rows(view.list(head::ATTRS)) {
                    for &n in attr_rows {
                        if let Ok(a) = view.attr(n) {
                            if let Ok(path) = view.text_at(a.path) {
                                if is_no_auto_attr(path) {
                                    if let Ok(arg_text) = view.text_at(a.args) {
                                        if let Ok(mask) = parse_no_auto_args(arg_text) {
                                            bits |= mask;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                AutoPubFlags(bits)
            })
        } else {
            AutoPubFlags::NONE
        };
        // The computed answer is complete even if the memo table cannot retain it.
        match self.auto_copy_pub.insert_absent(item, flags) {
            Ok(Some(stored)) => *stored,
            Ok(None) | Err(RowsError::Full { .. } | RowsError::ReentrantInsert) => flags,
        }
    }

    /// Whether ADT `item` is eligible for Blaze-edition automatic `Copy` (excluding
    /// `#[blaze::no_auto(Copy)]` and `#[blaze::no_auto(Clone)]`, used by borrow analysis).
    pub(crate) fn is_auto_copy_pub<S: NamesSource<'n>>(&self, names: S, keys: &Keys, item: ItemKey) -> bool {
        let f = self.auto_pub_flags(names, keys, item);
        f.has(AutoPubFlags::COPY_CLONE) && !f.has(AutoPubFlags::NO_COPY) && !f.has(AutoPubFlags::NO_CLONE)
    }

    /// Whether ADT `root` is directly `#[blaze::immovable]` or transitively owns an immovable
    /// ADT field (checked when rejecting `impl Copy` / `#[derive(Copy)]` on immovable types).
    pub(crate) fn adt_is_immovable<S: NamesSource<'n>>(&self, names: S, keys: &Keys, root: ItemKey) -> bool {
        let alloc = self.work_alloc();
        with alloc = alloc {
            let mut seen = guard(blaze_hash::cap::Set::new(), alloc);
            let mut work_adts = guard(CapVec::new(), alloc);
            let mut work_tys = guard(CapVec::new(), alloc);
            work_adts.0.push(root);
            let tys = self.tys.view();
            let mut steps = 0usize;
            while let Some(ak) = work_adts.0.pop() {
                steps += 1;
                if steps > 128 || !seen.0.insert(ak) {
                    continue;
                }
                if let Some(row) = self.adts.get(&ak) {
                    if row.immovable {
                        return true;
                    }
                    for f in row.fields.iter() {
                        work_tys.0.push(f.ty);
                    }
                    while let Some(pt) = work_tys.0.pop() {
                        steps += 1;
                        if steps > 512 {
                            break;
                        }
                        let Ok(node) = tys.node(pt) else { continue };
                        if let PNode::Adt(fk, _) = node {
                            work_adts.0.push(fk);
                        }
                        if let PNode::Adt(_, l) | PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) = node {
                            if let Ok(list) = tys.list(l) {
                                work_tys.0.extend_from_slice(list);
                            }
                        }
                        if let PNode::Array(e, _) | PNode::Slice(e) | PNode::Pat(e, _) = node {
                            work_tys.0.push(e);
                        }
                    }
                } else if let Some(lib) = keys.library_in(names, ak) {
                    if let Some(text) = names.signature_text_of(lib) {
                        if let Ok(low) = self.lower_alloc_here(names, lib, text.text, alloc) {
                            let v = low.view();
                            if let Ok(rows) = v.rows(v.list(head::ATTRS)) {
                                for &n in rows {
                                    if let Ok(a) = v.attr(n) {
                                        if let Ok(p) = v.text_at(a.path) {
                                            if is_blaze_attr(p.trim(), "immovable") {
                                                return true;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            false
        }
    }

    /// Whether ADT `item` carries `#[blaze::hot_state]` (or `#[hot_state]`) on a struct.
    pub fn is_hot_state(&self, item: ItemKey) -> bool {
        self.hot_state.get(&item).copied().unwrap_or(false)
    }

    /// The resolved return type of `key` in `self.tys`: for a function whose signature wrote `_`
    /// (`-> _`, `-> Option<_>`, `-> Result<T, _>`) and whose body has been checked, the concrete
    /// inferred return type; otherwise the head's written `output`.
    pub fn fn_output(&self, key: ItemKey) -> Option<PTy> {
        if let Some(&out) = self.inferred_outputs.get(&key) {
            return Some(out);
        }
        self.fns.get(&key).map(|f| f.output)
    }

    /// The concrete inferred return type (in `self.tys`) for a function whose return signature
    /// contained `_`, once its body has been checked (for callers and `blaze inspect` inlay hints).
    pub fn inferred_return_type(&self, key: ItemKey) -> Option<PTy> {
        self.inferred_outputs.get(&key).copied()
    }

    /// The inferred error type (in `self.tys`) for a `Result<T, _>` function, once its
    /// body has been checked (for `blaze inspect` inlay hints).
    pub fn inferred_error_set(&self, key: ItemKey) -> Option<PTy> {
        let out = self.inferred_outputs.get(&key).copied()?;
        let view = self.tys.view();
        let (PNode::Adt(_, args) | PNode::Union(args)) = view.node(out).ok()? else { return None };
        let list = view.list(args).ok()?;
        let &[_, error] = list else { return None };
        Some(error)
    }

    /// Whether `key` has a return-type `_` placeholder whose concrete type has not been inferred yet.
    pub fn has_unresolved_inferred_output(&self, key: ItemKey) -> bool {
        if self.inferred_outputs.contains_key(&key) {
            return false;
        }
        self.fns.get(&key).is_some_and(|f| has_infer_hole(self.tys.view(), f.output, self.work_alloc()))
    }

    /// Copies a checked body's finalized return type `root` from `from` into `self.tys` and
    /// records it under `owner` in `self.inferred_outputs`. Returns `None` if `root` cannot be
    /// copied cleanly (unresolved hole/error type or full table).
    pub(crate) fn file_inferred_output(&mut self, owner: ItemKey, from: tc::PTys<'_>, root: PTy) -> Option<PTy> {
        let alloc = self.work_alloc();
        let n = from.len();
        // Presence marks a visited ID. Its destination is filled only during the ordered copy.
        let mut slots = guard(Map::<PTy, Option<PTy>>::new(), alloc);
        let mapped = &mut slots.0;
        let mut reachable = guard(CapVec::new(), alloc);
        let mut work = guard(CapVec::new(), alloc);
        with alloc = alloc {
            work.0.push(root);
        }
        let mut steps = 0u32;
        while let Some(t) = work.0.pop() {
            steps += 1;
            if steps > 1 << 16 {
                return None;
            }
            // Even duplicate pops count. A live view can read past its original snapshot.
            if usize::try_from(t.0).ok()? >= n {
                return None;
            }
            let seen = with alloc = alloc { mapped.insert(t, None).is_some() };
            if seen {
                continue;
            }
            with alloc = alloc { reachable.0.push(t); }
            let node = from.node(t).ok()?;
            from.children_of(node, &mut ExtendScratch(&mut work.0, alloc)).ok()?;
        }
        // Match the old ascending table scan exactly, including sibling interning order.
        reachable.0.as_mut_slice().sort_unstable();
        let mut kids = guard(CapVec::new(), alloc);
        for &t in reachable.0.iter() {
            let node = from.node(t).ok()?;
            let m = |c: PTy, mapped: &Map<PTy, Option<PTy>>| mapped.get(&c).copied().flatten();
            let mut l = |list: List, mapped: &Map<PTy, Option<PTy>>, out: &mut PortableTys<'static>| -> Option<List> {
                with alloc = alloc {
                    kids.0.clear();
                    for &c in from.list(list).ok()? {
                        kids.0.push(m(c, mapped)?);
                    }
                    out.intern_list(&kids.0).ok()
                }
            };
            let copied = match node {
                PNode::Infer | PNode::Error | PNode::Future(..) => return None,
                p @ (PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Param(_)
                | PNode::ConstParam(_)
                | PNode::ExAuto(_)
                | PNode::Foreign(_)) => p,
                PNode::ConstValue { ty, bits } => PNode::ConstValue { ty: m(ty, mapped)?, bits },
                PNode::Tuple(a) => PNode::Tuple(l(a, mapped, &mut self.tys)?),
                PNode::Record(s, a) => {
                    if let Some(names) = from.record_names(s) {
                        self.tys.register_record_schema(s, names).ok()?;
                    }
                    let tag = from.record_defaults_tag(t);
                    if tag != 0 {
                        let nl = l(a, mapped, &mut self.tys)?;
                        let id = self.tys.intern_record_with_defaults(s, nl, tag).ok()?;
                        *mapped.get_mut(&t)? = Some(id);
                        continue;
                    }
                    PNode::Record(s, l(a, mapped, &mut self.tys)?)
                }
                PNode::Union(a) => PNode::Union(l(a, mapped, &mut self.tys)?),
                PNode::Ref(mu, a) => PNode::Ref(mu, m(a, mapped)?),
                PNode::OutRef(a) => PNode::OutRef(m(a, mapped)?),
                PNode::Ptr(mu, a) => PNode::Ptr(mu, m(a, mapped)?),
                PNode::Array(a, len) => PNode::Array(m(a, mapped)?, m(len, mapped)?),
                PNode::Slice(a) => PNode::Slice(m(a, mapped)?),
                PNode::Pat(a, r) => PNode::Pat(m(a, mapped)?, l(r, mapped, &mut self.tys)?),
                PNode::Adt(k, a) => PNode::Adt(k, l(a, mapped, &mut self.tys)?),
                PNode::FnDef(k, a) => PNode::FnDef(k, l(a, mapped, &mut self.tys)?),
                PNode::FnPtr(a, h) => PNode::FnPtr(l(a, mapped, &mut self.tys)?, h),
                PNode::Closure { owner: o, ordinal, args } => PNode::Closure { owner: o, ordinal, args: l(args, mapped, &mut self.tys)? },
                PNode::Coroutine { owner: o, ordinal, args } => PNode::Coroutine { owner: o, ordinal, args: l(args, mapped, &mut self.tys)? },
                PNode::Alias { trait_, name, args } => PNode::Alias { trait_, name, args: l(args, mapped, &mut self.tys)? },
                PNode::Opaque(k, a) => PNode::Opaque(k, l(a, mapped, &mut self.tys)?),
                PNode::Dynamic(a) => PNode::Dynamic(l(a, mapped, &mut self.tys)?),
                PNode::ExTrait(k, a) => PNode::ExTrait(k, l(a, mapped, &mut self.tys)?),
                PNode::ExProj { trait_, name, args, term } => {
                    PNode::ExProj { trait_, name, args: l(args, mapped, &mut self.tys)?, term: m(term, mapped)? }
                }
            };
            *mapped.get_mut(&t)? = Some(self.tys.intern(copied).ok()?);
        }
        let copied = mapped.get(&root).copied().flatten()?;
        self.inferred_outputs.insert(owner, copied);
        Some(copied)
    }

    /// What a [`Why::Need`] of `k` asks for: its head, or, for a trait whose head is made,
    /// its members (where its supertraits are filed).
    pub fn need(&self, k: LibKey) -> Want {
        if self.maps.traits.contains_key(&k) { Want::Members(k) } else { Want::Head(k) }
    }

    /// Three-layer need progression for traits:
    /// 1. `Want::Head(k)` (`supers_only: false`): trait generics, defaults, assoc names, dyn_compat;
    /// 2. `Want::Head(k)` (`supers_only: true`): supertraits + `super_projs` (without member fns);
    /// 3. `Want::Members(k)` (`supers_only: false`): full trait predicates and member signatures.
    /// Layer 1 vs 2 keeps `Try: FromResidual<R = <Self as Try>::Residual>` acyclic;
    /// Layer 2 vs 3 keeps `type OwnedTargetIsa = Arc<dyn TargetIsa>` with `TargetIsa::wrapped -> OwnedTargetIsa` acyclic.
    fn need_step(&self, k: LibKey) -> (Want, bool) {
        if !self.maps.traits.contains_key(&k) {
            (Want::Head(k), false)
        } else if !self.maps.supers.contains_key(&k) {
            (Want::Head(k), true)
        } else {
            (Want::Members(k), false)
        }
    }

    fn made_step(&self, want: Want, supers_only: bool) -> bool {
        if supers_only {
            self.maps.supers.contains_key(&want.key())
        } else {
            self.made(want)
        }
    }

    /// The marks the tokens of `key`'s text `text` keep, which its head's paths resolve by
    /// (front2 item_site.rs, token-mark-F1). An item declared in a body keeps its enclosing
    /// body's marks when a macro wrote that body (locals.rs `LocalHead::marks`: bstd's `main!`
    /// writes `static MANIFEST: $crate::grant::Manifest` in the user's `main`), read at its
    /// block's module.
    fn marks<S: NamesSource<'n>>(&self, names: S, key: LibKey, text: &str) -> Result<Option<TextMarks<'n>>, Why> {
        if let Some(local) = self.locals.head(checker_of(key)) {
            return Ok(local.marks);
        }
        super::item_site::item_marks(names, key, text).map_err(MarksLost::why)
    }

    pub(super) fn free_body_head<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, item: LibKey) -> Result<FreeBodyHead<'_, 'n>, HeadError> {
        let want = Want::Fn(item);
        self.ensure(names, keys, want)?;
        let key = checker_of(item);
        let head = self.fns.get(&key).ok_or_else(|| HeadError::filed(want, HeadAt::Fn(key), "the free item's body needs its function head"))?;
        let module = self.locals.head(key).map_or(head.module, |local| local.module);
        let marks = self.marks(names, item, head.text).map_err(|why| HeadError::item(item, why))?;
        Ok(FreeBodyHead { head, module, marks })
    }

    fn require_stable_tys(&self, want: Want) -> Result<(), HeadError> {
        if let Some(error) = &self.stable_tys_error {
            let why = Why::UnsupportedIn(
                "initializing the heads store's stable type columns",
                format!("{error:?}").into_boxed_str(),
                Range::new(0, 0),
            );
            return Err(HeadError::item(want.key(), why));
        }
        Ok(())
    }

    /// Makes `want` and every head it needs, by a work list.
    pub fn ensure<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, want: Want) -> Result<(), HeadError> {
        self.ensure_noting(names, keys, want, &mut |_| {})
    }

    /// [`Store::ensure`], handing `noted` every other want it is made to make on the way (each
    /// need, at the moment it is met, before it is made). Over a store that held nothing, that
    /// is every head `want`'s making read beside its own (front2/tables/head.rs `freeze`).
    pub fn ensure_noting<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, want: Want, noted: &mut dyn FnMut(Want)) -> Result<(), HeadError> {
        self.require_stable_tys(want)?;
        let Some(seeds) = self.seeds.filter(|_| self.seed_on_ensure) else {
            return self.ensure_seeded(names, keys, want, noted, &mut |_, _, _| Ok(Seeded::Lower));
        };
        // Seeded: the asked want first (`ensure_seeded` seeds only what a step needs), then
        // every need its steps meet. Its record files it whole; the steps below find it made.
        let scratch = self.work_alloc();
        let mut failed = None;
        let made = {
            let mut seed = |store: &mut Store<'n>, keys: &mut Keys, need: Want| {
                seeds.seed(store, keys, need, scratch).map_err(|e| {
                    failed = Some(e);
                    SeedFailed
                })
            };
            match if self.made(want) { Ok(Seeded::Filed) } else { seed(self, keys, want) } {
                Err(SeedFailed) => Err(HeadError::Seed { dependency: Box::new(Dependency { need: want, by: want }) }),
                Ok(_) => self.ensure_seeded(names, keys, want, noted, &mut seed),
            }
        };
        if failed.is_some() {
            self.seed_error = failed;
        }
        made
    }

    /// [`Store::ensure_noting`], asking `seed` first of each need as it is met: [`Seeded::Filed`]
    /// (its cell filed from a frozen record, [`Store::file_heads`]) makes it without a
    /// lowering; [`Seeded::Lower`] lowers it here. A seed that fails is
    /// [`HeadError::Seed`]: the need is never lowered instead (rule 3).
    pub fn ensure_seeded<S: NamesSource<'n>>(
        &mut self,
        names: S,
        keys: &mut Keys,
        want: Want,
        noted: &mut dyn FnMut(Want),
        seed: &mut dyn FnMut(&mut Store<'n>, &mut Keys, Want) -> Result<Seeded, SeedFailed>,
    ) -> Result<(), HeadError> {
        self.require_stable_tys(want)?;
        let work = self.work_alloc();
        let mut stack = guard(CapVec::new(), work);
        with alloc = work { stack.0.push(HeadFrame::new(want)); }
        self.ensure_seeded_in(names, keys, &mut stack.0, noted, seed)
    }

    /// Resumable [`Store::ensure_seeded`]: operates on a caller-owned `stack` of parked
    /// [`HeadFrame`]s so an `Unfrozen` pause preserves already-lowered [`FrameLowering`]s.
    pub(super) fn ensure_seeded_in<S: NamesSource<'n>>(
        &mut self,
        names: S,
        keys: &mut Keys,
        stack: &mut CapVec<HeadFrame<'n>>,
        noted: &mut dyn FnMut(Want),
        seed: &mut dyn FnMut(&mut Store<'n>, &mut Keys, Want) -> Result<Seeded, SeedFailed>,
    ) -> Result<(), HeadError> {
        let Some(want) = stack.first().map(|frame| frame.want) else { return Ok(()) };
        self.require_stable_tys(want)?;
        let _cost = super::tables::cost::Cost::enter_want(self.cost, want);
        // The want made by the step before: asked again at once, it was made and its lookup
        // still fails (no progress), which is named, never looped until `MOST_STEPS`.
        let mut just_made: Option<(Want, bool)> = None;
        let work = self.work_alloc();
        let mut pending = guard(blaze_hash::cap::Set::new(), work);
        for _ in 0..MOST_STEPS {
            self.more_needs.clear();
            let Some((frame, parents)) = stack.as_mut_slice().split_last_mut() else { return Ok(()) };
            let top = frame.want;
            let stepped = super::tables::cost::Cost::step_start(self.cost);
            let step = self.step(names, keys, top, frame.supers_only, &mut frame.lowered, parents);
            super::tables::cost::Cost::step_end(self.cost, stepped, matches!(&step, Ok(Step::Need(_))));
            let step = step?;
            let (need, need_supers) = match step {
                Step::Done => {
                    just_made = stack.pop().map(|f| (f.want, f.supers_only));
                    // Completing the last allowed step is still a success.
                    if stack.is_empty() {
                        return Ok(());
                    }
                    if let Some(done) = just_made {
                        pending.0.remove(&done);
                    }
                    continue;
                }
                Step::Need(k) => self.need_step(k),
                Step::First(w) => (w, false),
            };
            if just_made == Some((need, need_supers)) {
                return Err(HeadError::NeedMade { dependency: Box::new(Dependency { need, by: top }) });
            }
            // Index parked phases once, only when this invocation sees a dependency.
            // Until the stack drains the root keeps the index nonempty.
            if pending.0.is_empty() {
                with alloc = work {
                    for frame in stack.iter() {
                        pending.0.insert((frame.want, frame.supers_only));
                    }
                }
            }
            if pending.0.get(&(need, need_supers)).is_some() {
                return Err(HeadError::Cycle(cycle(stack)));
            }
            just_made = None;
            // The step's other needs, made after `need` and before `top` steps again; one
            // already made, or on the stack (a cycle: met by name when `top` steps again and
            // stops at it alone), is left to that step.
            if matches!(step, Step::Need(_)) && !self.more_needs.is_empty() {
                // A seed can re-enter the store. Detach this batch until its last seed,
                // then return the allocation for the next step.
                let mut more = core::mem::replace(&mut self.more_needs, Covariant::new(CapVec::new(), work));
                for k in more.iter().rev() {
                    let (w, ws) = self.need_step(*k);
                    if (w, ws) == (need, need_supers) || self.made_step(w, ws) {
                        continue;
                    }
                    if pending.0.get(&(w, ws)).is_some() {
                        continue;
                    }
                    noted(w);
                    match seed(self, keys, w) {
                        Ok(Seeded::Filed) => {}
                        Ok(Seeded::Lower) => {
                            with alloc = work {
                                stack.push(HeadFrame { want: w, supers_only: ws, lowered: None });
                                pending.0.insert((w, ws));
                            }
                        }
                        Err(SeedFailed) => return Err(HeadError::Seed { dependency: Box::new(Dependency { need: w, by: top }) }),
                    }
                }
                more.clear();
                self.more_needs = more;
            }
            noted(need);
            match seed(self, keys, need) {
                Ok(Seeded::Filed) => {
                    // Asked again at once by `top`, the filed record did not make what it reads.
                    just_made = Some((need, need_supers));
                    continue;
                }
                Ok(Seeded::Lower) => {}
                Err(SeedFailed) => return Err(HeadError::Seed { dependency: Box::new(Dependency { need, by: top }) }),
            }
            with alloc = work {
                pending.0.insert((need, need_supers));
                stack.push(HeadFrame { want: need, supers_only: need_supers, lowered: None });
            }
        }
        Err(HeadError::Cycle(cycle(stack)))
    }

    /// One step of `want`'s making. `lowered` is its frame's lowering: made on the first step
    /// that reaches the text, then read by every later step of the same frame (a pure function
    /// of the text, the crate's cfg and edition, which no step changes).
    /// `key`'s text lowered into `lowered`, in a frame of its own: [`Store::step`]'s frame
    /// stays on the stack under every head the step makes (blaze-int notes t29
    /// overflow-bt4.txt: 31,104 bytes), and a debug frame gives the lowering, its `Result` and
    /// the row it is moved into a slot each.
    #[inline(never)]
    fn lower_frame<'f, S: NamesSource<'n>>(&self, names: S, key: LibKey, lowered: &'f mut Option<FrameLowering<'n>>) -> Result<&'f mut FrameLowering<'n>, HeadError> {
        let resolver = Paths { names };
        // An item declared in a body: its row's text and its block's module
        // (`Locals::head_of`).
        let (detail, text, module) = match self.locals.head_of(key) {
            Some(local) => local?,
            None => {
                let detail = resolver.detail(key).ok_or(HeadError::NoText(key))?;
                // One row over records: the text and the module its names are read in.
                let it = names.signature_text_of(key).ok_or(HeadError::NoText(key))?;
                (detail, it.text, it.module)
            }
        };
        let low = self.lower_alloc_here(names, key, text, self.work_alloc())?;
        Ok(lowered.insert(FrameLowering { detail, text, scope: module, low, pending_adt: None }))
    }

    /// An earlier, cfg-disabled duplicate must neither hit nor evict the parked signature.
    /// The parser sees only the container's settings and the text (also for synthesized fns).
    fn lower_member_frame<'f, S: NamesSource<'n>>(
        &self,
        names: S,
        key: LibKey,
        member: &Member<'n>,
        lowered: &'f mut Option<FrameLowering<'n>>,
    ) -> Result<Option<&'f FrameLowering<'n>>, HeadError> {
        if lowered.as_ref().is_some_and(|frame| frame.scope == member.lib && frame.text == member.text) {
            signature_settings(names, key)?;
            return Ok(lowered.as_ref());
        }
        let low = self.lower_alloc_here(names, key, member.text, self.work_alloc())?;
        if low.view().cfg_out() {
            return Ok(None);
        }
        Ok(Some(lowered.insert(FrameLowering { detail: member.detail, text: member.text, scope: member.lib, low, pending_adt: None })))
    }

    fn step<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, want: Want, supers_only: bool, lowered: &mut Option<FrameLowering<'n>>, parents: &[HeadFrame<'n>]) -> Result<Step, HeadError> {
        let key = want.key();
        let ck = checker_of(key);
        // The one test the world's answers share (front2 by_origin.rs `Store::made`).
        let done = self.made_step(want, supers_only);
        if done {
            return Ok(Step::Done);
        }
        if !matches!(keys.origin(ck), Some(super::keys::Origin::Item(lib)) if *lib == key) {
            keys.item(key).map_err(HeadError::key)?;
        }
        // An impl's fn: its impl's head first (its frame, associated types and clauses), then
        // its own signature alone.
        if let Want::MemberFn(impl_, f) = want {
            if !self.impls.contains_key(&ck) {
                return Ok(Step::First(Want::Impl(impl_)));
            }
            // An impl filed from a record whose lifetime part was never made (lifetime parts
            // are made on demand: `Store::make_lives`) has no members' scope yet: made now from
            // its header's text, the names `impl_` would have filed.
            if !self.container_scopes.contains_key(&ck) {
                self.impl_scope_from_text(names, impl_)?;
            }
            return match self.member_fn(names, keys, impl_, f, lowered) {
                Ok(()) => {
                    self.lowered += 1;
                    Ok(Step::Done)
                }
                Err(Why::Need(k)) => Ok(Step::Need(k)),
                Err(why) => Err(HeadError::item(impl_, why)),
            };
        }
        let frame = match lowered {
            Some(frame) => frame,
            None => self.lower_frame(names, key, lowered)?,
        };
        let (detail, text, module) = (frame.detail, frame.text, frame.scope);
        let v = frame.low.view();
        let got = match (want, detail) {
            (Want::Head(_), ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => {
                self.adt_head(names, key, module, &v, detail)
            }
            (Want::Head(_), ItemDetail::Trait) if supers_only => self.trait_members(names, keys, key, module, &v, true),
            (Want::Head(_), ItemDetail::Trait) => self.trait_head(names, keys, key, module, &v),
            (Want::Head(_), ItemDetail::TraitAlias) => self.trait_alias(names, keys, key, module, &v),
            (Want::Head(_), ItemDetail::TypeAlias) => match self.alias(names, keys, key, module, &v) {
                Err(Why::Resolve(crate::resolve::ResolveError::NoText { key: missing }, _)) => {
                    return Err(HeadError::NoText(missing));
                }
                Err(why) if propagate_before_gap(&why) => Err(why),
                Err(why) => {
                    self.maps.aliases.insert(key, None).map_err(|e| HeadError::rows(want, e))?;
                    self.maps.alias_gaps.insert(key, AliasGap::made(why)).map_err(|e| HeadError::rows(want, e))?;
                    Ok(())
                }
                Ok(()) => Ok(()),
            },
            (Want::Adt(_), ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => {
                if !self.maps.generics.contains_key(&key) {
                    return Ok(Step::Need(key));
                }
                let (row, asserted, self_ty) = match frame.pending_adt.take() {
                    Some((row, self_ty)) => (*row, true, self_ty),
                    None => match self.adt(names, keys, key, module, &v, detail) {
                        Ok(result) => result,
                        Err(Why::Need(k)) => return Ok(Step::Need(k)),
                        Err(why) => return Err(HeadError::item(key, self.named_local(names, keys, ck, why))),
                    },
                };
                if asserted {
                    let checked = with alloc = self.work_alloc() {
                        self.check_covariance(names, keys, key, &v, &row, parents)
                    };
                    if let Some(need) = checked.map_err(|why| HeadError::item(key, why))? {
                        frame.pending_adt = Some((Box::new(row), self_ty));
                        return Ok(Step::First(Want::Adt(need)));
                    }
                }
                let consts = self.maps.const_params.get(&key).ok_or_else(|| HeadError::item(key, Why::Need(key)))?;
                self.validate_adt_publication(ck, &row, consts)
                    .map_err(|failure| match failure {
                        FilingFailure::Shape(what) => HeadError::item(key, Why::Program(what.into(), Range::new(0, 0))),
                        other @ (FilingFailure::Head(_) | FilingFailure::Rows(_) | FilingFailure::Detail(_)) => {
                            other.public(Want::Adt(key), HeadAt::Adt(key))
                        }
                    })?;
                for variant in row.variants.iter() {
                    if variant.ctor == tc::CtorKind::Tuple {
                        let fields = row.fields.as_slice().get(variant.fields.range())
                            .ok_or_else(|| HeadError::item(key, Why::Unsupported("invalid tuple field range", Range::new(0, 0))))?;
                        let mut inputs = OwnedVec::with_capacity_in(fields.len(), self.tys.alloc());
                        inputs.extend(fields.iter().map(|f| f.ty));
                        self.ctors.publish(variant.key, CtorSig { adt: ck, generics: row.generics, inputs, output: self_ty }).map_err(|e| HeadError::rows(want, e))?;
                    }
                }
                self.publish_adt(key, row).map_err(|e| HeadError::rows(want, e))?;
                self.adt_life_from_view(names, keys, key, module, &v).map_err(|e| HeadError::rows(want, e))?;
                Ok(())
            }
            (Want::Members(_), ItemDetail::Trait) => {
                if !self.maps.traits.contains_key(&key) {
                    return Ok(Step::Need(key));
                }
                self.trait_members(names, keys, key, module, &v, false)
            }
            (Want::Impl(_), ItemDetail::Impl) => self.impl_(names, keys, key, module, &v),
            // A free constant's head is its type as a fn of no inputs (the checker reads a
            // `Def::Const` through `fn_sig`); its body is lowered by `lower_fn` like a fn's.
            // A static also records its mutability once the signature is complete.
            (Want::Fn(_), ItemDetail::Fn { .. } | ItemDetail::Const { .. } | ItemDetail::Static { .. }) => {
                let env = Env { module, params: &[], bounds: Bounds::Done(&[]), self_: SelfTy::None, self_assoc: &[], anon: &[], consts: &[], body: None };
                let marks = self.marks(names, key, text).map_err(|why| HeadError::item(key, why))?;
                let edition = declaration_edition(names, key, env.module, &v).map_err(|why| HeadError::item(key, why))?;
                let made = self.fn_head(names, keys, key, key, ck, None, member_fn::FnParent::new(&env, 0, 0, &[], self.tys.alloc()), &[], &v, text, detail, marks, false, None, false, edition);
                if made.is_ok() && matches!(detail, ItemDetail::Static { .. }) {
                    let m = if v.head.get(head::FLAGS).is_some_and(|&f| f & sig::MUT != 0) { tc::Mutbl::Mut } else { tc::Mutbl::Not };
                    self.statics.insert(ck, m).map_err(|e| HeadError::rows(want, e))?;
                }
                made
            }
            // Rule 19: every detail named (the shared names say "this item" for the kinds the
            // old front end made, which here are a head asked for under another want).
            (w, d) => {
                let what = match (w, d) {
                    (Want::Head(_), ItemDetail::Fn { .. }) => "a fn (asked for as a type's or trait's head: a `Why::Need` of a fn's key)",
                    (Want::Adt(_), ItemDetail::Fn { .. }) => "a fn (asked for as an ADT)",
                    (Want::Impl(_), ItemDetail::Fn { .. }) => "a fn (asked for as an impl)",
                    (Want::Members(_), ItemDetail::Fn { .. }) => "a fn (asked for as a trait's members)",
                    (Want::MemberFn(..), ItemDetail::Fn { .. }) => "a fn (asked for as an impl's member fn)",
                    (Want::Head(_), ItemDetail::Impl) => "an impl (asked for as a type's or trait's head: `Store::need` of an impl's key; an impl's head is `Want::Impl`, its fn's `Want::MemberFn`)",
                    (Want::Members(_), ItemDetail::Impl) => "an impl (asked for as a trait's members: an impl's head is `Want::Impl`, its fn's `Want::MemberFn`)",
                    (Want::Adt(_), ItemDetail::Impl) => "an impl (asked for as an ADT)",
                    (Want::Fn(_), ItemDetail::Impl) => "an impl (asked for as a fn)",
                    (_, d) => match d {
                    ItemDetail::Struct => "a struct (asked for as other than an ADT)",
                    ItemDetail::Enum => "an enum (asked for as other than an ADT)",
                    ItemDetail::Trait => "a trait (asked for as other than a trait)",
                    ItemDetail::Fn { .. } => "a fn (asked for as other than a fn)",
                    ItemDetail::Mod { .. } => "a module",
                    ItemDetail::Use { .. } => "a `use`",
                    ItemDetail::ExternBlock { .. } => "an `extern` block",
                    d => crate::front_words::detail_name(d),
                    },
                };
                return Err(HeadError::NotAHead(key, what));
            }
        };
        match got {
            Ok(()) => {
                self.lowered += 1;
                Ok(Step::Done)
            }
            Err(Why::Need(k)) => Ok(Step::Need(k)),
            Err(why) => Err(HeadError::item(key, self.named_local(names, keys, ck, why))),
        }
    }

    /// `why`, refusing the head of item `ck`, with the item named when it is declared in a body
    /// (rule 19): its key is derived at its body's lowering and names nothing a person can
    /// find (std hello's stop printed "item ItemKey(1ef15ca1d9b8)"). A [`Why::Unsupported`]
    /// becomes [`Why::UnsupportedIn`]: its kind, its name as written, and the body it is
    /// declared in by that item's path ("a static in a block `__RUST_STD_INTERNAL_VAL`,
    /// declared in the body of std::io::stdio::OUTPUT_CAPTURE (key ..)"). Every other `why`,
    /// and every item with a names row, is returned as it is.
    fn named_local<S: NamesSource<'n>>(&self, names: S, keys: &Keys, ck: ItemKey, why: Why) -> Why {
        let Why::Unsupported(what, at) = why else { return why };
        let Some(h) = self.locals.head(ck) else { return Why::Unsupported(what, at) };
        let name = self.locals.body(h.enclosing).and_then(|b| b.rows.iter().find(|r| r.key == h.lib)).map_or("<a name its body's rows do not hold>", |r| r.name);
        let body = super::item_shown::ItemShown::of(names, keys, h.enclosing);
        Why::UnsupportedIn(what, format!("{} `{name}`, declared in the body of {body}", h.kind.form()).into_boxed_str(), at)
    }

    /// Record the definition the evaluator consumes. The module of a synthetic
    /// constant is its resolution context, not the source of its expression.
    pub(super) fn read_const_body<S: NamesSource<'n>>(&self, names: S, keys: &Keys, mut item: ItemKey) -> Result<(), super::body::BodyError> {
        use super::tables::recorder::{ReadSink, TableRead};
        let Some(reads) = &self.maps.const_text_reads else { return Ok(()) };
        loop {
            if let Some(local) = self.locals.head(item) {
                item = local.enclosing;
            } else if let Some(super::keys::Origin::Member { container, kind, name }) = keys.origin(item) {
                if self.locals.head(*container).is_some() {
                    item = *container;
                    continue;
                }
                if *kind == MemberKind::Anon {
                    // Its expression is part of the requesting body or signature.
                    // The definitions it calls are recorded individually.
                    return Ok(());
                }
                if let Some(head) = self.fns.get(&item) {
                    let (_, member) = keys.source_member(names, item, head.text).ok_or(super::body::BodyError::NoHead(item))?;
                    reads.read(TableRead::Text { key: member.key });
                } else if let Some(owner) = keys.library_in(names, *container) {
                    // A refused member has no usable head. Its written declarations
                    // still supply the source of the refusal, including duplicates.
                    let written = match *kind {
                        MemberKind::Fn => blaze_surface::ItemKind::Function,
                        MemberKind::Const => blaze_surface::ItemKind::Const,
                        MemberKind::Ctor | MemberKind::Type | MemberKind::Anon => return Ok(()),
                    };
                    names.each_member(owner, &mut |member| {
                        if member.kind == written && member.name == Some(name.as_ref()) {
                            reads.read(TableRead::Text { key: member.key });
                        }
                    });
                }
                return Ok(());
            } else {
                let key = keys.library_in(names, item).ok_or(super::body::BodyError::NoHead(item))?;
                reads.read(TableRead::Text { key });
                return Ok(());
            }
        }
    }

    /// The heads of cell `want` read from its frozen record (front2/tables/head.rs `import`,
    /// into this store's `tys`), filed where `Store::step` files them: the inverse of
    /// head_record.rs `from_store`, so each want the cell makes is [`Store::made`] with no
    /// lowering. An impl's frame's const parameters are the impl's own, filed under `want`'s
    /// library key as `Store::impl_` files them. Not in the form, so never filed: lifetime parts
    /// (made from the text when asked), the job's key origins (the caller files them).
    /// Through `&self`: every table it files into is [`Rows`], so a head imported while a
    /// body's check holds answers from this store moves none of them.
    pub fn file_heads<I: IntoIterator<Item = (HeadAt, Head<'n>)>>(&self, names: impl NamesSource<'n>, want: Want, heads: I) -> Result<(), HeadError> {
        self.require_stable_tys(want)?;
        for (at, head) in heads {
            if let Head::Fn { head, .. } = &head {
                for (&input, &scalar) in head.inputs.iter().zip(head.default_scalars.iter()) {
                    if let Some(bits) = scalar {
                        let scalar = super::head_record::DefaultScalarType::new(self.tys.view(), input)
                            .map_err(|why| HeadError::filed(want, at, why))?;
                        super::head_record::validate_default_for_module(names, head.module, scalar, bits)
                            .map_err(|why| HeadError::filed(want, at, why))?;
                    }
                }
            }
            self.file_one_head(want, at, head).map_err(|why| why.public(want, at))?;
        }
        Ok(())
    }

    #[inline(never)]
    fn file_one_head(&self, want: Want, at: HeadAt, head: Head<'n>) -> Result<(), FilingFailure> {
        match head {
            Head::Fn { key, head, preds, static_, regions, misses } => {
                if self.has_variant_key(key) {
                    return Err(FilingFailure::Shape("a function key is already a variant key"));
                }
                self.file_fn_head(key, blaze_own::Box::into_inner(head), preds, static_, regions, misses)
                    .map_err(|e| HeadError::rows(want, e))?;
            }
            Head::Adt { key, row, defaults, const_params, field_defaults, preds, life, fieldless, regions } => {
                self.validate_adt_publication(checker_of(key), &row, &const_params)?;
                self.file_adt_head(key, row, defaults, const_params, field_defaults, preds, life, fieldless, regions).map_err(|e| HeadError::rows(want, e))?;
            }
            Head::Ctor { key, sig, regions } => {
                self.validate_variant_owner(key, sig.adt).map_err(FilingFailure::Shape)?;
                if let Some(prior) = self.ctors.get(&key) {
                    if prior.adt != sig.adt || prior.generics != sig.generics || prior.inputs.as_slice() != sig.inputs.as_slice() || prior.output != sig.output {
                        return Err(FilingFailure::Shape("conflicting signatures for a constructor key"));
                    }
                }
                if let Some(row) = self.adts.get(&sig.adt) {
                    let &(lib, index) = self.ctors.tuples.get(&key)
                        .ok_or_else(|| FilingFailure::Shape("constructor key is not a tuple variant of its owner"))?;
                    let consts = self.maps.const_params.get(&lib)
                        .ok_or_else(|| FilingFailure::Shape("missing const parameters for a constructor's ADT"))?;
                    let variant = row.variants.as_slice().get(index).ok_or_else(|| FilingFailure::Shape("missing tuple variant"))?;
                    self.validate_ctor(&sig, row, variant, consts)?;
                }
                self.file_head_regions(key, regions).map_err(|e| HeadError::rows(want, e))?;
                self.ctors.publish(key, sig).map_err(|e| HeadError::rows(want, e))?;
            }
            Head::Trait { key, head, extra, supers, super_lifetimes, const_params, preds, assoc_side, life, regions } => {
                self.file_trait_head(want, at, key, head, extra, supers, super_lifetimes, const_params, preds, assoc_side, life, regions)?;
            }
            Head::Impl { key, head, preds, frame, life, regions } => {
                self.file_impl_head(want, key, head, preds, frame, life, regions)?;
            }
            Head::Alias { key, generics, ty, defaults, const_params, slots, bound } => {
                self.file_alias_metadata(key, slots, bound).map_err(|e| HeadError::rows(want, e))?;
                self.maps.alias_defaults.insert(key, defaults).map_err(|e| HeadError::rows(want, e))?;
                self.maps.const_params.insert(key, const_params).map_err(|e| HeadError::rows(want, e))?;
                self.maps.aliases.insert(key, Some((generics, ty))).map_err(|e| HeadError::rows(want, e))?;
            }
            Head::AliasRefused { key, why } => {
                let text = core::str::from_utf8(&why).map_err(|error| FilingFailure::Detail(FilingCause::Text {
                    what: "a refused type alias whose why is not UTF-8", error,
                }))?;
                self.maps.aliases.insert(key, None).map_err(|e| HeadError::rows(want, e))?;
                self.maps.alias_gaps.insert(key, AliasGap { text: text.into(), why: None }).map_err(|e| HeadError::rows(want, e))?;
            }
            Head::FnRefused { key, why } => {
                let text = core::str::from_utf8(&why).map_err(|error| FilingFailure::Detail(FilingCause::Text {
                    what: "a refused member fn whose why is not UTF-8", error,
                }))?;
                self.fn_gaps.insert(key, Why::Program(text.into(), Range::new(0, 0))).map_err(|e| HeadError::rows(want, e))?;
                self.regions.file_refused(key).map_err(|e| HeadError::rows(want, e))?;
            }
            Head::TraitAlias { key, head } => {
                self.maps.trait_aliases.insert(key, head).map_err(|e| HeadError::rows(want, e))?;
            }
            Head::Opaque { key, fn_, index, preds, regions } => {
                if let Some(n) = regions.as_ref().and_then(|r| r.regions().opaque_captures) {
                    self.maps.opaque_lifetimes.insert(key, n).map_err(|e| HeadError::rows(want, e))?;
                }
                self.file_head_regions(key, regions).map_err(|e| HeadError::rows(want, e))?;
                if let Some(p) = preds {
                    self.preds.insert(key, blaze_own::Box::into_inner(p)).map_err(|e| HeadError::rows(want, e))?;
                }
                self.opaques.insert(key, (fn_, index)).map_err(|e| HeadError::rows(want, e))?;
            }
        }
        Ok(())
    }

    fn file_head_preds(&self, key: ItemKey, owner: Want, preds: Option<super::head_record::HeadPreds>) -> Result<(), RowsError> {
        if let Some(p) = preds {
            let p = blaze_own::Box::into_inner(p);
            self.record_where_const_owners(owner, &p.clauses)?;
            self.preds.insert(key, p)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn file_fn_head(
        &self,
        key: ItemKey,
        head: FnHead<'n>,
        preds: Option<super::head_record::HeadPreds>,
        static_: Option<tc::Mutbl>,
        regions: Option<super::head_record::FiledRegions>,
        misses: OwnedVec<'static, HeadMiss>,
    ) -> Result<(), RowsError> {
        self.file_head_regions(key, regions)?;
        // The signature's E0412s, as the store that made the head kept them: the
        // fn's own body check says them (front2 check.rs).
        if misses.is_empty() {
            self.type_misses.remove(&key);
        } else {
            self.type_misses.insert(key, misses)?;
        }
        let owner = if head.container.is_some() { Want::MemberFn(head.lib, key) } else { Want::Fn(head.lib) };
        self.file_head_preds(key, owner, preds)?;
        if let Some(m) = static_ {
            self.statics.insert(key, m)?;
        }
        // A free function's const parameters are read through `Maps` while a
        // body converts its generic arguments.  Imported fn heads carry that
        // row only in `FnHead::consts`, so publish it under the library key here.
        // Members keep their container's parameters in this field and must stay
        // out of the free-item map.
        if head.container.is_none() {
            self.maps.const_params.insert(head.lib, OwnedVec::from_slice_in(&head.consts, self.maps.alloc))?;
        }
        self.fns.insert(key, head)?;
        Ok(())
    }

    #[inline(never)]
    fn file_adt_head(
        &self,
        key: LibKey,
        row: AdtRow,
        defaults: OwnedVec<'static, Option<PTy>>,
        const_params: OwnedVec<'static, (u32, PTy)>,
        field_defaults: OwnedVec<'static, Option<ItemKey>>,
        preds: Option<super::head_record::HeadPreds>,
        life: Option<Result<super::lifetimes::AdtLife, super::lifetimes::LifeRefusal>>,
        fieldless: Option<u32>,
        regions: Option<super::head_record::FiledRegions>,
    ) -> Result<(), RowsError> {
        if let Some(l) = life {
            self.file_adt_life(key, l)?;
        }
        let ck = checker_of(key);
        self.file_head_regions(ck, regions)?;
        // The walk reads a library ADT's count from the names (D155, types.rs
        // `declared_lifetimes`), and this map only for a BODY-LOCAL one (no item in
        // the names world), whose row is the one home of its count.
        self.maps.adt_lifetimes.insert(ck, row.lifetimes)?;
        if let Some(n) = fieldless {
            self.maps.fieldless_enums.insert(ck, n)?;
        }
        self.maps.generics.insert(key, (row.generics, defaults))?;
        let mut variant_names = OwnedVec::new_in(self.tys.alloc());
        if row.kind == tc::AdtKind::Enum {
            variant_names.reserve_in(row.variants.len());
            for var in row.variants.iter() {
                variant_names.push_in(var.name);
            }
        }
        self.adt_declarations.insert(ck, AdtDeclaration { kind: row.kind, generics: row.generics, lifetimes: row.lifetimes, marks: row.marks, always_sized: row.always_sized, variant_names })?;
        self.maps.const_params.insert(key, const_params)?;
        self.field_defaults.insert(ck, field_defaults)?;
        self.file_head_preds(ck, Want::Adt(key), preds)?;
        self.publish_adt(key, row)?;
        Ok(())
    }

    fn has_variant_key(&self, key: ItemKey) -> bool {
        self.variant_non_exhaustive.contains_key(&key) || self.ctors.contains_key(&key)
    }

    // Constructor signatures and their owning ADTs can arrive in either order.
    fn validate_variant_owner(&self, key: ItemKey, owner: ItemKey) -> Result<(), &'static str> {
        if key == ItemKey(0) || key == owner || self.adts.contains_key(&key) || self.fns.contains_key(&key) {
            return Err("invalid variant key or collision with an ADT or function key");
        }
        if self.ctors.get(&key).is_some_and(|sig| sig.adt != owner)
            || self.variant_non_exhaustive.get(&key).is_some_and(|&(prior, _, _)| prior != owner)
        {
            return Err("a variant key belongs to another ADT");
        }
        Ok(())
    }

    fn validate_ctor(&self, sig: &CtorSig, row: &AdtRow, variant: &tc::Variant, consts: &[(u32, PTy)]) -> Result<(), FilingFailure> {
        if variant.ctor != tc::CtorKind::Tuple {
            return Err(FilingFailure::Shape("constructor key is not a tuple variant of its owner"));
        }
        if sig.generics != row.generics {
            return Err(FilingFailure::Shape("constructor generics disagree with its ADT"));
        }
        let fields = row.fields.as_slice().get(variant.fields.range()).ok_or(FilingFailure::Shape("invalid tuple field range"))?;
        if sig.inputs.len() != fields.len() || !sig.inputs.iter().copied().eq(fields.iter().map(|field| field.ty)) {
            return Err(FilingFailure::Shape("constructor inputs disagree with its variant fields"));
        }
        // Match the identity substitution built by adt() without interning new types.
        let tys = self.tys.view();
        let Some(&PNode::Adt(owner, args)) = tys.get(sig.output) else {
            return Err(FilingFailure::Shape("constructor output is not an ADT"));
        };
        if owner != sig.adt || args.len != row.generics {
            return Err(FilingFailure::Shape("constructor output disagrees with its ADT"));
        }
        let args = tys.list(args).map_err(|error| FilingFailure::Detail(FilingCause::Arguments(Box::new(error))))?;
        let mut cursor = 0;
        for (i, &arg) in (0..row.generics).zip(args) {
            if tys.get(arg) != Some(&param_node(consts, &mut cursor, i)) {
                return Err(FilingFailure::Shape("constructor output arguments disagree with its ADT parameters"));
            }
        }
        Ok(())
    }

    // Check the complete row before replacing any constructor or marker.
    fn validate_adt_publication(&self, owner: ItemKey, row: &AdtRow, consts: &[(u32, PTy)]) -> Result<(), FilingFailure> {
        row.validate_variant_keys(owner, self.work_alloc()).map_err(FilingFailure::Shape)?;
        if self.has_variant_key(owner) {
            return Err(FilingFailure::Shape("an ADT key is already a variant key"));
        }
        let mut matched = 0;
        for (variant, &marked) in row.variants.iter().zip(row.variant_non_exhaustive.iter()) {
            self.validate_variant_owner(variant.key, owner).map_err(FilingFailure::Shape)?;
            if let Some(sig) = self.ctors.get(&variant.key) {
                self.validate_ctor(sig, row, variant, consts)?;
                matched += 1;
            }
            if let Some(&(_, prior, prior_ctor)) = self.variant_non_exhaustive.get(&variant.key) {
                if prior_ctor != variant.ctor {
                    return Err(FilingFailure::Shape("conflicting constructor kind for a variant key"));
                }
                if prior != marked {
                    return Err(FilingFailure::Shape("conflicting non-exhaustive marker for a variant key"));
                }
            }
        }
        // Row keys are unique and each match has this owner. Equality therefore
        // proves coverage without walking constructors belonging to other ADTs.
        if matched != self.ctors.count_for(owner) {
            return Err(FilingFailure::Shape("a constructor claiming this ADT has no matching variant key"));
        }
        Ok(())
    }

    /// Live lowering and frozen imports publish the same variant-key answers.
    fn publish_adt(&self, lib: LibKey, row: AdtRow) -> Result<(), RowsError> {
        let key = checker_of(lib);
        if let Some(old) = self.adts.get(&key) {
            for variant in old.variants.iter() {
                self.variant_non_exhaustive.remove(&variant.key);
                if variant.ctor == tc::CtorKind::Tuple {
                    self.ctors.tuples.remove(&variant.key);
                }
            }
        }
        for (index, (variant, &marked)) in row.variants.iter().zip(row.variant_non_exhaustive.iter()).enumerate() {
            self.variant_non_exhaustive.insert(variant.key, (key, marked, variant.ctor))?;
            if variant.ctor == tc::CtorKind::Tuple {
                self.ctors.tuples.insert(variant.key, (lib, index))?;
            }
        }
        self.adts.insert(key, row)?;
        Ok(())
    }

    fn file_head_regions(&self, key: ItemKey, regions: Option<super::head_record::FiledRegions>) -> Result<(), RowsError> {
        if let Some(r) = regions {
            file_regions(self, key, Ok(r))?;
        }
        Ok(())
    }

    #[inline(never)]
    fn file_trait_assoc_sides(
        &self,
        want: Want,
        at: HeadAt,
        key: LibKey,
        trait_generics: u32,
        extra: Option<&TraitExtra>,
        const_params: &[(u32, PTy)],
        assoc_side: OwnedVec<'static, super::head_record::AssocSide>,
    ) -> Result<(), HeadError> {
        use super::head_record::AssocRegions;
        let work = self.work_alloc();
        if assoc_side.is_empty() {
            return Ok(());
        }
        let items = extra.map(|def| def.assoc_items(work));
        for side in assoc_side {
            let item = items.as_ref().and_then(|map| map.0.get(&side.name)).copied();
            let required = |what: &'static str| item.ok_or_else(|| HeadError::filed(want, at, what));
            if let Some(n) = side.generics {
                self.maps.assoc_generics.insert((key, side.name), n).map_err(|e| HeadError::rows(want, e))?;
            }
            if let Some(w) = side.where_ {
                self.maps.assoc_where.insert((key, side.name), w).map_err(|e| HeadError::rows(want, e))?;
            }
            if let (Some(item), Some(generics)) = (item, side.generics) {
                if generics != 0 {
                    let mut checker = OwnedVec::with_capacity_in(const_params.len() + side.consts.as_ref().map_or(0, |c| c.len()), self.tys.alloc());
                    checker.extend_from_slice_in(const_params);
                    if let Some(own) = &side.consts {
                        checker.extend(own.iter().map(|&(i, t)| (trait_generics + i, t)));
                    }
                    self.gat_const_params.insert(item, checker).map_err(|e| HeadError::rows(want, e))?;
                }
            }
            if let Some(c) = side.consts {
                self.maps.assoc_consts.insert((key, side.name), c).map_err(|e| HeadError::rows(want, e))?;
            }
            // Its item bounds (form 11), under its key as `Store::trait_members`
            // files them (the decoder refuses bounds with no members row).
            if let Some(b) = side.bounds {
                let item = required("an associated type's item bounds with no members row")?;
                self.preds.insert(item, blaze_own::Box::into_inner(b)).map_err(|e| HeadError::rows(want, e))?;
            }
            // Its item-bound regions state (form 37), under its key as
            // `Store::trait_members` files it.
            match side.regions {
                AssocRegions::None => {}
                AssocRegions::Laid(r) => {
                    let item = required("an associated type's regions with no members row")?;
                    self.regions.file(item, r).map_err(|e| HeadError::rows(want, e))?;
                }
                AssocRegions::Unlaid(u) => {
                    let item = required("an associated type's unlaid regions with no members row")?;
                    self.regions.file_unlaid(item, u, u.name()).map_err(|e| HeadError::rows(want, e))?;
                }
                AssocRegions::HeadRefused => {
                    let item = required("an associated type's refused regions with no members row")?;
                    self.regions.file_refused(item).map_err(|e| HeadError::rows(want, e))?;
                }
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn file_trait_head(
        &self,
        want: Want,
        at: HeadAt,
        key: LibKey,
        head: TraitHead,
        extra: Option<TraitExtra>,
        supers: OwnedVec<'static, (LibKey, List)>,
        super_lifetimes: Option<SuperLifetimes>,
        const_params: OwnedVec<'static, (u32, PTy)>,
        preds: Option<super::head_record::HeadPreds>,
        assoc_side: OwnedVec<'static, super::head_record::AssocSide>,
        life: Option<Result<super::lifetimes::ContainerLife, super::lifetimes::LifeRefusal>>,
        regions: Option<super::head_record::FiledRegions>,
    ) -> Result<(), FilingFailure> {
        let ck = checker_of(key);
        // Its declared counts are the names' (D155, types.rs `declared_lifetimes`):
        // the record carries none and nothing is filed for them.
        if let Some(Ok(l)) = &life {
            // Its members' container group and names (D148), as `trait_head` files
            // them: its declared lifetimes.
            // A trait has no regions side here: its record's lifetime names that do
            // not line up are the record's own error.
            self.restore_container(ck, l, regions.as_ref(), None).map_err(|error| error.fatal(self, ck))?;
        }
        if let Some(l) = life {
            self.file_container_life(ck, l).map_err(|e| HeadError::rows(want, e))?;
        }
        self.file_head_regions(ck, regions).map_err(|e| HeadError::rows(want, e))?;
        self.file_trait_assoc_sides(want, at, key, head.generics, extra.as_ref(), &const_params, assoc_side)?;
        // Filed with its members (`Store::trait_members`), as `trait_defs` is.
        if extra.is_some() || !supers.is_empty() {
            self.maps.supers.insert(key, supers).map_err(|e| HeadError::rows(want, e))?;
            let super_projs = match &extra {
                Some(x) => extract_super_projs(self.tys.view(), &x.supertraits, self.maps.alloc),
                None => OwnedVec::new_in(self.maps.alloc),
            };
            if !super_projs.is_empty() {
                record_super_proj_regions_from_reader(&self.maps, &self.regions, self.tys.view(), ck).map_err(|e| HeadError::rows(want, e))?;
            }
            self.maps.super_projs.insert(key, super_projs).map_err(|e| HeadError::rows(want, e))?;
        }
        if let Some(sl) = super_lifetimes {
            self.maps.super_lifetimes.insert(key, sl).map_err(|e| HeadError::rows(want, e))?;
        }
        if let Some(x) = extra {
            self.trait_defs.insert(ck, x).map_err(|e| HeadError::rows(want, e))?;
            self.maps.trait_members_made.insert(key, ()).map_err(|e| HeadError::rows(want, e))?;
        }
        self.file_head_preds(ck, Want::Members(key), preds).map_err(|e| HeadError::rows(want, e))?;
        self.maps.const_params.insert(key, const_params).map_err(|e| HeadError::rows(want, e))?;
        self.maps.traits.insert(key, head).map_err(|e| HeadError::rows(want, e))?;
        Ok(())
    }

    #[inline(never)]
    fn file_impl_head(
        &self,
        want: Want,
        key: ItemKey,
        head: ImplHead,
        preds: Option<super::head_record::HeadPreds>,
        frame: Option<MemberFrame>,
        life: Option<Result<super::lifetimes::ContainerLife, super::lifetimes::LifeRefusal>>,
        mut regions: Option<super::head_record::FiledRegions>,
    ) -> Result<(), FilingFailure> {
        let lib = want.key();
        if key != checker_of(lib) {
            return Err(FilingFailure::Shape("an impl other than the cell's own"));
        }
        // Its members' container group and names (D148), as `impl_` files them: the
        // group is its filed regions' count, when they were made.
        // A disagreement there is the regions' and never the head's (D148: the
        // erased head is whole): the head is filed, its regions refused by name
        // (`RegionsUnread`), and its members' scope made from its header's text
        // when a member is first made (`impl_scope_from_text`, over no regions).
        if let Some(Ok(l)) = &life {
            if let Err(error) = self.restore_container(key, l, regions.as_ref(), Some(head.self_ty)) {
                let what = error.retain(self, key)?;
                regions = None;
                self.container_regions.remove(&key);
                self.container_scopes.remove(&key);
                self.regions.file_unlaid(key, super::head_record::Unlaid::Disagree, what).map_err(|e| HeadError::rows(want, e))?;
            }
        }
        if let Some(l) = life {
            self.file_container_life(key, l).map_err(|e| HeadError::rows(want, e))?;
        }
        self.file_head_regions(key, regions).map_err(|e| HeadError::rows(want, e))?;
        if let Some(f) = frame {
            self.maps.const_params.insert(lib, OwnedVec::from_slice_in(&f.consts, self.maps.alloc)).map_err(|e| HeadError::rows(want, e))?;
            self.member_frames.insert(key, f).map_err(|e| HeadError::rows(want, e))?;
        }
        self.file_head_preds(key, Want::Impl(lib), preds).map_err(|e| HeadError::rows(want, e))?;
        self.impls.insert(key, head).map_err(|e| HeadError::rows(want, e))?;
        Ok(())
    }

    fn file_alias_metadata(&self, key: LibKey, slots: Option<AliasRegions>, bound: Option<blaze_effects::EffectSet>) -> Result<(), RowsError> {
        if let Some(bound) = bound {
            self.maps.alias_effects.insert(key, bound)?;
        } else {
            self.maps.alias_effects.remove(&key);
        }
        match slots {
            Some(laid) => {
                self.maps.alias_slots.insert(key, laid)?;
            }
            None => {
                self.maps.alias_slots.remove(&key);
            }
        }
        Ok(())
    }

    /// A restored trait's or impl's `container_regions` and `container_scopes` (D148), from its
    /// record's lifetime part `life` and, for an impl (`impl_`), its filed regions and self
    /// type: what `trait_head` and `impl_` file when they make the head, so a member made fresh
    /// under a restored container is numbered as it would be under a fresh one. Where the two
    /// records meet (the lifetime part's names, the regions' group) they must agree; where they
    /// do not, the refusal is returned by name and nothing is filed: for an impl the caller
    /// refuses its regions softly (its erased head is whole and filed), for a trait it is the
    /// record's error.
    ///
    /// The self type is NOT compared position by position: the lifetime part counts in its own
    /// grain (lifetimes.rs `Reader::count`: one `Hidden` position per projection, opaque or
    /// trait object, one per ADT under `Grain::OnePerAdt`), the regions in the one region
    /// counter's (`regions::slots`: a projection `<T as AsULE>::ULE` has its trait's, its own
    /// and its arguments' slots, none here), so `impl<T: AsULE> AsRef<..> for &[T::ULE]` is two
    /// positions in one and one slot in the other, both right. A fresh impl (`impl_`) never
    /// compared them; the members' `Self` is the regions' self column alone.
    fn restore_container(&self, ck: ItemKey, life: &super::lifetimes::ContainerLife, regions: Option<&super::head_record::FiledRegions>, self_ty: Option<PTy>) -> Result<(), ContainerError> {
        let alloc = self.tys.alloc();
        // Its declared lifetimes' names in declaration order.
        let (mut names, mut seen) = with alloc = alloc {
            let count = usize::try_from(life.lifetimes).map_err(|_| "a container's lifetime names disagree with its declared count")?;
            if count != life.names.len() {
                return Err("a container's lifetime names disagree with its declared count".into());
            }
            (guard(CapVec::from_elem(Name(0), count), alloc), guard(CapVec::from_elem(false, count), alloc))
        };
        for &(hash, i) in life.names.iter() {
            let i = usize::try_from(i).map_err(|_| "a container's lifetime name past its declared count")?;
            let slot = seen.0.get_mut(i).ok_or("a container's lifetime name past its declared count")?;
            if *slot {
                return Err("a container's lifetime index named twice".into());
            }
            *slot = true;
            *names.0.get_mut(i).ok_or("missing lifetime name slot")? = Name(hash);
        }
        if seen.0.iter().any(|s| !s) {
            return Err("a container's declared lifetime with no name".into());
        }
        // Where the lifetime part and the filed regions meet: the group holds the declared
        // and the self type's elided lifetimes (both count an elided header lifetime as one
        // anonymous parameter after the declared ones; the regions' group also counts those
        // the trait reference elides, so it may be larger).
        if let (Some(r), Some(_)) = (regions, self_ty) {
            let h = r.regions();
            if h.impl_header.is_none() {
                return Err("an impl's filed regions with no header columns".into());
            }
            let declared_and_self = life.lifetimes.checked_add(life.elided).ok_or("an impl's lifetime counts past u32")?;
            if h.params.count() < declared_and_self {
                return Err("an impl whose lifetime part and filed regions disagree on its group (D148)".into());
            }
        }
        self.file_container(ck, &names.0, regions, self_ty)
    }

    /// The `container_regions` and `container_scopes` of the trait or impl `ck` (D148) whose
    /// declared lifetimes are `names` (declaration order) and, for an impl, whose
    /// filed regions (none: refused) and self type are given: what `trait_head` and `impl_`
    /// file when they make the head. A trait's group is its declared lifetimes; an impl's, its
    /// filed regions' count (declared, then each lifetime elided in its header).
    fn file_container(&self, ck: ItemKey, names: &[Name], regions: Option<&super::head_record::FiledRegions>, self_ty: Option<PTy>) -> Result<(), ContainerError> {
        let alloc = self.tys.alloc();
        let declared = blaze_own::blaze_int::len32(names.len()).map_err(ContainerError::LifetimeCount)?;
        let mut owned: OwnedVec<'static, Name> = OwnedVec::with_capacity_in(names.len(), alloc);
        owned.extend_from_slice_in(names);
        let container = match (self_ty, regions) {
            // A trait's group is its declared lifetimes (`ContainerRegions::of_header`).
            (None, filed) => {
                let param_bounds = match filed {
                    Some(r) => extract_container_param_bounds(self.tys.view(), &r.regions().clauses, alloc),
                    None => OwnedVec::new_in(alloc),
                };
                Some(ContainerRegions { names: owned, count: declared, self_regions: None, self_binders: 0, trait_regions: None, param_bounds })
            }
            // An impl's whose regions were refused has none (its members' are refused by name).
            (Some(_), None) => None,
            (Some(self_ty), Some(r)) => {
                let h = r.regions();
                let Some((self_col, trait_col)) = h.impl_header.as_ref() else {
                    return Err("an impl's filed regions with no header columns".into());
                };
                let count = h.params.count();
                if count < declared {
                    return Err("an impl whose filed regions number fewer lifetimes than it declares (D148)".into());
                }
                // Counted by the counts the record's own columns were laid by (the self column
                // is over the self type), never by the heads this store has made so far: a
                // restored impl's self type may name an ADT or trait not made in this run.
                if self_col.ty() != self_ty {
                    return Err("an impl's filed self column is not over its head's self type (D148)".into());
                }
                let mut binders = 0u32;
                tc::regions::each_slot_node(self.tys.view(), self_ty, r.arity(), alloc, &mut |_, node, _| {
                    binders += u32::from(super::types::is_binder(node));
                    Ok(())
                })
                .map_err(|error| ContainerError::Disagree { refusal: RegionsRefusal::Region(error), what: "an impl's self type whose region slots its own record does not count (D148)" })?;
                let mut self_regions: OwnedVec<'static, Region> = OwnedVec::with_capacity_in(self_col.as_slice().len(), alloc);
                self_regions.extend_from_slice_in(self_col.as_slice());
                let trait_regions = trait_col.as_ref().map(|t| {
                    let mut v: OwnedVec<'static, Region> = OwnedVec::with_capacity_in(t.as_slice().len(), alloc);
                    v.extend_from_slice_in(t.as_slice());
                    v
                });
                let param_bounds = extract_container_param_bounds(self.tys.view(), &h.clauses, alloc);
                Some(ContainerRegions { names: owned, count, self_regions: Some(self_regions), self_binders: binders, trait_regions, param_bounds })
            }
        };
        // The members' scope: declared names, then the whole group (as `impl_` files it).
        let group = container.as_ref().map_or(declared, |c| c.count);
        let scope = Scope::container(names, group, alloc).map_err(|error| ContainerError::Disagree { refusal: error, what: "a container's lifetime names past its group" })?;
        match container {
            Some(c) => {
                self.container_regions.insert(ck, c).map_err(ContainerError::Rows)?;
            }
            None => {
                self.container_regions.remove(&ck);
            }
        }
        self.container_scopes.insert(ck, scope).map_err(ContainerError::Rows)?;
        Ok(())
    }

    /// [`Store::file_container`] for the impl `impl_`, whose head is filed, from its header's
    /// text: its declared lifetimes' names (`lifetime_names`, as `impl_` reads them) beside its
    /// filed regions and self type. For an impl restored from a record that holds no lifetime
    /// part (made only when asked), before a member fn of it is made.
    fn impl_scope_from_text<S: NamesSource<'n>>(&self, names: S, impl_: LibKey) -> Result<(), HeadError> {
        let ck = checker_of(impl_);
        let (want, at) = (Want::Impl(impl_), HeadAt::Impl(ck));
        let text = match self.locals.head_of(impl_) {
            Some(local) => local?.1,
            None => names.signature_text_of(impl_).ok_or(HeadError::NoText(impl_))?.text,
        };
        let mut life_names: OwnedVec<'static, Name> = OwnedVec::new_in(self.tys.alloc());
        let mut scratch = self.take_parse_scratch();
        let life_res = with_lowered_in(&mut scratch, names, impl_, text, blaze_zir::body::ItemContext::TopLevel, |v| lifetime_names(v, &mut life_names));
        self.put_parse_scratch(scratch);
        life_res?.map_err(|why| HeadError::item(impl_, why))?;
        let self_ty = self.impls.get(&ck).ok_or_else(|| HeadError::filed(want, at, "an impl's members' scope asked before its head is filed"))?.self_ty;
        // Filed regions that do not fit the head are the regions' refusal, never the head's
        // (D148): they are refused by name and the scope is made over none (its members'
        // regions are then refused by name, `RegionRefusal::NoContainer`). Only a names-side
        // error (more names than the group) is the head's.
        if let Some(r) = self.regions.made(ck) {
            if let Err(error) = self.file_container(ck, &life_names, Some(r), Some(self_ty)) {
                let what = error.retain(self, ck).map_err(|why| why.public(want, at))?;
                self.regions.file_unlaid(ck, super::head_record::Unlaid::Disagree, what).map_err(|e| HeadError::rows(want, e))?;
            }
        }
        if self.container_scopes.contains_key(&ck) {
            return Ok(());
        }
        self.file_container(ck, &life_names, None, Some(self_ty)).map_err(|error| error.fatal(self, ck).public(want, at))
    }

    /// The `(LibKey, scanned_text)` head owner for a top-level library item whose head or body
    /// may hold item- or macro-bearing const blocks (`blaze_scope::task::lower::BodySrc::of`).
    fn head_owner_item<S: NamesSource<'n>>(names: S, key: LibKey) -> Option<(LibKey, &'n str)> {
        let it = names.seeded_text_of(key)?;
        let detail = names.detail_of(key)?;
        match detail {
            ItemDetail::Impl => it.impl_header.filter(|h| blaze_zir::nested::has_writing_block(h)).map(|h| (key, h)),
            ItemDetail::Trait => {
                // Keep seeded_text_of and detail_of above the memo. Other
                // freezes over this reader have independent read recorders.
                let scan = || {
                    let head = blaze_zir::nested::trait_head(it.text);
                    blaze_zir::nested::has_writing_block(head).then_some(head.len())
                };
                let len = match names.obligation_records() {
                    Some(records) => records.trait_header_len(key, scan),
                    None => scan(),
                }?;
                Some((key, it.text.get(..len)?))
            }
            ItemDetail::TraitAlias => blaze_zir::nested::has_writing_block(it.text).then_some((key, it.text)),
            ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union => blaze_zir::nested::adt_has_writing_block(it.text).then_some((key, it.text)),
            ItemDetail::TypeAlias | ItemDetail::Fn { .. } | ItemDetail::Const { .. } | ItemDetail::Static { .. } =>
                Self::head_owner_member(key, detail, it.text),
            ItemDetail::Mod { .. } | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. }
            | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef | ItemDetail::MacroCall { .. }
            | ItemDetail::Variant { .. } | ItemDetail::Field { .. } | ItemDetail::Error | ItemDetail::Unhandled { .. } => None,
        }
    }

    /// The `(member_lib, member_text)` head owner for an associated `fn`, `const`, or `type`
    /// member (or free `fn`/`const`/`static`) whose head or body may hold item- or macro-bearing
    /// const blocks.
    fn head_owner_member(member_lib: LibKey, detail: ItemDetail, text: &'n str) -> Option<(LibKey, &'n str)> {
        match detail {
            ItemDetail::TypeAlias => blaze_zir::nested::has_writing_block(text).then_some((member_lib, text)),
            ItemDetail::Fn { body_holds_items } | ItemDetail::Const { body_holds_items } | ItemDetail::Static { body_holds_items } => {
                (body_holds_items || blaze_zir::nested::has_writing_block(text)).then_some((member_lib, text))
            }
            ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait | ItemDetail::TraitAlias
            | ItemDetail::Impl | ItemDetail::Mod { .. } | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. }
            | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef | ItemDetail::MacroCall { .. }
            | ItemDetail::Variant { .. } | ItemDetail::Field { .. } | ItemDetail::Error | ItemDetail::Unhandled { .. } => None,
        }
    }

    /// A trait alias's head (`trait A<T> = B<T> + C where ..;`): its generics (`Self` first)
    /// and the clauses it stands for, read in its own module as a trait's supertraits and where
    /// clauses are, with `Self` = `Param(0)`. An alias named in them is made first
    /// ([`Why::Need`]), so its clauses arrive expanded; aliases naming each other in a cycle
    /// are [`Store::ensure`]'s `HeadError::Cycle`.
    fn trait_alias<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, key: LibKey, module: LibKey, v: &ZirBodyView<'_>) -> Result<(), Why> {
        let whole = Range::new(0, 0);
        let alloc = self.tys.alloc();
        let mut ps = OwnedVec::new_in(alloc);
        let mut cs = OwnedVec::new_in(alloc);
        let marks = self.marks(names, key, v.item())?;
        let owner = Self::head_owner_item(names, key);
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: key, owner_key: Some(checker_of(key)), expanded: None, expanded_marks: None };
        let own = own_generics(&b, &mut self.tys, module, v, 1, &mut ps, &mut cs)?;
        let me = intern(&mut self.tys, PNode::Param(0))?;
        let env = Env { module, params: &ps, bounds: Bounds::Building(&[]), self_: SelfTy::Ty(me, None), self_assoc: &[], anon: &[], consts: &cs, body: None };
        let mut bounds = OwnedVec::new_in(alloc);
        b.param_bounds_in(&mut self.tys, &env, v, 1, &mut bounds)?;
        let env = Env { bounds: Bounds::Done(&bounds), ..env };
        let mut preds = Preds::new_in(Scope::item(v, None, 0, alloc).map_err(Why::Regions)?);
        // `sized` is not given: an alias adds no implied `Sized` on its own parameters (a use
        // stands for what is written).
        b.predicates(&mut self.tys, &env, v, 1, Some(me), None, &mut preds)?;
        if !preds.conds.is_empty() {
            return Err(Why::Unsupported("`where const` in a trait alias", whole));
        }
        let mut traits = OwnedVec::new_in(alloc);
        for c in preds.clauses.iter() {
            let PClause::Trait { trait_, args } = *c else { continue };
            let first = self.tys.view().list(args)
                .map_err(|error| Why::Program(format!("invalid clause list: {error:?}").into_boxed_str(), whole))?
                .first().copied();
            if first == Some(me) {
                let lib = keys.library_in(names, trait_).ok_or(Why::Program(format!("the trait {trait_:?} has no library key").into_boxed_str(), whole))?;
                traits.push_in((lib, args));
            }
        }
        let super_lifetimes = extract_super_lifetimes(&b, &env, v, true, self.maps.alloc)?;
        self.maps.trait_aliases.insert(key, TraitAliasHead { generics: own + 1, clauses: preds.clauses, traits, super_lifetimes })?;
        self.maps.const_params.insert(key, cs)?;
        Ok(())
    }

    /// A free type alias's head: its generics and the aliased type, read in the alias's own
    /// module with its own parameters (a bound on an alias's parameter binds nothing).
    fn alias<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, key: LibKey, module: LibKey, v: &ZirBodyView<'_>) -> Result<(), Why> {
        let a = self.tys.alloc();
        let mut ps = OwnedVec::new_in(a);
        let mut cs = OwnedVec::new_in(a);
        let marks = self.marks(names, key, v.item())?;
        let owner = Self::head_owner_item(names, key);
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: key, owner_key: Some(checker_of(key)), expanded: None, expanded_marks: None };
        let generics = own_generics(&b, &mut self.tys, module, v, 0, &mut ps, &mut cs)?;
        // A free `type T;` with no type is an extern type (the Reference, "Type aliases": a
        // free alias without a type is an error, so the only accepted form is a foreign item:
        // feature `extern_types`, core's `unsafe extern "C" { pub type Code; }`, the pointee of
        // `FnPtr::as_ptr`'s `NonNull<Code>`). It is its own nominal type with no size, no
        // fields and no generics (rustc refuses a generic one, E0044): `PNode::Foreign` of its
        // own key, which a path naming it reads as an alias of no parameters stands for.
        // GAP (named): the outline does not say whether the item is in an `extern` block, so
        // a typeless free alias outside one (which rustc refuses) is read the same way.
        let Some(t) = v.head_opt(head::TY) else {
            if generics != 0 {
                return Err(Why::Unsupported("an extern type with generic parameters (rustc: E0044)", Range::new(0, 0)));
            }
            let foreign = intern(&mut self.tys, PNode::Foreign(checker_of(key)))?;
            // No parameters: no defaults row (read as none) and no region slots.
            self.file_alias_metadata(key, None, None)?;
            self.maps.aliases.insert(key, Some((0, foreign)))?;
            self.maps.const_params.insert(key, cs)?;
            return Ok(());
        };
        // A bound on an alias's parameter is not checked where the alias is used, but it is
        // what `T::X` in the aliased type is read through (core's `ChangeOutputType`).
        let env = Env { module, params: &ps, bounds: Bounds::Building(&[]), self_: SelfTy::None, self_assoc: &[], anon: &[], consts: &cs, body: None };
        let mut bounds = OwnedVec::new_in(a);
        b.param_bounds_in(&mut self.tys, &env, v, 0, &mut bounds)?;
        let env = Env { bounds: Bounds::Done(&bounds), ..env };
        // Its parameters' defaults (`type Result<T, E = Error>`): a path leaving them out takes
        // them, as a struct's (types.rs `with_defaults`).
        let mut defaults = OwnedVec::new_in(a);
        own_defaults(&b, &mut self.tys, &env, v, 0, &mut defaults)?;
        // Each `impl Trait` the alias's type writes is one opaque of the alias (super::tait).
        let alias_ck = checker_of(key);
        let opaques = super::tait::alias_opaques(&mut self.tys, v, lf::TypeId(t), alias_ck, generics, &cs, a)?;
        let env = Env { anon: &opaques, ..env };
        let ty = b.ty(&mut self.tys, &env, v, lf::TypeId(t))?;
        // Its type's regions over its own lifetimes (D148), read where a path names it.
        let slots = alias_slots(&b, &mut self.tys, &env, v, lf::TypeId(t), a)?;
        let mut pointer = None;
        if matches!(self.tys.view().get(ty), Some(PNode::FnPtr(..))) {
            pointer = Some(lf::TypeId(t));
        } else if let Some(&PNode::Param(mut slot)) = self.tys.view().get(ty)
            && let Ok(index) = usize::try_from(slot)
            && let Some(Some(default)) = defaults.as_slice().get(index)
            && matches!(self.tys.view().get(*default), Some(PNode::FnPtr(..)))
        {
            for &row in v.rows(v.list(head::GENERICS))? {
                match lf::GenericParam::decode(row)? {
                    lf::GenericParam::Lifetime { .. } => {}
                    lf::GenericParam::Type { default, .. } if slot == 0 => {
                        pointer = default;
                        break;
                    }
                    lf::GenericParam::Const { .. } if slot == 0 => break,
                    lf::GenericParam::Type { .. } | lf::GenericParam::Const { .. } => slot -= 1,
                }
            }
        }
        let bound = if let Some(pointer) = pointer {
            let edition = names.crate_of(key).or_else(|| names.crate_of(module))
                .and_then(|krate| names.blaze_edition(krate));
            pointer_bound(&b, self.tys.view(), &env, v, pointer, effect_edition(edition))?
        } else {
            None
        };
        let scope = Scope::item(v, None, 0, a).map_err(Why::Regions)?;
        for o in super::tait::alias_opaque_preds(&b, &mut self.tys, &env, v, alias_ck, &opaques, self.sized, &scope, a)? {
            self.preds.insert(o.key, o.preds)?;
            self.opaques.insert(o.key, (alias_ck, o.index))?;
        }
        self.register_record_defaults(names, keys, key, alias_ck, owner, &env, marks, v)?;
        self.maps.alias_defaults.insert(key, defaults)?;
        self.file_alias_metadata(key, slots, bound)?;
        self.maps.aliases.insert(key, Some((generics, ty)))?;
        self.maps.const_params.insert(key, cs)?;
        Ok(())
    }

    fn adt_kind(detail: ItemDetail) -> Result<tc::AdtKind, Why> {
        match detail {
            ItemDetail::Struct => Ok(tc::AdtKind::Struct),
            ItemDetail::Enum => Ok(tc::AdtKind::Enum),
            ItemDetail::Union => Ok(tc::AdtKind::Union),
            ItemDetail::Fn { .. } | ItemDetail::Const { .. } | ItemDetail::Static { .. } | ItemDetail::TypeAlias
            | ItemDetail::Trait | ItemDetail::TraitAlias | ItemDetail::Impl | ItemDetail::Mod { .. } | ItemDetail::Use { .. }
            | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef
            | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. } | ItemDetail::Field { .. } | ItemDetail::Error
            | ItemDetail::Unhandled { .. } => Err(Why::Unsupported(crate::front_words::detail_name(detail), Range::new(0, 0))),
        }
    }

    /// A struct's, enum's or union's head: its type parameter count and each one's default,
    /// lowered over the parameters before it (`struct Vec<T, A: Allocator = Global>`).
    fn adt_head<S: NamesSource<'n>>(&mut self, names: S, key: LibKey, module: LibKey, v: &ZirBodyView<'_>, detail: ItemDetail) -> Result<(), Why> {
        let alloc = self.tys.alloc();
        let mut ps = OwnedVec::new_in(alloc);
        let mut cs = OwnedVec::new_in(alloc);
        let marks = self.marks(names, key, v.item())?;
        let owner = Self::head_owner_item(names, key);
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: key, owner_key: Some(checker_of(key)), expanded: None, expanded_marks: None };
        let g = own_generics(&b, &mut self.tys, module, v, 0, &mut ps, &mut cs)?;
        let env = Env { module, params: &ps, bounds: Bounds::Building(&[]), self_: SelfTy::None, self_assoc: &[], anon: &[], consts: &cs, body: None };
        let mut defaults = OwnedVec::new_in(alloc);
        own_defaults(&b, &mut self.tys, &env, v, 0, &mut defaults)?;
        // A fieldless enum is filed before its generics are: a path to it has a type only
        // once `generics` holds it, and `own_generics` then finds it here.
        if let Some(variants) = super::const_enum::fieldless(names, key, v, g)? {
            self.maps.fieldless_enums.insert(checker_of(key), variants)?;
        }
        let mut coherence = CoherenceMarks::default();
        for &attr in v.rows(v.list(head::ATTRS))? {
            coherence.attribute(v.text_at(v.attr(attr)?.path)?.trim());
        }
        let lifetimes = super::borrows::declared_lifetimes(v)?;
        let kind = Self::adt_kind(detail)?;
        let always_sized = is_always_sized_tail(v, detail)?;
        let mut variant_names = OwnedVec::new_in(alloc);
        if kind == tc::AdtKind::Enum {
            let rows = v.rows(v.list(head::FIELDS))?;
            variant_names.reserve_in(rows.len());
            for &row in rows {
                let var = lf::Variant::decode(row)?;
                let name = v.name_text(var.name)?;
                let name = name.strip_prefix("r#").unwrap_or(name);
                variant_names.push_in(Name::of(name));
            }
        }
        self.adt_declarations.insert(checker_of(key), AdtDeclaration { kind, generics: g, lifetimes, marks: coherence, always_sized, variant_names })?;
        // L1b: heads_regions call point (an ADT head: `adt_regions`, its fields' columns and
        // clauses, filed under `checker_of(key)`).
        self.maps.generics.insert(key, (g, defaults))?;
        self.maps.const_params.insert(key, cs)?;
        // The declared count of a BODY-LOCAL ADT only (one the names world holds no item for):
        // every other ADT's is the names' (D155, types.rs `declared_lifetimes`, which asks
        // the same question to choose). Last, after every refusal above.
        if names.key_beginning(checker_of(key).0.to_be_bytes()).is_none() {
            self.maps.adt_lifetimes.insert(checker_of(key), lifetimes)?;
        }
        Ok(())
    }

    fn trait_head<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, key: LibKey, module: LibKey, v: &ZirBodyView<'_>) -> Result<(), Why> {
        let whole = Range::new(0, 0);
        let written = head_word(v, head::FLAGS)?;
        if written & sig::TRAIT_ALIAS != 0 {
            return Err(Why::Unsupported("a trait alias", whole));
        }
        let mut flags = 0;
        let lifetimes = super::borrows::declared_lifetimes(v)?;
        if lifetimes != 0 {
            flags |= tc::TraitFlags::LIFETIME_PARAMS;
        }
        // Its members' fns number the trait's lifetimes first (`regions::Numbering`'s
        // container group); `Self` is a type parameter and has no region position.
        let container = ContainerRegions::of_header(v, None, self.tys.alloc())?;
        // The same names as its members' clauses read them (D148; heads_regions.rs `Scope`).
        self.container_scopes.insert(checker_of(key), Scope::item(v, None, 0, self.tys.alloc()).map_err(Why::Regions)?)?;
        if written & sig::AUTO != 0 {
            flags |= tc::TraitFlags::AUTO | tc::TraitFlags::COINDUCTIVE;
        }
        if written & sig::UNSAFE != 0 {
            flags |= tc::TraitFlags::UNSAFE;
        }
        // RFC 1156 ("Default trait object lifetimes"): record direct `Self: 'static` and
        // `Self: 'lt_i` bounds from both supertrait bounds and `where Self: ..` clauses.
        let work = self.work_alloc();
        let mut outlives = guard(blaze_hash::cap::Set::new(), work);
        let mut record_self_lt = |nm: lf::NameIdx, binder: Option<lf::List>| -> Result<(), Why> {
            if v.name_text(nm)? == "'static" {
                flags |= tc::TraitFlags::SELF_STATIC;
                return Ok(());
            }
            let h = v.name(nm)?;
            if let Some(b) = binder {
                if binder_has_name(v, b, h)? {
                    return Ok(());
                }
            }
            with alloc = work { outlives.0.insert(Name(h)); }
            Ok(())
        };
        for &b in v.rows(v.list(head::BOUNDS))? {
            if let lf::Bound::Lifetime(nm) = lf::Bound::decode(b)? {
                record_self_lt(nm, None)?;
            }
        }
        for &w in v.rows(v.list(head::WHERE))? {
            let lf::WherePred::Type { binder, ty, bounds } = lf::WherePred::decode(w)? else { continue };
            if !is_self_ty_path(v, ty)? {
                continue;
            }
            for &b in v.rows(bounds)? {
                if let lf::Bound::Lifetime(nm) = lf::Bound::decode(b)? {
                    record_self_lt(nm, Some(binder))?;
                }
            }
        }
        // Declaration order gives sorted parameter indices. Taking each name once
        // preserves the first declaration, even when a name is repeated.
        let mut self_outlives_params = OwnedVec::new_in(self.tys.alloc());
        for (index, name) in container.names.iter().enumerate() {
            if outlives.0.remove(name) {
                self_outlives_params.push_in(head_offset(0, index)?);
            }
        }
        self.container_regions.insert(checker_of(key), container)?;
        // `#[rustc_coinductive]` (core's `Sized`, `MetaSized`, `PointeeSized`): a cycle through
        // the trait's own steps holds (library/core/src/marker.rs: "`Sized` being coinductive,
        // despite having supertraits, is okay as there are no user-written impls").
        let mut coherence = CoherenceMarks::default();
        let mut capability = false;
        for &n in v.rows(v.list(head::ATTRS))? {
            let path = v.text_at(v.attr(n)?.path)?.trim();
            coherence.attribute(path);
            capability |= is_blaze_attr(path, "capability");
            if path == "rustc_coinductive" {
                flags |= tc::TraitFlags::COINDUCTIVE;
            }
            if is_blaze_attr(path, "drop_with") {
                flags |= tc::TraitFlags::DROP_WITH;
            }
            if is_blaze_attr(path, "coherent") {
                flags |= tc::TraitFlags::COHERENT;
            }
        }
        let alloc = self.tys.alloc();
        let mut ps = OwnedVec::new_in(alloc);
        let mut cs = OwnedVec::new_in(alloc);
        let marks = self.marks(names, key, v.item())?;
        let owner = Self::head_owner_item(names, key);
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: key, owner_key: Some(checker_of(key)), expanded: None, expanded_marks: None };
        let own = own_generics(&b, &mut self.tys, module, v, 1, &mut ps, &mut cs)?;
        // The trait's bounds are lowered after its head (they may name the trait): a default
        // written with `T::X` is refused as not yet readable, never as not found.
        let env = Env { module, params: &ps, bounds: Bounds::Building(&[]), self_: SelfTy::Trait(key), self_assoc: &[], anon: &[], consts: &cs, body: None };
        let mut defaults = OwnedVec::new_in(alloc);
        own_defaults(&b, &mut self.tys, &env, v, 1, &mut defaults)?;
        let ck = checker_of(key);
        let mut assoc = OwnedVec::new_in(alloc);
        let mut assoc_counts = OwnedVec::new_in(self.work_alloc());
        let mut assoc_where = OwnedVec::new_in(self.work_alloc());
        let mut fns = OwnedVec::new_in(alloc);
        let ms = with alloc = alloc { members(names, key) }
            .map_err(HeadError::lowering_why)?;
        let mut members = OwnedVec::new_in(alloc);
        let mut scratch = self.take_parse_scratch();
        let result = ms.0.iter().try_for_each(|m| {
            m.record_signature_if_fn(names);
            with_lowered_in(&mut scratch, names, key, m.text, blaze_zir::body::ItemContext::Trait, |mv| -> Result<(), Why> {
                if mv.cfg_out() {
                    return Ok(());
                }
                let name = Name::of(m.name);
                let kind = match m.detail {
                    ItemDetail::Fn { .. } => {
                        let mk = keys.member(ck, MemberKind::Fn, m.name).map_err(|c| member_key_why(key, c, whole))?;
                        fns.push_in((name, mk));
                        DynMember::Fn
                    }
                    ItemDetail::TypeAlias => {
                        assoc.push_in(name);
                        // Its own type and const parameters, counted (a generic associated type:
                        // `type MapStorage<V>` has one; a lifetime is none): what arguments on
                        // its segment are checked against ([`Heads::assoc_generics`]). Filed with
                        // the head, as its name is: a path may name it before the members exist.
                        let mut own_params = 0u32;
                        let mut own_lifetimes = 0u32;
                        for &row in mv.rows(mv.list(head::GENERICS))? {
                            if matches!(lf::GenericParam::decode(row)?, lf::GenericParam::Lifetime { .. }) {
                                own_lifetimes += 1;
                            } else {
                                own_params += 1;
                            }
                        }
                        let kept = super::gat::member_where(mv, m.name)?;
                        assoc_counts.push_in((name, own_params, own_lifetimes));
                        if !kept.is_empty() {
                            assoc_where.push_in((name, kept));
                        }
                        DynMember::Type
                    }
                    ItemDetail::Const { .. } => DynMember::Const,
                    d => return Err(Why::Unsupported(crate::front_words::detail_name(d), whole)),
                };
                // The member's own marks, as `trait_members` reads its head by: a member is a
                // slice of the text that wrote it (`written_by`'s expansion, or the trait's),
                // never of the trait's text alone. objc2's `extern_protocol!` writes each
                // method `where Self: $crate::__macro_helpers::Sized + $crate::Message` in the
                // protocol's crate (objc2-metal's `MTLDevice`, objc2-foundation's
                // `NSCopying`); read unmarked, `crate::__macro_helpers` was that crate's, named
                // nothing, and the trait's head was refused (check-11, 2026-11-28).
                let m_marks = super::item_site::member_marks(names, key, m.written_by, m.text).map_err(MarksLost::why)?;
                let shape = super::dyn_ty::member(&b.resolver, module, m.lib, self.sized, &self.pointers, m_marks, self.work_alloc(), kind, mv)?;
                members.push_in(tc::dyn_compat::MemberFacts { name, shape });
                Ok(())
            })
            .map_err(HeadError::lowering_why)?
        });
        self.put_parse_scratch(scratch);
        result?;
        // Only body-local traits lack a names row for their lifetime counts.
        // Publish the member rows after every member has lowered successfully.
        let local = names.key_beginning(ck.0.to_be_bytes()).is_none();
        if local {
            self.maps.trait_lifetimes.insert(ck, lifetimes)?;
        }
        for (name, kept) in assoc_where {
            self.maps.assoc_where.insert((key, name), kept)?;
        }
        for (name, own_params, own_lifetimes) in assoc_counts {
            self.maps.assoc_generics.insert((key, name), own_params)?;
            if local {
                self.maps.assoc_lifetimes.insert((ck, name), own_lifetimes)?;
            }
        }
        let all_self_defaults = all_self_defaults(&defaults, self.tys.view());
        let mut linear_type_params = 0u64;
        let mut effect_type_params = OwnedVec::new_in(alloc);
        type_param_marks(v, 1, &mut linear_type_params, &mut effect_type_params)?;
        self.maps.traits.insert(key, TraitHead { generics: own + 1, all_self_defaults, capability, defaults, assoc, fns, flags: tc::TraitFlags(flags), linear_type_params, effect_type_params, members, marks: coherence, self_outlives_params })?;
        self.maps.const_params.insert(key, cs)?;
        Ok(())
    }

    /// Lays and files region clauses for each associated type of a trait restored from a frozen
    /// head record (which stores `AssocSide::bounds` in `Store::preds` without `FiledRegions` for
    /// `AssocTyDef::item`). No-op if every associated type of `key` already has regions or a
    /// recorded refusal. Infrastructure errors leave unfinished types available for retry.
    /// This interface reports row storage errors directly. For other failed reads, retain
    /// the diagnostic in `region_gaps` without publishing a refusal in `regions`.
    pub fn ensure_assoc_regions<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, key: LibKey) -> Result<(), RowsError> {
        let Err(error) = self.ensure_assoc_regions_checked(names, keys, key) else { return Ok(()) };
        if let HeadError::Key(clash) = &error {
            if let super::keys::KeyFailure::Rows(cause) = &clash.cause {
                return Err(*cause);
            }
        }
        if let HeadError::Item(_, why) = &error {
            if let Why::Infrastructure(detail) = why.as_ref() {
                if let Infrastructure::Rows(cause)
                    | Infrastructure::KeyStorage { clash: KeyClash { cause: super::keys::KeyFailure::Rows(cause), .. }, .. }
                    | Infrastructure::Filing { cause: FilingCause::GapStorage { error: cause, .. }
                        | FilingCause::LifetimeCount { storage: Some(cause), .. }, .. } = detail.as_ref()
                {
                    return Err(*cause);
                }
            }
        }
        if let CacheHit::Loaded(def) = self.trait_defs.probe(checker_of(key)) {
            let mut pending = def.assoc.iter().map(|a| a.item).filter(|&item| self.assoc_regions_unfiled(item));
            if let Some(first) = pending.next() {
                self.region_gaps.insert(first, RegionGap::Assoc(AssocRegionsFailed::Head(error)))?;
                for item in pending {
                    self.region_gaps.insert(item, RegionGap::Assoc(AssocRegionsFailed::Trait { first }))?;
                }
            }
        }
        Ok(())
    }

    fn assoc_regions_unfiled(&self, item: ItemKey) -> bool {
        self.regions.made(item).is_none() && self.regions.unread(item).why == tc::region_facts::UnreadWhy::NoHead
    }

    pub(super) fn ensure_assoc_regions_checked<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, key: LibKey) -> Result<(), HeadError> {
        let ck = checker_of(key);
        let alloc = self.tys.alloc();
        let mut needing = guard(CapVec::new(), alloc);
        if let CacheHit::Loaded(def) = self.trait_defs.probe(ck) {
            with alloc = alloc {
                needing.0.extend_from_iter(def.assoc.iter().map(|a| a.item).filter(|&item| self.assoc_regions_unfiled(item)));
            }
        }
        if needing.0.is_empty() {
            return Ok(());
        }
        if let Err(failed) = self.lay_assoc_regions(names, keys, key) {
            let failed = failed.into_refusal(key)?;
            // The trait's own part failed: each associated type still unfiled is refused by
            // it, the first with the error, the others naming the first.
            let mut first = None;
            let mut failed = Some(failed);
            for &item in needing.0.iter() {
                if !self.assoc_regions_unfiled(item) {
                    continue;
                }
                let gap = match (failed.take(), first) {
                    (Some(f), _) => f,
                    (None, Some(first)) => AssocRegionsFailed::Trait { first },
                    (None, None) => continue,
                };
                first.get_or_insert(item);
                file_regions(self, item, Err(RegionGap::Assoc(gap))).map_err(|e| HeadError::rows(Want::Members(key), e))?;
            }
        }
        Ok(())
    }

    /// [`Store::ensure_assoc_regions`]'s work: the trait's generics, marks and bounds (`Err`:
    /// the trait's part failed), then each associated type's regions or its own refusal, filed.
    fn lay_assoc_regions<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, key: LibKey) -> Result<(), AssocRegionsFailed> {
        let ck = checker_of(key);
        let mut lowered = None;
        let frame = self.lower_frame(names, key, &mut lowered).map_err(AssocRegionsFailed::Head)?;
        let module = frame.scope;
        let v = frame.low.view();
        let alloc = self.tys.alloc();
        let mut ps = OwnedVec::new_in(alloc);
        let own = param_names(&v, 1, &mut ps, Consts::Keep).map_err(AssocRegionsFailed::Built)?;
        let mut cs: OwnedVec<'static, (u32, PTy)> = OwnedVec::new_in(alloc);
        if let Some(existing) = self.maps.const_params.get(&key) {
            cs.extend_from_slice_in(existing);
        }
        let marks = self.marks(names, key, v.item()).map_err(AssocRegionsFailed::Built)?;
        let trait_owner = Self::head_owner_item(names, key);
        let mut bounds: OwnedVec<'static, super::types::ParamBound> = OwnedVec::new_in(alloc);
        let mut bound = false;
        for _ in 0..16u32 {
            bounds.clear();
            let env = Env { module, params: &ps, bounds: Bounds::Building(&[]), self_: SelfTy::Trait(key), self_assoc: &[], anon: &[], consts: &cs, body: None };
            let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner: trait_owner, macro_owner: key, owner_key: Some(checker_of(key)), expanded: None, expanded_marks: None };
            match b.param_bounds_in(&mut self.tys, &env, &v, 1, &mut bounds) {
                Ok(()) => {
                    bound = true;
                    break;
                }
                Err(Why::Need(dep)) => self.ensure(names, keys, Want::Head(dep)).map_err(AssocRegionsFailed::Head)?,
                Err(why) => return Err(AssocRegionsFailed::Built(why)),
            }
        }
        if !bound {
            return Err(AssocRegionsFailed::Rounds);
        }
        let scope = Scope::item(&v, None, 0, alloc).map_err(AssocRegionsFailed::Scope)?;
        let mem_list = with alloc = alloc { members(names, key) }.map_err(AssocRegionsFailed::Head)?;
        let refuse = |store: &Self, item, failed: AssocRegionsFailed| {
            let gap = failed.into_refusal(key).map_err(AssocRegionsFailed::Head)?;
            file_regions(store, item, Err(RegionGap::Assoc(gap))).map_err(|e| AssocRegionsFailed::Head(HeadError::rows(Want::Members(key), e)))
        };
        let mut clash_items = None;
        'member: for m in mem_list.0.iter() {
            if !matches!(m.detail, ItemDetail::TypeAlias) {
                continue;
            }
            let item = match keys.member(ck, MemberKind::Type, m.name) {
                Ok(item) => item,
                Err(clash) if matches!(&clash.cause, super::keys::KeyFailure::Rows(_)) => {
                    return Err(AssocRegionsFailed::Head(HeadError::key(clash)));
                }
                // No key to file under: the trait's def names the type's, so the refusal is
                // filed there; a type the def does not name is the trait's failure.
                Err(clash) => {
                    if clash_items.is_none() {
                        let Some(def) = self.trait_defs.probe(ck).loaded() else {
                            return Err(AssocRegionsFailed::Key(clash));
                        };
                        clash_items = Some(def.assoc_items(self.work_alloc()));
                    }
                    let Some(&item) = clash_items.as_ref().and_then(|map| map.0.get(&Name::of(m.name))) else {
                        return Err(AssocRegionsFailed::Key(clash));
                    };
                    refuse(self, item, AssocRegionsFailed::Key(clash))?;
                    continue;
                }
            };
            if self.regions.made(item).is_some() || self.regions.unread(item).why != tc::region_facts::UnreadWhy::NoHead {
                continue;
            }
            let low = match self.lower_alloc_in_context_here(names, key, m.text, blaze_zir::body::ItemContext::Trait, alloc) {
                Ok(low) => low,
                Err(e) => {
                    refuse(self, item, AssocRegionsFailed::Head(e))?;
                    continue;
                }
            };
            let mv = low.view();
            // A member its `cfg` leaves out is no associated type: nothing to lay.
            if mv.cfg_out() {
                continue;
            }
            let m_marks = match super::item_site::member_marks(names, key, m.written_by, m.text) {
                Ok(marks) => marks,
                Err(lost) => {
                    refuse(self, item, AssocRegionsFailed::Marks(lost))?;
                    continue;
                }
            };
            let mut own_ps = OwnedVec::from_slice_in(&ps, alloc);
            let mut own_cs = OwnedVec::from_slice_in(&cs, alloc);
            let mut failure = AssocRegionsFailed::Rounds;
            for _ in 0..16u32 {
                own_ps.truncate(ps.len());
                own_cs.truncate(cs.len());
                let round = (|| -> Result<AssocLayout, AssocRegionsFailed> {
                    let built = |e: lf::BadRow| AssocRegionsFailed::Built(Why::body_source(m.lib, TextAt::Row(e)));
                    let base = own + 1;
                    let mut idx = base;
                    let cenv = Env { module, params: &[], bounds: Bounds::Done(&[]), self_: SelfTy::None, self_assoc: &[], anon: &[], consts: &[], body: None };
                    let m_owner = Self::head_owner_member(m.lib, m.detail, m.text);
                    let b = Builder { resolver: Paths { names }, heads: &self.maps, marks: m_marks, owner: m_owner, macro_owner: m.lib, owner_key: Some(checker_of(m.lib)), expanded: None, expanded_marks: None };
                    for &n in mv.rows(mv.list(head::GENERICS)).map_err(built)? {
                        match lf::GenericParam::decode(n).map_err(built)? {
                            lf::GenericParam::Lifetime { .. } => {}
                            lf::GenericParam::Type { name, .. } => {
                                own_ps.push_in((Name(mv.name(name).map_err(built)?), idx));
                                idx += 1;
                            }
                            lf::GenericParam::Const { name, ty, default: _ } => {
                                own_ps.push_in((Name(mv.name(name).map_err(built)?), idx));
                                let t = b.ty(&mut self.tys, &cenv, &mv, ty).map_err(AssocRegionsFailed::Built)?;
                                own_cs.push_in((idx, t));
                                idx += 1;
                            }
                        }
                    }
                    // The trait's `Self` and parameters, then the type's own.
                    let alias_args = params(&mut self.tys, 0, idx, &own_cs).map_err(AssocRegionsFailed::Built)?;
                    let alias = intern(&mut self.tys, PNode::Alias { trait_: ck, name: Name::of(m.name), args: alias_args }).map_err(AssocRegionsFailed::Built)?;
                    let assoc_scope = Scope::item(&mv, Some(&scope), scope.params(), alloc).map_err(AssocRegionsFailed::Scope)?;
                    let mut ap = Preds::new_in(assoc_scope);
                    let own_env = Env { module, params: &own_ps, bounds: Bounds::Done(&bounds), self_: SelfTy::Trait(key), self_assoc: &[], anon: &[], consts: &own_cs, body: None };
                    b.assoc_ty_bounds(&mut self.tys, &own_env, &mv, alias, self.sized, &mut ap).map_err(AssocRegionsFailed::Built)?;
                    assoc_layout(&b, &mut self.tys, &own_env, &mv, alias, &ap).map_err(AssocRegionsFailed::Built)
                })();
                match round {
                    Ok(regions) => {
                        file_regions(self, item, regions).map_err(|e| AssocRegionsFailed::Head(HeadError::rows(Want::Members(key), e)))?;
                        continue 'member;
                    }
                    Err(AssocRegionsFailed::Built(Why::Need(dep))) => {
                        if let Err(e) = self.ensure(names, keys, Want::Head(dep)) {
                            failure = AssocRegionsFailed::Head(e);
                            break;
                        }
                    }
                    Err(e) => {
                        failure = e;
                        break;
                    }
                }
            }
            refuse(self, item, failure)?;
        }
        Ok(())
    }

    /// A trait's predicates (its supertraits and where clauses on its generics, `Self` =
    /// `Param(0)`) and its fns' signatures, each fn's clauses its trait's plus
    /// `Self: Trait<params>`. When `supers_only` is true (Layer 2 of `Want::Head`), only
    /// `maps.supers` and `maps.super_projs` are filed so a type alias naming `dyn Tr` does
    /// not cycle on a method of `Tr` that returns that alias.
    fn trait_members<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, key: LibKey, module: LibKey, v: &ZirBodyView<'_>, supers_only: bool) -> Result<(), Why> {
        let whole = Range::new(0, 0);
        let ck = checker_of(key);
        let alloc = self.tys.alloc();
        let mut ps = OwnedVec::new_in(alloc);
        let own = param_names(v, 1, &mut ps, Consts::Keep)?;
        let mut cs = OwnedVec::new_in(alloc);
        cs.extend_from_slice_in(self.maps.const_params.get(&key).ok_or(Why::Need(key))?);
        let env = Env { module, params: &ps, bounds: Bounds::Building(&[]), self_: SelfTy::Trait(key), self_assoc: &[], anon: &[], consts: &cs, body: None };
        let marks = self.marks(names, key, v.item())?;
        let owner = Self::head_owner_item(names, key);
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: key, owner_key: Some(checker_of(key)), expanded: None, expanded_marks: None };
        let mut bounds = OwnedVec::new_in(alloc);
        b.param_bounds_in(&mut self.tys, &env, v, 1, &mut bounds)?;
        let env = Env { bounds: Bounds::Done(&bounds), ..env };
        let me = intern(&mut self.tys, PNode::Param(0))?;
        // The trait's lifetimes by name (D148): what its clauses and its members' read.
        let scope = Scope::item(v, None, 0, alloc).map_err(Why::Regions)?;
        let mut preds = Preds::new_in(scope.clone_in(alloc));
        // What elaborating `T: Trait` adds: its implied clauses (`Preds::predicates_implying`:
        // the header's bounds with their associated item constraints, `where Self: ..`).
        let mut supertraits = OwnedVec::new_in(alloc);
        b.predicates_implying(&mut self.tys, &env, v, 1, Some(me), self.sized, &mut preds, &mut |c| supertraits.push_in(c))?;
        // Before the members' signatures: `Self::Output` in `Fn::call` is a supertrait's. The
        // supertraits proper: the implied trait clauses on `Self` (an associated type's bound,
        // `<Self as Super>::A: B`, names no trait whose items `Self::` reaches).
        let mut supers = OwnedVec::new_in(alloc);
        for c in supertraits.iter() {
            if let PClause::Trait { trait_, args } = *c {
                let clause = self.tys.view().list(args)
                    .map_err(|error| Why::Program(format!("invalid clause list: {error:?}").into_boxed_str(), whole))?;
                if clause.first() != Some(&me) {
                    continue;
                }
                let lib = keys.library_in(names, trait_).ok_or(Why::Program(format!("the supertrait {trait_:?} has no library key").into_boxed_str(), whole))?;
                supers.push_in((lib, args));
            }
        }
        let super_lifetimes = extract_super_lifetimes(&b, &env, v, false, self.maps.alloc)?;
        if supers_only {
            let super_projs = extract_super_projs(self.tys.view(), &supertraits, self.maps.alloc);
            if !super_projs.is_empty() {
                let arity = HeadsArity { heads: &self.maps, opaques: &[], names };
                if let Ok(own_bounds) = with_own_param_bounds(&b, &mut self.tys, &self.regions, &arity, &env, v, &preds, &scope, SelfGiven::NONE, Captures::NONE, alloc) {
                    if let Ok(laid) = lay_listed(&b, &mut self.tys, &env, v, (&preds, &[]), SelfGiven { param_bounds: &own_bounds, ..SelfGiven::NONE }, Captures::NONE, alloc) {
                        let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope: &scope, made: &[], alloc };
                        if let Ok(h) = hreg::clause_regions(&cx, &mut self.tys, &preds, scope.params(), None) {
                            let view = self.tys.view();
                            for cv in h.clauses.iter() {
                                record_super_projection(&self.maps, view, ck, cv.col.ty(), cv.col.as_slice())?;
                            }
                        }
                    }
                }
            }
            self.maps.supers.insert(key, supers)?;
            self.maps.super_projs.insert(key, super_projs)?;
            self.maps.super_lifetimes.insert(key, super_lifetimes)?;
            return Ok(());
        }
        self.container_scopes.insert(ck, scope.clone_in(alloc))?;
        // Its members' container group, a fact of this header as the scope is: filed here too,
        // so a trait whose head was filed from a record with no lifetime part (`Head::Trait`'s
        // `life` `None` or refused: no `restore_container`) still numbers its members' regions
        // (D148), never `RegionRefusal::NoContainer` for a header that is here. One the record
        // or `trait_head` filed stands.
        self.container_regions.insert_absent(ck, ContainerRegions::of_header(v, None, alloc)?)?;
        for &(cond_key, head_owner, prefix) in Self::file_where_consts(names, &mut self.tys, &self.locals, &mut self.anon_marks, &self.fns, &self.preds, ck, key, owner, b.marks, module, v, &env, &bounds, own + 1, keys, &mut preds)?.0.iter() {
            self.locals.file_head_anon(cond_key, head_owner, None, &[], prefix);
        }
        let mut inherited = OwnedVec::with_capacity_in(preds.clauses.len() + 1, alloc);
        inherited.push_in(PClause::Trait { trait_: ck, args: params(&mut self.tys, 0, own + 1, &cs)? });
        inherited.extend_from_slice_in(&preds.clauses);
        // A trait's `Self` is `MetaSized` unless its header states a sizedness (self_size.rs;
        // core's `Write::write_fmt` needs it for its block impl's `W: ?Sized` at `W = Self`): a
        // clause of every member's env, as `Self: Trait` is; not a supertrait (vtables).
        if let Some(meta) = super::self_size::implied_self_size(&self.maps, key, &supers, self.sized)? {
            let self_list = intern_list(&mut self.tys, &[me])?;
            inherited.push_in(PClause::Trait { trait_: self.maps.checker(meta), args: self_list });
        }
        // D148: the trait's clauses' columns (filed under its key with its clauses below), and
        // the columns its members inherit, in `inherited`'s order.
        let trait_regions = {
            let arity = HeadsArity { heads: &self.maps, opaques: &[], names };
            let own_bounds = with_own_param_bounds(&b, &mut self.tys, &self.regions, &arity, &env, v, &preds, &scope, SelfGiven::NONE, Captures::NONE, alloc)?;
            let trait_given = SelfGiven { param_bounds: &own_bounds, ..SelfGiven::NONE };
            let laid = lay_listed(&b, &mut self.tys, &env, v, (&preds, &[]), trait_given, Captures::NONE, alloc)?;
            let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope: &scope, made: &[], alloc };
            // Count before laying either column. A refusal belongs to the trait itself,
            // even though members can continue with no inherited columns.
            let own = blaze_own::blaze_int::len32(preds.clauses.len()).map_err(RegionGap::ClauseCount).and_then(|n| {
                hreg::clause_regions(&cx, &mut self.tys, &preds, scope.params(), None)
                    .map(|h| (h, n)).map_err(RegionGap::Clauses)
            });
            let members = own.as_ref().map(|(h, n)| {
                let unaligned = || RegionsRefusal::Unaligned { nth: *n };
                let (&first, rest) = inherited.split_first().ok_or_else(unaligned)?;
                let extra = rest.get(preds.clauses.len()..).ok_or_else(unaligned)?;
                hreg::trait_inherited(&cx, &mut self.tys, first, h, *n, extra)
            });
            match members {
                Ok(Ok(columns)) => {
                    self.trait_inherits.insert(ck, columns)?;
                    self.trait_inherit_refusals.remove(&ck);
                }
                Ok(Err(why)) => {
                    self.trait_inherit_refusals.insert(ck, why)?;
                    self.trait_inherits.remove(&ck);
                }
                // The trait's own gap is filed below. Clear both prior member outcomes.
                Err(_) => {
                    self.trait_inherits.remove(&ck);
                    self.trait_inherit_refusals.remove(&ck);
                }
            }
            let view = self.tys.view();
            if let Ok((h, _)) = &own {
                let param_bounds = extract_container_param_bounds(view, &h.clauses, alloc);
                if !param_bounds.is_empty() {
                    if let Some(prev) = self.container_regions.get(&ck) {
                        let mut names = OwnedVec::with_capacity_in(prev.names.len(), alloc);
                        names.extend_from_slice_in(&prev.names);
                        self.container_regions.insert(ck, ContainerRegions {
                            names,
                            count: prev.count,
                            self_regions: None,
                            self_binders: 0,
                            trait_regions: None,
                            param_bounds,
                        })?;
                    }
                }
            }
            own.and_then(|(h, _)| super::head_record::FiledRegions::new(h, &arity, view, alloc).map_err(RegionGap::Record))
        };
        file_regions(self, ck, trait_regions)?;
        let super_projs = extract_super_projs(self.tys.view(), &supertraits, self.maps.alloc);
        if !super_projs.is_empty() {
            record_super_proj_regions_from_reader(&self.maps, &self.regions, self.tys.view(), ck)?;
        }
        self.maps.supers.insert(key, supers)?;
        self.maps.super_projs.insert(key, super_projs)?;
        self.maps.super_lifetimes.insert(key, super_lifetimes)?;
        let mut assoc = OwnedVec::new_in(alloc);
        let mut consts: OwnedVec<'static, (Name, ItemKey)> = OwnedVec::new_in(alloc);
        // Each associated type's own const parameters (own position, type): filed after the
        // loop into `Maps::assoc_consts`.
        let mut assoc_consts = OwnedVec::new_in(alloc);
        let mut needs = guard(CapVec::new(), alloc);
        let why_key = |clash| member_key_why(key, clash, whole);
        let members = with alloc = alloc { members(names, key) }
            .map_err(HeadError::lowering_why)?;
        enum PendingMember {
            Fn(ItemKey),
            Const(ItemKey),
            Type,
            Other,
        }
        let mut fn_info = None;
        let mut member_scratch = self.take_parse_scratch();
        let result = members.0.iter().try_for_each(|m| {
            // On resume after an earlier member hit `Why::Need` / `Unfrozen`, skip `Fn` / `Const`
            // members whose head or refusal was already filed in this store BEFORE lowering again.
            // (A `cfg_out()` member is never inserted into `self.fns` or `self.fn_gaps`.)
            let pending = match m.detail {
                ItemDetail::Fn { .. } => {
                    m.record_signature_if_fn(names);
                    let mk = keys.member(ck, MemberKind::Fn, m.name).map_err(&why_key)?;
                    if self.fns.contains_key(&mk) || self.fn_gaps.contains_key(&mk) {
                        return Ok(());
                    }
                    PendingMember::Fn(mk)
                }
                ItemDetail::Const { .. } => {
                    let mk = keys.member(ck, MemberKind::Const, m.name).map_err(&why_key)?;
                    if self.fns.contains_key(&mk) || self.fn_gaps.contains_key(&mk) {
                        consts.push_in((Name::of(m.name), mk));
                        return Ok(());
                    }
                    PendingMember::Const(mk)
                }
                ItemDetail::TypeAlias => PendingMember::Type,
                ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait | ItemDetail::TraitAlias
                | ItemDetail::Impl | ItemDetail::Static { .. } | ItemDetail::Mod { .. } | ItemDetail::Use { .. }
                | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. }
                | ItemDetail::MacroDef | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. } | ItemDetail::Field { .. }
                | ItemDetail::Error | ItemDetail::Unhandled { .. } => PendingMember::Other,
            };
            with_lowered_in(&mut member_scratch, names, key, m.text, blaze_zir::body::ItemContext::Trait, |mv| -> Result<(), Why> {
                if mv.cfg_out() {
                    return Ok(());
                }
                match pending {
                    PendingMember::Fn(mk) => {
                        let marks = super::item_site::member_marks(names, key, m.written_by, m.text).map_err(MarksLost::why)?;
                        // Validate stability only at the first retained fn, after its marks.
                        let (is_const, unstable, linear, effects) = match &mut fn_info {
                            Some(info) => info,
                            slot => {
                                let is_const = v.head.get(head::FLAGS).is_some_and(|&f| f & sig::CONST != 0);
                                let unstable = if is_const { const_unstable_of_view(v)? } else { None };
                                let (linear, effects) = match self.maps.traits.get(&key) {
                                    Some(th) => (th.linear_type_params, OwnedVec::from_slice_in(&th.effect_type_params, alloc)),
                                    None => (0, OwnedVec::new_in(alloc)),
                                };
                                slot.insert((is_const, unstable, linear, effects))
                            }
                        };
                        match self.member_fn_head(names, keys, key, mk, Some(ck), member_fn::FnParent::new(&env, own + 1, *linear, effects, alloc), &inherited, mv, m, marks, *is_const, unstable.as_ref()) {
                            Ok(()) => {}
                            Err(Why::Need(k)) if self.needs == NeedsMet::All => with alloc = alloc { needs.0.push(k) },
                            Err(why) => return Err(why),
                        }
                    }
                    PendingMember::Type => {
                        let item = keys.member(ck, MemberKind::Type, m.name).map_err(&why_key)?;
                        let marks = super::item_site::member_marks(names, key, m.written_by, m.text).map_err(MarksLost::why)?;
                        let owner = Self::head_owner_member(m.lib, m.detail, m.text);
                        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: m.lib, owner_key: Some(checker_of(m.lib)), expanded: None, expanded_marks: None };
                        let default = match mv.head_opt(head::TY) {
                            Some(t) => Some(b.ty(&mut self.tys, &env, mv, lf::TypeId(t))?),
                            None => None,
                        };
                        let mut own_ps = OwnedVec::new_in(alloc);
                        own_ps.extend_from_slice_in(&ps);
                        let mut own_cs = OwnedVec::new_in(alloc);
                        own_cs.extend_from_slice_in(&cs);
                        let of_type = match own_generics(&b, &mut self.tys, module, mv, own + 1, &mut own_ps, &mut own_cs) {
                            Ok(n) => n,
                            Err(why) if propagate_before_gap(&why) => return Err(why),
                            Err(why) => {
                                self.preds.remove(&item);
                                self.fn_gaps.insert(item, why)?;
                                self.regions.file_refused(item)?;
                                assoc.push_in(tc::AssocTyDef { name: Name::of(m.name), item, default });
                                return Ok(());
                            }
                        };
                        let mut mine = OwnedVec::new_in(alloc);
                        for &(i, t) in own_cs.iter().filter(|(i, _)| *i > own) {
                            mine.push_in((i - own - 1, t));
                        }
                        assoc_consts.push_in((Name::of(m.name), item, mine));
                        let own_env = member_env(&env, &own_ps, &own_cs);
                        let alias_args = params(&mut self.tys, 0, own + 1 + of_type, &own_cs)?;
                        let alias = intern(&mut self.tys, PNode::Alias { trait_: ck, name: Name::of(m.name), args: alias_args })?;
                        let assoc_scope = Scope::item(mv, Some(&scope), scope.params(), alloc).map_err(Why::Regions)?;
                        let mut ap = Preds::new_in(assoc_scope);
                        match b.assoc_ty_bounds(&mut self.tys, &own_env, mv, alias, self.sized, &mut ap) {
                            Ok(()) => {
                                self.fn_gaps.remove(&item);
                                let filed = assoc_layout(&b, &mut self.tys, &own_env, mv, alias, &ap)?;
                                file_regions(self, item, filed)?;
                                self.preds.insert(item, ap)?;
                            }
                            Err(why) if propagate_before_gap(&why) => return Err(why),
                            Err(why) => {
                                self.preds.remove(&item);
                                self.fn_gaps.insert(item, why)?;
                                self.regions.file_refused(item)?;
                            }
                        }
                        if Self::view_has_record_type(mv) {
                            self.register_record_defaults(names, keys, m.lib, checker_of(m.lib), owner, &own_env, marks, mv)?;
                        }
                        assoc.push_in(tc::AssocTyDef { name: Name::of(m.name), item, default });
                    }
                    PendingMember::Const(mk) => {
                        let at = Range::new(0, head_offset(0, m.text.len())?);
                        let t = mv.head_opt(head::TY).ok_or(Why::Unsupported("an associated constant with no type", at))?;
                        consts.push_in((Name::of(m.name), mk));
                        let marks = super::item_site::member_marks(names, key, m.written_by, m.text).map_err(MarksLost::why)?;
                        let owner = Self::head_owner_member(m.lib, m.detail, m.text);
                        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: m.lib, owner_key: Some(checker_of(m.lib)), expanded: None, expanded_marks: None };
                        let mut cp = Preds::new_in(scope.clone_in(alloc));
                        cp.inherit(&inherited);
                        let ra = self.tys.alloc();
                        let columns = trait_columns(&self.trait_inherits, &self.trait_inherit_refusals, ck);
                        let made = const_regions(&b, &mut self.tys, &env, mv, lf::TypeId(t), (self.container_regions.get(&ck).ok_or(ck), &scope, self.regions.made(ck).map(super::head_record::FiledRegions::arity)), (&cp, columns), ra);
                        let output = match made {
                            Ok((output, filed)) => {
                                file_regions(self, mk, filed)?;
                                output
                            }
                            Err(why) if propagate_before_gap(&why) => return Err(why),
                            Err(why) => {
                                self.fn_gaps.insert(mk, why)?;
                                self.regions.file_refused(mk)?;
                                return Ok(());
                            }
                        };
                        self.fn_gaps.remove(&mk);
                        if Self::view_has_record_type(mv) {
                            self.register_record_defaults(names, keys, m.lib, checker_of(m.lib), owner, &env, marks, mv)?;
                        }
                        self.preds.insert(mk, cp)?;
                        let row = FnHead::associated_const(key, m.text, output, (ck, own + 1), (&env, &bounds), mv, alloc)?;
                        self.fns.insert(mk, row)?;
                    }
                    PendingMember::Other => {}
                }
                Ok(())
            })
            .map_err(HeadError::lowering_why)?
        });
        self.put_parse_scratch(member_scratch);
        result?;
        // The members' needs: the first as a step's need, the rest made before it (`ensure_noting`).
        if let Some((&first, rest)) = needs.0.split_first() {
            self.more_needs.clear();
            with alloc = self.more_needs.get().1 {
                self.more_needs.extend_from_slice(rest);
            }
            return Err(Why::Need(first));
        }
        for (name, item, mine) in assoc_consts {
            let mut checker = OwnedVec::with_capacity_in(cs.len() + mine.len(), self.tys.alloc());
            checker.extend_from_slice_in(&cs);
            checker.extend(mine.iter().map(|&(i, t)| (own + 1 + i, t)));
            self.maps.assoc_consts.insert((key, name), mine)?;
            self.gat_const_params.insert(item, checker)?;
        }
        self.trait_defs.insert(ck, TraitExtra { supertraits, assoc, consts })?;
        self.maps.trait_members_made.insert(key, ())?;
        self.preds.insert(ck, preds)?;
        self.container_life_from_view(names, keys, key, module, v)?;
        Ok(())
    }

    /// Resolve active ZIR attributes against the solver's lifetime-first slots.
    /// A missing nested head goes through the normal dependency stack so frozen
    /// heads record what the assertion read. Recursive edges use parked rows.
    fn check_covariance<S: NamesSource<'n>>(
        &self, names: S, keys: &Keys, key: LibKey, v: &ZirBodyView<'_>,
        root: &AdtRow, parents: &[HeadFrame<'n>],
    ) -> Result<Option<LibKey>, Why> using alloc: Alloc<'_> {
        use super::adt_facts::{AdtFactsInput, MOST_ADTS};
        use super::adt_variance::{AdtLang, Solving};

        let name = names.name_of(key).unwrap_or("<local ADT>");
        let mut types = OwnedVec::new_in(alloc);
        param_names(v, root.lifetimes, &mut types, Consts::Skip)?;
        let mut lives = guard(CapVec::new(), alloc);
        for &row in v.rows(v.list(head::GENERICS))? {
            if let lf::GenericParam::Lifetime { name, .. } = lf::GenericParam::decode(row)? {
                lives.0.push(v.name_text(name)?.trim_start_matches('\''));
            }
        }
        let mut requested = guard(CapVec::new(), alloc);
        let attrs = v.list(head::ATTRS);
        for (i, &node) in v.rows(attrs)?.iter().enumerate() {
            let attr = v.attr(node)?;
            if !is_blaze_attr(v.text_at(attr.path)?.trim(), "covariant") {
                continue;
            }
            let site = v.site(v.row_range(head_offset(attrs.start, i)?)?)?;
            let malformed = || Why::Program("expected #[blaze::covariant(T)] or #[blaze::covariant('a, T)] on a struct or enum".into(), site);
            if attr.meta != lf::AttrMeta::Tokens || root.kind == tc::AdtKind::Union {
                return Err(malformed());
            }
            let list = v.text_at(attr.args)?.trim().strip_prefix('(')
                .and_then(|s| s.strip_suffix(')')).ok_or_else(malformed)?.trim();
            for param in list.strip_suffix(',').unwrap_or(list).split(',').map(str::trim) {
                if param.is_empty() { return Err(malformed()); }
                let found = if let Some(life) = param.strip_prefix('\'') {
                    lives.0.iter().position(|&n| n == life)
                } else {
                    let ty = Name::of(param.strip_prefix("r#").unwrap_or(param));
                    types.iter().find(|(n, _)| *n == ty).and_then(|&(_, i)| usize::try_from(i).ok())
                };
                let slot = found.ok_or_else(|| Why::Program(
                    format!("#[blaze::covariant] on `{name}`: unknown type or lifetime parameter `{param}`").into_boxed_str(), site,
                ))?;
                requested.0.push((param, slot, site));
            }
        }
        let first_site = match requested.0.first() {
            Some(&(_, _, site)) => site,
            None if root.declared_variance.is_empty() => return Ok(None),
            None => v.site(v.row_range(v.list(head::GENERICS).start)?)?,
        };
        let ck = checker_of(key);
        let reader = self.regions.reader(alloc);
        let arity = HeadsArity { heads: &self.maps, opaques: &[], names };
        let mut input = AdtFactsInput::new_in(alloc);
        let mut seen = guard(blaze_hash::cap::Set::new(), alloc);
        let mut todo = guard(CapVec::new(), alloc);
        seen.0.insert(ck);
        todo.0.push((ck, key, root));
        while let Some((owner, lib, row)) = todo.0.pop() {
            let lang = if is_lang_item(names, lib, "phantom_data") {
                AdtLang::PhantomData
            } else if is_lang_item(names, lib, "unsafe_cell") {
                AdtLang::UnsafeCell
            } else {
                AdtLang::Plain
            };
            input.adt(owner.0, lang, row.lifetimes, row.generics);
            if lang != AdtLang::Plain { continue; }
            for node in input.head_fields(owner, row, self.tys.view(), &arity, &reader) {
                let PNode::Adt(child, args) = node.node else { continue };
                if (args.len == 0 && node.own == 0) || !seen.0.insert(child) { continue; }
                let child_lib = keys.library_in(names, child).ok_or_else(|| Why::Program(
                    format!("cannot check covariance of `{name}`: missing ADT key {child:?}").into_boxed_str(), first_site,
                ))?;
                if seen.0.len() > MOST_ADTS {
                    return Err(Why::Program("covariance dependency limit exceeded".into(), first_site));
                }
                let nested = super::tables::view::BodyHeadFacts::new(self, names).adt(child).or_else(|| parents.iter()
                    .find(|f| f.want == Want::Adt(child_lib))
                    .and_then(|f| f.lowered.as_ref()?.pending_adt.as_ref().map(|(row, _)| row.as_ref())));
                let Some(nested) = nested else { return Ok(Some(child_lib)) };
                todo.0.push((child, child_lib, nested));
            }
        }
        let table = input.solve_asserted();
        if !root.declared_variance.is_empty() {
            use blaze_ty::Variance;
            let krate = names.crate_of(key).ok_or(Why::Need(key))?;
            let syntax = names.edition_of(krate).ok_or(Why::Need(key))?;
            let edition = edition::PackageEdition {
                syntax: super::const_words::parser_edition(syntax),
                blaze: names.blaze_edition(krate),
            };
            let adt = tc::Adt {
                kind: root.kind, generics: root.generics, variants: &root.variants,
                fields: &root.fields, types: self.tys.view(),
            };
            // The borrow solver includes lifetime slots. Portable arguments omit them.
            let nested = |item: ItemKey, slot: u32| {
                let lifetimes = match tc::regions::Arity::adt_lifetimes(&arity, item) {
                    tc::regions::Count::Known(n) => Some(n),
                    tc::regions::Count::NotKnown => self.adt_declarations.get(&item).map(|decl| decl.lifetimes),
                };
                let index = lifetimes.and_then(|n| n.checked_add(slot))
                    .map(blaze_own::blaze_int::idx);
                match index.and_then(|i| table.variances(item.0)?.get(i)) {
                    Some(Solving::Bi) => Variance::Bivariant,
                    Some(Solving::Co) => Variance::Covariant,
                    Some(Solving::Contra) => Variance::Contravariant,
                    Some(Solving::In) | None => Variance::Invariant,
                }
            };
            let report = tc::explicit_variance::check_adt_explicit_variance(
                &adt, &root.declared_variance, edition, &nested, alloc,
            ).map_err(|cause| Why::Program(format!("explicit variance allocation: {cause:?}").into_boxed_str(), first_site))?;
            if let Some(error) = report.input_error {
                return Err(Why::Program(format!("cannot check explicit variance of `{name}`: {error:?}").into_boxed_str(), first_site));
            }
            if let Some(error) = report.errors.first() {
                return Err(Why::Program(format!("invalid explicit variance of `{name}`: {error:?}").into_boxed_str(), first_site));
            }
        }
        for &(param, slot, site) in requested.0.iter() {
            let actual = match table.variances(ck.0).and_then(|slots| slots.get(slot)) {
                Some(Solving::Co | Solving::Bi) => continue,
                Some(Solving::In) => "invariant",
                Some(Solving::Contra) => "contravariant",
                None => return Err(Why::Program(format!(
                    "cannot verify covariance of `{name}` in `{param}`: {:?}", table.refused(ck.0).0,
                ).into_boxed_str(), site)),
            };
            let reason = if let Some(index) = input.offending_field(&table, ck.0, slot) {
                let (vi, variant) = root.variants.iter().enumerate()
                    .find(|(_, var)| var.fields.range().contains(&index)).ok_or_else(|| Why::Program("missing covariance witness variant".into(), site))?;
                let fields = v.list(head::FIELDS);
                let (prefix, rows) = if root.kind == tc::AdtKind::Enum {
                    let var = lf::Variant::decode(*v.rows(fields)?.get(vi).ok_or(Why::Unsupported("missing covariance variant", site))?)?;
                    (format!("{}::", v.name_text(var.name)?), var.fields)
                } else {
                    (self::alloc::string::String::new(), fields)
                };
                let j = index.checked_sub(variant.fields.range().start).ok_or(Why::Unsupported("missing covariance field", site))?;
                let field = lf::Field::decode(*v.rows(rows)?.get(j).ok_or(Why::Unsupported("missing covariance field", site))?)?;
                let label = match field.name {
                    Some(n) => format!("{}", v.name_text(n)?),
                    None => format!("{j}"),
                };
                let ty = v.text_at(v.type_range(field.ty)?)?;
                format!("field `{prefix}{label}: {ty}` prevents covariance")
            } else {
                self::alloc::string::String::from("the language item has fixed variance")
            };
            return Err(Why::Program(format!(
                "`{name}` is {actual} in `{param}`, but #[blaze::covariant] requires covariance: {reason}",
            ).into_boxed_str(), site));
        }
        Ok(None)
    }

    #[expect(clippy::too_many_arguments, reason = "the item's parts, each read once by the caller")]
    fn adt<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, key: LibKey, module: LibKey, v: &ZirBodyView<'_>, detail: ItemDetail) -> Result<(AdtRow, bool, PTy), Why> {
        let ck = checker_of(key);
        adt_syntax(v)?;
        let alloc = self.tys.alloc();
        let mut ps = OwnedVec::new_in(alloc);
        let generics = param_names(v, 0, &mut ps, Consts::Keep)?;
        let mut cs = OwnedVec::new_in(alloc);
        cs.extend_from_slice_in(self.maps.const_params.get(&key).ok_or(Why::Need(key))?);
        let pl = params(&mut self.tys, 0, generics, &cs)?;
        let self_ty = intern(&mut self.tys, PNode::Adt(ck, pl))?;
        let env = Env { module, params: &ps, bounds: Bounds::Building(&[]), self_: SelfTy::Ty(self_ty, None), self_assoc: &[], anon: &[], consts: &cs, body: None };
        let marks = self.marks(names, key, v.item())?;
        let owner = Self::head_owner_item(names, key);
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: key, owner_key: Some(checker_of(key)), expanded: None, expanded_marks: None };
        let mut bounds = OwnedVec::new_in(alloc);
        b.param_bounds_in(&mut self.tys, &env, v, 0, &mut bounds)?;
        let env = Env { bounds: Bounds::Done(&bounds), ..env };
        let kind = Self::adt_kind(detail)?;
        let ctor_of = |s: lf::Shape| match s {
            lf::Shape::Record => tc::CtorKind::Braces,
            lf::Shape::Tuple => tc::CtorKind::Tuple,
            lf::Shape::Unit => tc::CtorKind::Unit,
        };
        // Each variant: its key, name, ctor, cold marker and field rows. A struct is its own variant.
        let mut shapes = guard(CapVec::new(), alloc);
        let mut variant_non_exhaustive = OwnedVec::new_in(alloc);
        // Each variant's written discriminant (`A = 1`) and the variant's range.
        let mut written = OwnedVec::new_in(alloc);
        if kind == tc::AdtKind::Enum {
            names.crate_of(key).ok_or(Why::Need(key))?;
            let mut lib_vs = guard(Map::new(), alloc);
            if let Some(rows) = names.variants(key) {
                with alloc = alloc {
                    for var in rows.iter() {
                        lib_vs.0.entry(var.name).or_insert(var.key);
                    }
                }
            }
            for (i, &n) in v.rows(v.list(head::FIELDS))?.iter().enumerate() {
                let var = lf::Variant::decode(n)?;
                let r = v.site(v.row_range(head_offset(v.list(head::FIELDS).start, i)?)?)?;
                written.push_in((var.discriminant, r));
                let name = v.name_text(var.name)?;
                let name = name.strip_prefix("r#").unwrap_or(name);
                let &lk = lib_vs.0.get(name).ok_or_else(|| Why::Program(format!("variant `{name}` is not in the names library").into_boxed_str(), r))?;
                let mut marked = false;
                for &node in v.rows(var.attrs)? {
                    let attr = v.attr(node)?;
                    if attr.meta == lf::AttrMeta::Path && v.text_at(attr.path)?.trim() == "non_exhaustive" {
                        marked = true;
                    }
                }
                variant_non_exhaustive.push_in(marked);
                with alloc = alloc {
                    shapes.0.push((checker_of(lk), Name::of(name), ctor_of(var.shape), v.variant_is_cold(var)?, var.fields));
                }
            }
        } else {
            let ctor = match head_word(v, head::SHAPE)? {
                0 => tc::CtorKind::Braces,
                1 => tc::CtorKind::Tuple,
                _ => tc::CtorKind::Unit,
            };
            let name = names.name_of(key).unwrap_or("");
            let vk = keys.member(ck, MemberKind::Ctor, "").map_err(|c| member_key_why(key, c, Range::new(0, 0)))?;
            variant_non_exhaustive.push_in(false);
            with alloc = alloc {
                shapes.0.push((vk, Name::of(name), ctor, false, v.list(head::FIELDS)));
            }
        }
        let mut variants = OwnedVec::new_in(alloc);
        let mut fields = OwnedVec::new_in(alloc);
        let mut field_vis = OwnedVec::new_in(alloc);
        // Each field's default (RFC 3681), one per field, and the text of each written one:
        // filed as an anonymous constant's head below, once the ADT's clauses are made.
        let mut defaults: OwnedVec<'static, Option<ItemKey>> = OwnedVec::new_in(alloc);
        let mut default_heads = guard(CapVec::new(), alloc);
        // Each field where it is written and what it made: the fields' columns (D148).
        let mut field_at = guard(CapVec::new(), alloc);
        for (vi, &(vk, name, ctor, is_cold, rows)) in shapes.0.iter().enumerate() {
            let start = head_offset(0, fields.len())?;
            for (j, &n) in v.rows(rows)?.iter().enumerate() {
                let f = lf::Field::decode(n)?;
                let ty = b.ty(&mut self.tys, &env, v, f.ty)?;
                with alloc = alloc {
                    field_at.0.push(hreg::FieldAt { variant: head_offset(0, vi)?, field: head_offset(0, j)?, written: f.ty, ty });
                }
                let fname = match f.name {
                    Some(n) => Name(v.name(n)?),
                    None => Name::of_index(head_offset(0, j)?),
                };
                fields.push_in(tc::Field { name: fname, ty });
                field_vis.push_in(if kind == tc::AdtKind::Enum { MemberVis::Public } else { MemberVis::of_in(v, f.vis)? });
                let Some(c) = f.default else {
                    defaults.push_in(None);
                    continue;
                };
                let at = v.const_range(c)?;
                let r = v.site(at)?;
                field_default_allowed(names, key, kind, ctor, r)?;
                let ty_text = v.text_at(v.type_range(f.ty)?)?.trim();
                let value_text = v.text_at(at)?.trim();
                let owner_pair = owner.or_else(|| super::locals::owner_scanned_text(names, key).map(|t| (key, t)));
                let located = owner_pair.and_then(|(owner_item, owner_text)| {
                    blaze_scope::expansion_origins::offset_in(owner_text, value_text).map(|offset| (owner_item, offset))
                });
                let site = located.and_then(|(owner_item, offset)| super::anon::head_site_of(names, owner_item, offset, value_text));
                // The text holds the default's observable site when it calls a macro that reads
                // it ([`field_default_text`]).
                let src = field_default_text(ty_text, value_text, site, alloc);
                let text: &'n str = self.locals.keep_text(src.as_str());
                // Keyed by the ADT, the field's place and the default's text with its site
                // (rule 21: the text and site are the value's inputs; the ADT's generics are its
                // head's), by the one name a store filed from this head's record files too.
                let label = field_default_name(vi, j, text, alloc);
                let dk = keys
                    .member(ck, MemberKind::Anon, label.as_str())
                    .map_err(|c| member_key_why(key, c, r))?;
                let ty_prefix = "const _: ".len();
                let val_prefix = ty_prefix + ty_text.len() + " = ".len();
                super::anon::file_parts_marks(&mut self.anon_marks, dk, text, marks, &[(ty_prefix, ty_text), (val_prefix, value_text)], alloc)
                    .map_err(|e| Why::Program(format_scratch(alloc, format_args!("{e}")).0.as_str().into(), r))?;
                if let Some((owner_item, offset)) = located {
                    if blaze_zir::nested::may_write_block(value_text) {
                        if let (Ok(len), Ok(prefix)) = (u32::try_from(value_text.len()), u32::try_from(val_prefix)) {
                            self.locals.file_head_anon(dk, super::anon::HeadOwner { item: owner_item, offset, len, expansion: None }, None, &[], prefix);
                        }
                    }
                }
                defaults.push_in(Some(dk));
                with alloc = alloc {
                    default_heads.0.push((dk, text, ty));
                }
            }
            variants.push_in(tc::Variant { key: vk, name, ctor, is_cold, fields: List { start, len: head_offset(0, fields.len())? - start } });
        }
        let scope = Scope::item(v, None, 0, alloc).map_err(Why::Regions)?;
        let mut preds = Preds::new_in(scope.clone_in(alloc));
        b.predicates(&mut self.tys, &env, v, 0, None, self.sized, &mut preds)?;
        for &(cond_key, head_owner, prefix) in Self::file_where_consts(names, &mut self.tys, &self.locals, &mut self.anon_marks, &self.fns, &self.preds, ck, key, owner, b.marks, module, v, &env, &bounds, generics, keys, &mut preds)?.0.iter() {
            self.locals.file_head_anon(cond_key, head_owner, None, &[], prefix);
        }
        // D148: the ADT's regions (its own lifetimes, its clauses' columns, its fields'), filed
        // under its checker key ([`super::head_record::regions_key`]), plus a `HeadRegions::sig`
        // for each tuple struct / tuple variant constructor (`CtorSig`) so `FnDef` values like
        // `Ok`, `ControlFlow::Break`, `Asked::Run`, `OneOf` prove builtin `Fn*` bounds.
        let mut ctor_filed = guard(CapVec::new(), alloc);
        let filed = {
            let written = with alloc = alloc {
                let mut written = guard(CapVec::with_capacity(field_at.0.len()), alloc);
                written.0.extend_from_iter(field_at.0.iter().map(|f| f.written));
                written
            };
            let arity = HeadsArity { heads: &self.maps, opaques: &[], names };
            let self_ident = identity_regions(scope.params(), alloc);
            let adt_self_given = SelfGiven { self_: Some(&self_ident), ..SelfGiven::NONE };
            let own_bounds = with_own_param_bounds(&b, &mut self.tys, &self.regions, &arity, &env, v, &preds, &scope, adt_self_given, Captures::NONE, alloc)?;
            let adt_given = SelfGiven { self_: Some(&self_ident), param_bounds: &own_bounds, ..SelfGiven::NONE };
            let laid = lay_listed(&b, &mut self.tys, &env, v, (&preds, &written.0), adt_given, Captures::NONE, alloc)?;
            let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope: &scope, made: &[], alloc };
            let mut head = hreg::adt_regions(&cx, &mut self.tys, &preds, &field_at.0).map_err(RegionGap::Clauses);
            if let Ok(ref mut h) = head {
                for (vi, var) in variants.iter().enumerate() {
                    if var.ctor != tc::CtorKind::Tuple {
                        continue;
                    }
                    let fslice = fields.as_slice().get(var.fields.range()).ok_or(Why::Unsupported("invalid field range", Range::new(0, 0)))?;
                    let mut io = with alloc = alloc {
                        guard(CapVec::with_capacity(fslice.len() + 1), alloc)
                    };
                    let mut sig_slots = guard(CapVec::new(), alloc);
                    // adt_regions emits one column per field in the same flat order.
                    let columns = h.fields.as_slice().get(var.fields.range()).ok_or(Why::Unsupported("invalid field region range", Range::new(0, 0)))?;
                    with alloc = alloc {
                        for (fi, (f, (variant, field, col))) in fslice.iter().zip(columns.iter()).enumerate() {
                            debug_assert_eq!((*variant, *field), (head_offset(0, vi)?, head_offset(0, fi)?));
                            io.0.push(f.ty);
                            sig_slots.0.extend_from_slice(col.as_slice());
                        }
                        io.0.push(self_ty);
                        sig_slots.0.extend_from_slice(&self_ident);
                    }
                    if let Ok(io_list) = self.tys.intern_list(&io.0) {
                        if let Ok(sig_ty) = self.tys.intern(PNode::FnPtr(io_list, tc::FnPtrHeader::RUST)) {
                            let arity2 = HeadsArity { heads: &self.maps, opaques: &[], names };
                            let view2 = self.tys.view();
                            if let Ok(sig_col) = RegionCol::lay(&view2, sig_ty, &arity2, &sig_slots.0, alloc) {
                                if var.key == ck {
                                    h.sig = Some(sig_col);
                                } else {
                                    let mut cparams = tc::regions::LifetimeParams::new_in(h.params.count(), alloc);
                                    for &(l, s) in h.params.outlives() {
                                        cparams.add_outlives(l, s).map_err(|e| Why::Regions(RegionsRefusal::Region(e)))?;
                                    }
                                    let mut chr = HeadRegions::new_in(cparams, alloc);
                                    chr.sig = Some(sig_col);
                                    for c in h.clauses.iter() {
                                        if let Ok(ccol) = RegionCol::lay(&view2, c.col.ty(), &arity2, c.col.as_slice(), alloc) {
                                            chr.clauses.push(tc::region_facts::ClauseRegions { nth: c.nth, binders: c.binders, col: ccol });
                                        }
                                    }
                                    chr.outlives.extend_from_slice(&h.outlives);
                                    let cf = super::head_record::FiledRegions::new(chr, &arity2, view2, alloc).map_err(RegionGap::Record);
                                    with alloc = alloc {
                                        ctor_filed.0.push((var.key, cf));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let view = self.tys.view();
            head.and_then(|h| super::head_record::FiledRegions::new(h, &arity, view, alloc).map_err(RegionGap::Record))
        };
        file_regions(self, ck, filed)?;
        ctor_filed.0.reverse();
        while let Some((vk, cf)) = ctor_filed.0.pop() {
            file_regions(self, vk, cf)?;
        }
        // Each field default (RFC 3681): an anonymous constant of the field's type in a const
        // context, generic over the ADT's parameters with its clauses (it may name `N` or
        // `T`), evaluated at each use's ground arguments (the struct expression's type's).
        for &(dk, text, output) in default_heads.0.iter() {
            let mut dp = Preds::new_in(scope.clone_in(alloc));
            dp.inherit(&preds.clauses);
            self.preds.insert(dk, dp)?;
            self.fns.insert(dk, FnHead {
                own: generics,
                params: OwnedVec::from_slice_in(&ps, alloc),
                consts: OwnedVec::from_slice_in(&cs, alloc),
                bounds: OwnedVec::from_slice_in(&bounds, alloc),
                self_: SelfTy::Ty(self_ty, None),
                ..FnHead::inline_const(key, text, module, output, alloc)
            })?;
        }
        if defaults.iter().all(Option::is_none) {
            defaults.clear();
        }
        self.field_defaults.insert(ck, defaults)?;
        self.preds.insert(ck, preds)?;
        // Its `#[repr(..)]`, read by the reader the old front reads with, and its
        // `rustc_layout_scalar_valid_range_*` bounds (layout's `valid_range`).
        let mut repr = blaze_build::layout::ReprAttrs::RUST;
        let mut valid = blaze_build::layout::ValidRange::default();
        let mut args = false;
        let mut capability = false;
        let mut handle = false;
        let mut sans_io = false;
        let mut coarse_key = false;
        let mut pod = false;
        let mut zeroable = false;
        let mut immovable = false;
        let mut reflect = false;
        let mut soa = false;
        let mut non_exhaustive = false;
        let mut hot_state = false;
        use blaze_zir::TypeParamVariance;
        let mut declared_variance = OwnedVec::new_in(alloc);
        let params = v.list(head::GENERICS);
        let mut slot = 0usize;
        for (offset, &param) in v.rows(params)?.iter().enumerate() {
            let variance = match lf::GenericParam::decode(param)? {
                lf::GenericParam::Lifetime { .. } => continue,
                lf::GenericParam::Const { .. } => TypeParamVariance::Inferred,
                lf::GenericParam::Type { .. } => {
                    let id = head_offset(params.start, offset)?;
                    v.generic_param_variance(lf::RowIdx(id))
                        .ok_or(Why::Unsupported("invalid generic variance", v.site(v.row_range(id)?)?))?
                }
            };
            if variance != TypeParamVariance::Inferred || !declared_variance.is_empty() {
                while declared_variance.len() < slot {
                    declared_variance.push_in(TypeParamVariance::Inferred);
                }
                declared_variance.push_in(variance);
            }
            slot += 1;
        }
        let mut asserted = !declared_variance.is_empty();
        let mut no_auto_mask = 0u8;
        let mut linear = LinearMarks::default();
        let decl = self.adt_declarations.get(&ck).ok_or(Why::Need(key))?;
        let coherence = decl.marks;
        let always_sized = decl.always_sized;
        let attrs = v.list(head::ATTRS);
        for (i, &n) in v.rows(attrs)?.iter().enumerate() {
            let a = v.attr(n)?;
            let path = v.text_at(a.path)?.trim();
            if path == "repr" {
                let r = v.site(v.row_range(head_offset(attrs.start, i)?)?)?;
                if a.meta != lf::AttrMeta::Tokens {
                    return Err(Why::Unsupported("this `repr`", r));
                }
                crate::front_words::repr_parts(v.text_at(a.args)?, &mut repr).map_err(|what| Why::Unsupported(what, r))?;
            }
            // `UnsafeCell` and `UnsafePinned` hide their field's niche (core/src/cell.rs: "the
            // niche of `T` is not visible", `UnsafeCell<NonZero<u8>>` has none) and are not
            // `Freeze`: what layout and a static's place read (layout.rs `interior_mut`).
            if path == "lang" && matches!(crate::front_words::unquote(v.text_at(a.args)?), "unsafe_cell" | "unsafe_pinned") {
                repr.hide_niche = true;
            }
            if path.starts_with("rustc_layout_scalar_valid_range") {
                let r = v.site(v.row_range(head_offset(attrs.start, i)?)?)?;
                valid_range_of(path, v.text_at(a.args)?, kind, &mut valid).map_err(|what| Why::Unsupported(what, r))?;
            }
            let attr = blaze_attr(path);
            if let Some(name) = attr {
                match name {
                    "covariant" => asserted = true,
                    "args" => args = true,
                    "capability" => capability = true,
                    "handle" => handle = true,
                    "sans_io" => sans_io = true,
                    "coarse_key" => coarse_key = true,
                    "pod" => pod = true,
                    "zeroable" => zeroable = true,
                    "immovable" => immovable = true,
                    "reflect" => reflect = true,
                    "soa" => soa = true,
                    "linear" => linear.0 |= LinearMarks::LINEAR,
                    "must_handle" => linear.0 |= LinearMarks::MUST_HANDLE,
                    "holds" => linear.0 |= LinearMarks::HOLDS,
                    "bump_alloc" => linear.0 |= LinearMarks::BUMP_ALLOC,
                    _ => {}
                }
            }
            non_exhaustive |= path == "non_exhaustive";
            hot_state |= is_hot_state_attr(path);
            if is_no_auto_attr(path) {
                let r = v.site(v.row_range(head_offset(attrs.start, i)?)?)?;
                no_auto_mask |= parse_no_auto_args(v.text_at(a.args)?)
                    .map_err(|what| Why::Program(Box::from(what), r))?;
            }
        }
        soa |= repr.soa;
        sans_io |= names.in_sans_io_scope(key, module);
        let discrs = discriminants(&b, &mut self.tys, &env, v, repr, &written)?;
        self.register_record_defaults(names, keys, key, ck, owner, &env, marks, v)?;
        let (lifetimes, field_region_at, field_region_list) = super::borrows::freeze_field_regions(names, keys, self, ck, v, kind, &fields, self.tys.alloc())?;
        let field_regions = super::borrows::FieldRegions::new(field_region_at, field_region_list, self.tys.alloc());
        // Blaze-edition all-`pub` structs get structural `Debug`/`PartialEq`/`Eq`/`Hash` even
        // when `#[blaze::linear]` / `#[blaze::must_handle]` / `#[blaze::immovable]` (those traits
        // only borrow `&self`). Linear, must-handle, and immovable types never get auto `Copy`/`Clone`.
        let auto_pub = if is_auto_copy_pub_view(names, key, module, kind, v)? {
            let mut bits = AutoPubFlags::STRUCTURAL | no_auto_mask;
            if !linear.linear() && !linear.must_handle() && !immovable {
                bits |= AutoPubFlags::COPY_CLONE;
            }
            AutoPubFlags(bits)
        } else {
            AutoPubFlags::NONE
        };
        self.auto_copy_pub.insert(ck, auto_pub)?;
        self.hot_state.insert(ck, hot_state && kind == tc::AdtKind::Struct)?;
        let field_index = AdtRow::index_fields(&fields, alloc);
        let row = AdtRow { kind, generics, declared_variance, variants, variant_non_exhaustive, fields, field_index, field_vis, repr, valid, discrs, args, capability, handle, sans_io, coarse_key, pod, zeroable, immovable, reflect, soa, non_exhaustive, linear, marks: coherence, always_sized, lifetimes, field_regions };
        Ok((row, asserted, self_ty))
    }

    /// Current depth of `active_consts` so callers can truncate cleanly on exit.
    pub(super) fn active_consts_len(&self) -> usize {
        self.active_consts.borrow().len()
    }

    /// Whether `key` is currently on the active constant evaluation stack.
    pub(super) fn has_active_const(&self, key: LibKey) -> bool {
        self.active_consts.borrow().iter().any(|&k| k == key)
    }

    /// Pushes `key` onto `active_consts` while that constant is actively being evaluated.
    pub(super) fn push_active_const(&self, key: LibKey) {
        self.active_consts.borrow_mut().push_in(key);
    }

    /// Pops the most recent occurrence of `key` from `active_consts` (LIFO).
    pub(super) fn pop_active_const(&self, key: LibKey) {
        let mut active = self.active_consts.borrow_mut();
        if let Some(pos) = active.iter().rposition(|&k| k == key) {
            active.remove_shift(pos);
        }
    }

    /// Truncates `active_consts` back to `len`.
    pub(super) fn truncate_active_consts(&self, len: usize) {
        self.active_consts.borrow_mut().truncate(len);
    }

    /// Whether `ck` has a provisional impl header whose `waiting_const` is currently being
    /// evaluated (so lowering `ck` again would re-enter that constant).
    pub(super) fn is_provisional_active(&self, ck: ItemKey) -> bool {
        let Some(p) = self.provisional_impls.get(&ck) else { return false };
        self.active_consts.borrow().iter().any(|&k| k == p.waiting_const)
    }

    /// The impl head of `ck` if complete, or its provisional header while the constant its
    /// associated type waits on (`waiting_const`) is actively being evaluated.
    /// Returns `(head, is_provisional)`.
    pub(super) fn impl_or_provisional(&self, ck: ItemKey) -> Option<(&ImplHead, bool)> {
        if let Some(h) = self.impls.get(&ck) {
            return Some((h, false));
        }
        if let Some(p) = self.provisional_impls.get(&ck) {
            if self.active_consts.borrow().iter().any(|&k| k == p.waiting_const) {
                return Some((&p.head, true));
            }
        }
        None
    }

    /// Records that the current check or projection read the provisional impl `ck`.
    pub(super) fn note_provisional_read(&self, ck: ItemKey) {
        let mut used = self.provisional_used.borrow_mut();
        if !used.iter().any(|&k| k == ck) {
            used.push_in(ck);
        }
    }

    /// Removes any provisional impl waiting on constant `need` now that `need` has been
    /// answered (or refused). Returns whether any entry was removed.
    pub(super) fn clear_provisional_for(&self, need: LibKey) -> bool {
        if self.provisional_impls.is_empty() {
            return false;
        }
        let drop_keys = with alloc = self.work_alloc() {
            let mut keys = guard(CapVec::new(), alloc);
            keys.0.extend_from_iter(self.provisional_impls.iter().filter_map(|(&ck, p)| {
                (p.waiting_const == need).then_some(ck)
            }));
            keys
        };
        for &ck in drop_keys.0.iter() {
            self.provisional_impls.remove(&ck);
        }
        !drop_keys.0.is_empty()
    }

    /// Removes every provisional impl entry (called when constant evaluation returns to
    /// depth 0 so no provisional state can outlive an evaluation).
    pub(super) fn clear_all_provisional(&self) -> bool {
        if self.provisional_impls.is_empty() {
            return false;
        }
        let drop_keys = with alloc = self.work_alloc() {
            let mut keys = guard(CapVec::new(), alloc);
            keys.0.extend_from_iter(self.provisional_impls.iter().map(|(&ck, _)| ck));
            keys
        };
        for &ck in drop_keys.0.iter() {
            self.provisional_impls.remove(&ck);
        }
        !drop_keys.0.is_empty()
    }

    fn impl_<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, key: LibKey, module: LibKey, v: &ZirBodyView<'_>) -> Result<(), Why> {
        let whole = Range::new(0, 0);
        let mut polarity = if head_word(v, head::FLAGS)? & sig::NEGATIVE != 0 { tc::ImplPolarity::Negative } else { tc::ImplPolarity::Positive };
        for &n in v.rows(v.list(head::ATTRS))? {
            if v.text_at(v.attr(n)?.path)?.trim() == "rustc_reservation_impl" {
                polarity = tc::ImplPolarity::Reservation;
            }
        }
        let ck = checker_of(key);
        self.provisional_impls.remove(&ck);
        let alloc = self.tys.alloc();
        let mut ps = OwnedVec::new_in(alloc);
        let mut cs = OwnedVec::new_in(alloc);
        let marks = self.marks(names, key, v.item())?;
        let owner = Self::head_owner_item(names, key);
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: key, owner_key: Some(checker_of(key)), expanded: None, expanded_marks: None };
        let generics = own_generics(&b, &mut self.tys, module, v, 0, &mut ps, &mut cs)?;
        let env = Env { module, params: &ps, bounds: Bounds::Building(&[]), self_: SelfTy::None, self_assoc: &[], anon: &[], consts: &cs, body: None };
        // The self type FIRST, then the bounds with `Self` known: the Reference, "Paths",
        // "`Self`": "In an implementation, it refers to the type being implemented", the
        // impl's where clauses included (ruint's `impl<.., T> UintTryTo<T> for Uint<BITS,
        // LIMBS> where T: for<'a> TryFrom<&'a Self>`). A `T::X` in the self type is read
        // through the bounds of `T` as written in this header (`Bounds::Building`:
        // [`super::written`], by name), never through the lowered list, which needs `Self`.
        // The self type itself naming `Self` has nothing to refer to: refused by that name.
        // Its region slots in the same walk (D148): the container group its members' fns
        // number first ([`ContainerRegions`]).
        let mut sink = RegionSink::new_in(alloc);
        let self_ty = b.ty_regions(&mut self.tys, &env, v, lf::TypeId(head_word(v, head::SELF_TY)?), &mut sink).map_err(|why| match why {
            Why::Unsupported(super::types::SELF_HERE, r) => Why::Unsupported("an impl's self type naming `Self`", r),
            other => other,
        })?;
        // Filed with the impl's regions below, once its header's columns say its count.
        let container = impl_container(v, &sink, alloc)?;
        // Its lifetimes by name (D148): its declared ones; an elided one has no name.
        let scope = Scope::item(v, None, 0, alloc).map_err(Why::Regions)?;
        let env = Env { self_: SelfTy::Ty(self_ty, None), ..env };
        // The trait reference BEFORE the where clauses: a clause's `Self::X` is
        // `<SelfTy as Trait<..>>::X` through it (the Reference, "Paths", "`Self`": "In an
        // implementation, it refers to the type being implemented", its where clauses
        // included; types.rs `SelfTy::Ty(_, Some(_))`): `impl<'de, 'b, T> Held<'de> for H<'b,
        // T> where T: From<Self::Value>`. Lowered after them, the clauses saw `SelfTy::Ty(_,
        // None)`, an inherent impl's `Self`, and refused the name. A `T::X` in the trait's
        // arguments is read through the bounds as WRITTEN (`Bounds::Building`, types.rs
        // `param_assoc` and [`super::written`]), as the self type's is.
        let (trait_, trait_args, written) = match v.head_opt(head::TRAIT) {
            Some(t) => {
                // `trait_ref` gives a clause's arguments, `Self` first; the checker's
                // `ImplHeader::trait_args` are those AFTER `Self` (the self type is `self_ty`).
                // With `Self` left in, no goal unified with the header (`Result<Out, Missing>:
                // Try` failed against `impl<T, E> Try for Result<T, E>`).
                let (tk, args) = b.trait_ref(&mut self.tys, &env, v, lf::TypeId(t), self_ty)?;
                let rest = tc::ArgsAfterSelf::split(self.tys.view(), args, self_ty).map_err(|e| {
                    Why::Program(format!("the impl's trait reference does not start with its self type {self_ty:?}: {e:?}").into_boxed_str(), whole)
                })?;
                (Some(checker_of(tk)), rest, Some((tk, args)))
            }
            None => (None, tc::ArgsAfterSelf::NONE, None),
        };
        // linear.md rule 9: a `Copy` impl (written or derived) of a `#[blaze::linear]` or
        // `#[blaze::must_handle]` type is refused at its definition: each read of a `Copy` value
        // makes a second one, so nothing holds it to being ended once. The body check's
        // `LinearKind::CopyMarked` stays as the backstop for a self type whose head is not made
        // before this impl's.
        if let Some(&(tk, _)) = written.as_ref() {
            if matches!(polarity, tc::ImplPolarity::Positive) {
                if let Ok(PNode::Adt(sk, _)) = self.tys.view().node(self_ty) {
                    if is_lang_item(names, tk, "copy") {
                        if self.adts.get(&sk).is_some_and(|row| row.linear.linear() || row.linear.must_handle()) {
                            return Err(Why::Program(
                                Box::from("`Copy` on a `#[blaze::linear]` or `#[blaze::must_handle]` type: each read of it makes a second value, so no check can hold it to being ended once; remove `Copy` (and a derived `Clone`, if nothing needs it) from the type (linear.md \"Copy\")"),
                                whole,
                            ));
                        }
                        if self.adt_is_immovable(names, keys, sk) {
                            return Err(Why::Program(
                                Box::from("`Copy` on an `#[blaze::immovable]` type: copying an immovable value duplicates its bits to a new address, violating address stability; remove `Copy` from the type"),
                                whole,
                            ));
                        }
                    }
                }
            }
        }
        // The where clauses' and the members' `Self::X` read the impl's trait (types.rs
        // `SelfTy::Ty`); an inherent impl's (`written` `None`) names none (types.rs: "names no
        // associated type of the impl").
        let env = Env { self_: SelfTy::Ty(self_ty, written), ..env };
        let mut bounds = OwnedVec::new_in(alloc);
        b.param_bounds_in(&mut self.tys, &env, v, 0, &mut bounds)?;
        let env = Env { bounds: Bounds::Done(&bounds), ..env };
        // D148: the impl's header columns FIRST (heads_regions.rs `impl_header_regions`): its
        // trait column is what `Self::Name` of a trait with lifetimes reads (types.rs
        // `projection_slots`, `Through::SelfImpl`: `impl<'de> Visitor<'de> for V { type X =
        // Self::Value; }`, `.. where Self::Value: Clone`), so the `type X = ..;` values below
        // and the header's own where clauses are walked after it and given it, as its members
        // are. The header's own walk lays that column, so it is given `Self`'s regions alone.
        let self_written = lf::TypeId(head_word(v, head::SELF_TY)?);
        let trait_path = v.head_opt(head::TRAIT).map(lf::TypeId);
        let self_given = match &container {
            Ok(c) => c.self_regions.as_deref().map(CapVec::as_slice),
            Err(_) => None,
        };
        let header_head = {
            let mut header: OwnedVec<'static, lf::TypeId> = OwnedVec::new_in(alloc);
            // A header the regions' reader refuses refuses the regions, not the impl.
            let header_read = hreg::header_types(v, self_written, trait_path, &mut header);
            let laid = lay_written(&b, &mut self.tys, &env, v, &header, SelfGiven::from(self_given), Captures::NONE, alloc)?;
            let arity = HeadsArity { heads: &self.maps, opaques: &[], names };
            let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope: &scope, made: &[], alloc };
            let trait_ref = match (trait_path, written) {
                (Some(path), Some((tk, args))) => Some(hreg::TraitRef { path, trait_: checker_of(tk), args }),
                (None, _) | (Some(_), None) => None,
            };
            header_read.and_then(|()| hreg::impl_header_regions(&cx, &mut self.tys, hreg::ImplAt { self_written, self_ty, trait_ref }))
        };
        // The trait column the walks after the header are given: the header's, when its self
        // column is the container's (when not, the regions are refused below, `Disagree`, and
        // nothing is given: a `Self::Name` needing it is refused by name, `ImplTraitLifetimes`).
        let impl_trait: Option<OwnedVec<'static, Region>> = match &header_head {
            Ok(h) => match h.impl_header.as_ref() {
                Some((s, Some(t))) if self_given == Some(s.as_slice()) => {
                    let mut col: OwnedVec<'static, Region> = OwnedVec::with_capacity_in(t.as_slice().len(), alloc);
                    col.extend_from_slice_in(t.as_slice());
                    Some(col)
                }
                Some(_) | None => None,
            },
            Err(_) => None,
        };
        let given = SelfGiven { self_: self_given, impl_trait: impl_trait.as_deref().map(CapVec::as_slice), param_bounds: &[] };
        let ms = with alloc = alloc { members(names, key) }
            .map_err(HeadError::lowering_why)?;
        let mut assoc = OwnedVec::new_in(alloc);
        let mut fns = OwnedVec::new_in(alloc);
        // Each fn's `self` from its text ([`member_fn::takes_self`]): its signature is its own
        // want ([`Want::MemberFn`]), made when it is used, never with this head (brief 14: a
        // signature naming `Self::BYTES` of a sibling impl made every lookup of a name in the
        // type need that constant).
        let mut fn_self = OwnedVec::new_in(alloc);
        // Each fn's visibility from its text too ([`MemberVis`]): a trait impl's members
        // write none and are the trait's (`Public` here).
        let mut fn_vis = OwnedVec::new_in(alloc);
        // An inherent impl's unstable members ([`Unstable`]), under the impl's own stability.
        let impl_marked = if trait_.is_none() { Marked::of(v)? } else { Marked::Unmarked };
        let mut unstable = OwnedVec::new_in(alloc);
        let mut const_texts = guard(CapVec::new(), alloc);
        // Each `type X = U;` value's text/type, laid into `HeadRegions::impl_assoc` AFTER
        // `preds` and `with_own_param_bounds` below so associated types projecting through an
        // impl type parameter's lifetime-carrying bound (e.g. `impl<'de, A: ?Sized +
        // SeqAccess<'de>> SeqAccess<'de> for &mut A { type Error = A::Error; }`) receive
        // `impl_given.param_bounds` instead of `&[]`.
        let mut assoc_to_lay = guard(CapVec::new(), alloc);
        // For a trait impl, `Self::X` in where-clauses and members lowers to `<SelfTy as Trait>::X`
        // (types.rs `self_assoc_path`), never reading `env.self_assoc`. When an associated type's
        // value needs a constant (`Why::NeedConst`), we still lower the impl's header, where-clauses
        // and associated constants into `provisional_impls` before returning `NeedConst` so that
        // evaluating the constant can prove `T: Trait` without re-entering the pending associated type.
        let mut first_assoc_const: Option<(LibKey, Why)> = None;
        let mut pending_assoc: OwnedVec<'static, Name> = OwnedVec::new_in(alloc);
        let mut scratch = self.take_parse_scratch();
        let result = ms.0.iter().try_for_each(|m| {
            m.record_signature_if_fn(names);
            with_lowered_in(&mut scratch, names, key, m.text, blaze_zir::body::ItemContext::TopLevel, |mv| -> Result<(), Why> {
                if mv.cfg_out() {
                    return Ok(());
                }
                if trait_.is_none() && matches!(m.detail, ItemDetail::Fn { .. } | ItemDetail::Const { .. }) {
                    if let Some(u) = Marked::of(mv)?.unstable_under(&impl_marked) {
                        unstable.push_in((Name::of(m.name), u));
                    }
                }
                match m.detail {
                    ItemDetail::Fn { .. } => {
                        let mk = keys.member(ck, MemberKind::Fn, m.name).map_err(|c| member_key_why(key, c, whole))?;
                        fns.push_in((Name::of(m.name), mk));
                        fn_self.push_in(member_fn::takes_self(mv)?);
                        fn_vis.push_in(if trait_.is_some() { MemberVis::Public } else { MemberVis::of_in(mv, mv.vis())? });
                    }
                    ItemDetail::TypeAlias => {
                        let t = mv.head_opt(head::TY).ok_or(Why::Unsupported("an associated type with no type", whole))?;
                        let marks = super::item_site::member_marks(names, key, m.written_by, m.text).map_err(MarksLost::why)?;
                        let owner = Self::head_owner_member(m.lib, m.detail, m.text);
                        let mb = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: m.lib, owner_key: Some(checker_of(m.lib)), expanded: None, expanded_marks: None };
                        let written_t = lf::TypeId(t);
                        let mut own_ps = OwnedVec::new_in(alloc);
                        let mut own_cs = OwnedVec::new_in(alloc);
                        let has_own_generics = !mv.rows(mv.list(head::GENERICS))?.is_empty();
                        let generics_result = if has_own_generics {
                            own_ps.extend_from_slice_in(&ps);
                            own_cs.extend_from_slice_in(&cs);
                            own_generics(&mb, &mut self.tys, module, mv, generics, &mut own_ps, &mut own_cs)
                        } else {
                            Ok(0)
                        };
                        let assoc_env = if has_own_generics {
                            member_env(&env, &own_ps, &own_cs)
                        } else {
                            env
                        };
                        let lowered_assoc = match generics_result {
                            Ok(_) => mb.ty(&mut self.tys, &assoc_env, mv, written_t),
                            Err(why) => Err(why),
                        };
                        let value = match lowered_assoc {
                            Ok(value) => value,
                            Err(why @ Why::NeedConst(need, _)) if trait_.is_some() => {
                                if first_assoc_const.is_none() {
                                    first_assoc_const = Some((need, why));
                                }
                                pending_assoc.push_in(Name::of(m.name));
                                return Ok(());
                            }
                            Err(why) => return Err(why),
                        };
                        if Self::view_has_record_type(mv) {
                            self.register_record_defaults(names, keys, m.lib, checker_of(m.lib), owner, &assoc_env, marks, mv)?;
                        }
                        super::gat::member_where(mv, m.name)?;
                        let assoc_name = Name::of(m.name);
                        assoc.push_in((assoc_name, value));
                        with alloc = alloc {
                            assoc_to_lay.0.push((assoc_name, m.lib, m.text, m.written_by, value));
                        }
                    }
                    ItemDetail::Const { .. } => {
                        let mk = keys.member(ck, MemberKind::Const, m.name).map_err(|c| member_key_why(key, c, whole))?;
                        with alloc = alloc {
                            const_texts.0.push((Name::of(m.name), mk, m.lib, m.detail, m.text, m.written_by));
                        }
                    }
                    d => return Err(Why::Unsupported(crate::front_words::detail_name(d), whole)),
                }
                Ok(())
            })
            .map_err(HeadError::lowering_why)?
        });
        self.put_parse_scratch(scratch);
        result?;
        // Kotlin-grade trait delegation (`impl Trait for Wrapper by self.inner { ... }` / `;`):
        // register every non-overridden `self`-taking trait method in `fns` so `assoc_item` and
        // `resolve_instance` dispatch to the synthesized forwarding method (`Want::MemberFn`).
        if v.delegate_expr().is_some() {
            if let Some((trait_lib, _)) = written {
                let trait_ms = with alloc = alloc { members(names, trait_lib) }
                    .map_err(HeadError::lowering_why)?;
                // Only accepted methods shadow later duplicates. Keep fns in declaration order.
                let indexed = fns.len().saturating_add(trait_ms.0.len()) > 16;
                let mut present = guard(blaze_hash::cap::Set::<Name>::new(), alloc);
                if indexed {
                    with alloc = alloc {
                        for &(name, _) in fns.iter() {
                            present.0.insert(name);
                        }
                    }
                }
                let mut scratch = self.take_parse_scratch();
                let result = trait_ms.0.iter().try_for_each(|tm| {
                    if !matches!(tm.detail, ItemDetail::Fn { .. }) {
                        return Ok(());
                    }
                    let tname = Name::of(tm.name);
                    let overridden = if indexed { present.0.contains(&tname) } else { fns.iter().any(|(n, _)| *n == tname) };
                    if overridden {
                        return Ok(());
                    }
                    tm.record_signature_if_fn(names);
                    with_lowered_in(&mut scratch, names, trait_lib, tm.text, blaze_zir::body::ItemContext::TopLevel, |tmv| -> Result<(), Why> {
                        if tmv.cfg_out() || !member_fn::takes_self(tmv)? {
                            return Ok(());
                        }
                        let mk = keys.member(ck, MemberKind::Fn, tm.name).map_err(|c| member_key_why(key, c, whole))?;
                        fns.push_in((tname, mk));
                        if indexed {
                            with alloc = alloc {
                                present.0.insert(tname);
                            }
                        }
                        fn_self.push_in(true);
                        fn_vis.push_in(MemberVis::Public);
                        Ok(())
                    })
                    .map_err(HeadError::lowering_why)?
                });
                self.put_parse_scratch(scratch);
                result?;
            }
        }
        let env = Env { self_assoc: &assoc, ..env };
        let mut preds = Preds::new_in(scope.clone_in(alloc));
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: key, owner_key: Some(ck), expanded: None, expanded_marks: None };
        b.predicates(&mut self.tys, &env, v, 0, None, self.sized, &mut preds)?;
        for &(cond_key, head_owner, prefix) in Self::file_where_consts(names, &mut self.tys, &self.locals, &mut self.anon_marks, &self.fns, &self.preds, ck, key, owner, b.marks, module, v, &env, &bounds, generics, keys, &mut preds)?.0.iter() {
            self.locals.file_head_anon(cond_key, head_owner, None, &[], prefix);
        }
        let mut consts = OwnedVec::with_capacity_in(const_texts.0.len(), alloc);
        let mut life_names = OwnedVec::new_in(alloc);
        lifetime_names(v, &mut life_names)?;
        if let Some((waiting_const, need_const)) = first_assoc_const {
            self.container_scopes.insert(ck, Scope::container(&life_names, scope.params(), alloc).map_err(Why::Regions)?)?;
            for &(name, mk, m_lib, m_detail, text, written_by) in const_texts.0.iter() {
                match self.impl_const(names, keys, key, m_lib, m_detail, ck, mk, text, written_by, &env, (&preds.scope, preds.clauses.as_slice()), &bounds, generics) {
                    Ok(()) => {
                        self.fn_gaps.remove(&mk);
                        consts.push_in((name, mk));
                    }
                    Err(why) if super::consts::why_infra_head_error(&why, m_lib).is_some() => return Err(why),
                    // The complete impl retries members unavailable during this provisional pass.
                    Err(_) => {}
                }
            }
            self.preds.insert(ck, preds)?;
            self.maps.const_params.insert(key, cs)?;
            self.provisional_impls.insert(
                ck,
                ProvisionalImpl {
                    head: ImplHead { generics, self_ty, trait_, trait_args, assoc, fns, fn_self, fn_vis, unstable, consts, polarity },
                    pending_assoc,
                    waiting_const,
                },
            )?;
            return Err(need_const);
        }
        // D148: the impl's regions (its header's columns, laid above; its clauses'; its values'),
        // filed under its key, and its members' container group. L1a's group
        // (`impl_container`, from the self type's walk) and the header's (heads_regions.rs
        // `impl_header_regions`) meet here: the self type's column must be one, and the count
        // is the header's (it also counts the lifetimes the trait reference elides, which the
        // self type's walk does not see).
        let filed = {
            // The header's own where clauses, walked after its columns and given them, as the
            // values were (`given`), plus own non-higher-ranked `Param: Trait<...>` bounds so
            // sibling projection clauses like `M::Visitor: VisitFmt` under `M: MakeOutput<W<'a>, _>`
            // resolve their bound's type-argument lifetimes.
            let arity = HeadsArity { heads: &self.maps, opaques: &[], names };
            let own_bounds = with_own_param_bounds(&b, &mut self.tys, &self.regions, &arity, &env, v, &preds, &scope, given, Captures::NONE, alloc)?;
            let impl_given = SelfGiven { param_bounds: &own_bounds, ..given };
            let mut assoc_cols = with alloc = alloc {
                guard(CapVec::with_capacity(assoc_to_lay.0.len()), alloc)
            };
            if !assoc_to_lay.0.is_empty() {
                let mut scratch = self.take_parse_scratch();
                let res: Result<(), Why> = (|| {
                    for &(assoc_name, m_lib, m_text, m_written_by, value) in assoc_to_lay.0.iter() {
                        with_lowered_in(&mut scratch, names, key, m_text, blaze_zir::body::ItemContext::TopLevel, |mv| -> Result<(), Why> {
                            let t = mv.head_opt(head::TY).ok_or(Why::Unsupported("an associated type with no type", whole))?;
                            let marks = super::item_site::member_marks(names, key, m_written_by, m_text).map_err(MarksLost::why)?;
                            let owner = Self::head_owner_member(m_lib, ItemDetail::TypeAlias, m_text);
                            let mb = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: m_lib, owner_key: Some(checker_of(m_lib)), expanded: None, expanded_marks: None };
                            let written_t = lf::TypeId(t);
                            let mut own_lifetimes = false;
                            for &row in mv.rows(mv.list(head::GENERICS))? {
                                own_lifetimes |= matches!(lf::GenericParam::decode(row)?, lf::GenericParam::Lifetime { .. });
                            }
                            let laid = if mv.rows(mv.list(head::GENERICS))?.is_empty() {
                                lay_written(&mb, &mut self.tys, &env, mv, &[written_t], impl_given, Captures::NONE, alloc)?
                            } else {
                                let mut own_ps = OwnedVec::new_in(alloc);
                                own_ps.extend_from_slice_in(&ps);
                                let mut own_cs = OwnedVec::new_in(alloc);
                                own_cs.extend_from_slice_in(&cs);
                                own_generics(&mb, &mut self.tys, module, mv, generics, &mut own_ps, &mut own_cs)?;
                                let own_env = member_env(&env, &own_ps, &own_cs);
                                lay_written(&mb, &mut self.tys, &own_env, mv, &[written_t], impl_given, Captures::NONE, alloc)?
                            };
                            let arity = HeadsArity { heads: &self.maps, opaques: &[], names };
                            if !own_lifetimes {
                                let cx = hreg::Cx { v: mv, facts: &arity, supers: Some(&arity), written: &laid, scope: &scope, made: &[], alloc };
                                with alloc = alloc {
                                    assoc_cols.0.push(hreg::impl_assoc(&cx, self.tys.view(), hreg::AssocAt { name: assoc_name, written: written_t, ty: value }));
                                }
                            } else if let Ok(gat_scope) = scope.with_gat_lifetimes(mv, alloc) {
                                let cx = hreg::Cx { v: mv, facts: &arity, supers: Some(&arity), written: &laid, scope: &gat_scope, made: &[], alloc };
                                if let Ok(col) = hreg::impl_assoc(&cx, self.tys.view(), hreg::AssocAt { name: assoc_name, written: written_t, ty: value }) {
                                    with alloc = alloc {
                                        assoc_cols.0.push(Ok(col));
                                    }
                                }
                            }
                            Ok(())
                        })
                        .map_err(HeadError::lowering_why)??;
                    }
                    Ok(())
                })();
                self.put_parse_scratch(scratch);
                res?;
            }
            let laid = lay_listed(&b, &mut self.tys, &env, v, (&preds, &[]), impl_given, Captures::NONE, alloc)?;
            let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope: &scope, made: &[], alloc };
            let head = header_head.and_then(|mut h| {
                hreg::fill_clauses(&cx, &mut self.tys, &preds, None, &mut h)?;
                assoc_cols.0.reverse();
                while let Some(col) = assoc_cols.0.pop() {
                    let (name, col) = col?;
                    hreg::file_impl_assoc(&mut h, name, col)?;
                }
                Ok(h)
            });
            match (container, head) {
                (Ok(mut c), Ok(h)) => {
                    let self_col = h.impl_header.as_ref().map(|(s, _)| s.as_slice());
                    if c.self_regions.as_deref().map(CapVec::as_slice) != self_col {
                        self.container_regions.remove(&ck);
                        Err(RegionGap::Clauses(RegionsRefusal::Disagree { what: "an impl's self type column" }))
                    } else {
                        c.count = h.params.count();
                        // The trait column as filed (the record's reader restores the same,
                        // `file_container`): a member's `Self::Name` reads its trait's lifetimes.
                        // The self columns agree here, so it is the one the values and clauses
                        // were given (`impl_trait` above).
                        c.trait_regions = impl_trait;
                        c.param_bounds = extract_container_param_bounds(self.tys.view(), &h.clauses, alloc);
                        self.container_regions.insert(ck, c)?;
                        let view = self.tys.view();
                        super::head_record::FiledRegions::new(h, &arity, view, alloc).map_err(RegionGap::Record)
                    }
                }
                (Err(why), _) => {
                    self.container_regions.remove(&ck);
                    Err(RegionGap::Laid(why, SigPart::Header))
                }
                (Ok(_), Err(why)) => {
                    self.container_regions.remove(&ck);
                    Err(RegionGap::Clauses(why))
                }
            }
        };
        // The members' clauses name the impl's declared lifetimes; their own come after every
        // lifetime of the impl's group (its elided ones too), when that group is known.
        let group = self.container_regions.get(&ck).map_or(scope.params(), |c| c.count);
        self.container_scopes.insert(ck, Scope::container(&life_names, group, alloc).map_err(Why::Regions)?)?;
        file_regions(self, ck, filed)?;
        // Every constant's name and key, for the waits below (`ConstWait`).
        let mut declared_consts = with alloc = alloc {
            guard(CapVec::with_capacity(const_texts.0.len()), alloc)
        };
        with alloc = alloc {
            declared_consts.0.extend_from_iter(const_texts.0.iter().map(|&(name, mk, ..)| (name, mk)));
        }
        for &(name, mk, m_lib, m_detail, text, written_by) in const_texts.0.iter() {
            match self.impl_const(names, keys, key, m_lib, m_detail, ck, mk, text, written_by, &env, (&preds.scope, preds.clauses.as_slice()), &bounds, generics) {
                Ok(()) => {
                    self.fn_gaps.remove(&mk);
                }
                // While a sibling leaf is being resolved, defer dependent rows until its
                // lookup can finish. A second array can ask for a different leaf of this
                // same impl, whose lookup also needs the header. Publish the header before
                // answering that second request so neither lookup blocks on the other.
                Err(why) => match self.waits_on_running(self_ty, &declared_consts.0, &why) {
                    Some(need) => {
                        self.const_waits.insert(mk, ConstWait { impl_: key, name, need })?;
                        self.fn_gaps.insert(mk, why)?;
                    }
                    None => return Err(why),
                },
            }
            consts.push_in((name, mk));
        }
        // The frame its fns' signatures are made in, each by its own want (`Store::member_fn`).
        let mut frame_bounds = OwnedVec::with_capacity_in(bounds.len(), alloc);
        frame_bounds.extend_from_slice_in(&bounds);
        let mut frame_consts = OwnedVec::with_capacity_in(cs.len(), alloc);
        frame_consts.extend_from_slice_in(&cs);
        let self_ = env.self_;
        let is_const = v.head.get(head::FLAGS).is_some_and(|&f| f & sig::CONST != 0);
        let const_unstable = if is_const { const_unstable_of_view(v)? } else { None };
        let mut linear_type_params = 0u64;
        let mut effect_type_params = OwnedVec::new_in(alloc);
        type_param_marks(v, 0, &mut linear_type_params, &mut effect_type_params)?;
        self.member_frames.insert(ck, member_fn::MemberFrame { module, generics, is_const, const_unstable, linear_type_params, effect_type_params, params: ps, consts: frame_consts, bounds: frame_bounds, self_ })?;
        self.preds.insert(ck, preds)?;
        self.impls.insert(ck, ImplHead { generics, self_ty, trait_, trait_args, assoc, fns, fn_self, fn_vis, unstable, consts, polarity })?;
        self.maps.const_params.insert(key, cs)?;
        self.container_life_from_view(names, keys, key, module, v)?;
        Ok(())
    }

    /// The row of impl `key`'s associated constant `mk` (checker key of the impl `ck`), whose
    /// text is `text`: its type and regions walked in the impl's frame `env` (its parameters,
    /// bounds `bounds`, `Self`, associated types), its clauses the impl's (`scope`, `clauses`),
    /// filed in `fns` as the checker reads a constant (no inputs, its type the output). Made
    /// with its impl's head ([`Store::impl_`]), or after it when it waited on a leaf
    /// ([`Store::remake_waiting`]): one maker, so both rows are the same.
    #[expect(clippy::too_many_arguments, reason = "one constant's text and its impl's frame")]
    fn impl_const<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, key: LibKey, member_lib: LibKey, member_detail: ItemDetail, ck: ItemKey, mk: ItemKey, text: &'n str, written_by: Option<LibKey>, env: &Env<'_>, (scope, clauses): (&Scope, &[PClause]), bounds: &[ParamBound], generics: u32) -> Result<(), Why> {
        let mut scratch = self.take_parse_scratch();
        let res = with_lowered_in(&mut scratch, names, key, text, blaze_zir::body::ItemContext::TopLevel, |cv| -> Result<(), Why> {
            self.impl_const_view(names, keys, key, member_lib, member_detail, ck, mk, text, written_by, env, (scope, clauses), bounds, generics, cv)
        });
        self.put_parse_scratch(scratch);
        res.map_err(HeadError::lowering_why)?
    }

    #[expect(clippy::too_many_arguments, reason = "one lowered constant and its impl's frame")]
    fn impl_const_view<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, key: LibKey, member_lib: LibKey, member_detail: ItemDetail, ck: ItemKey, mk: ItemKey, text: &'n str, written_by: Option<LibKey>, env: &Env<'_>, (scope, clauses): (&Scope, &[PClause]), bounds: &[ParamBound], generics: u32, cv: &ZirBodyView<'_>) -> Result<(), Why> {
        let at = Range::new(0, head_offset(0, text.len())?);
        let t = cv.head_opt(head::TY).ok_or(Why::Unsupported("an associated constant with no type", at))?;
        let marks = super::item_site::member_marks(names, key, written_by, text).map_err(MarksLost::why)?;
        let owner = Self::head_owner_member(member_lib, member_detail, text);
        let cb = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: member_lib, owner_key: Some(checker_of(member_lib)), expanded: None, expanded_marks: None };
        // An associated constant has no generics of its own: the impl's lifetimes.
        let mut cp = Preds::new_in(scope.clone_in(scope.alloc()));
        cp.inherit(clauses);
        // Its type and regions from one walk ([`const_regions`]), in the members' group filed
        // with the impl's head; its inherited clauses' columns are the impl's filed regions'.
        let member_scope = self.container_scopes.get(&ck).ok_or(Why::Regions(RegionsRefusal::Disagree { what: "an impl's constant whose impl's lifetimes are not filed" }))?;
        let ra = self.tys.alloc();
        let (output, filed) = const_regions(&cb, &mut self.tys, env, cv, lf::TypeId(t), (self.container_regions.get(&ck).ok_or(ck), member_scope, self.regions.made(ck).map(super::head_record::FiledRegions::arity)), (&cp, Ok(self.regions.made(ck).map(super::head_record::FiledRegions::regions))), ra)?;
        file_regions(self, mk, filed)?;
        if Self::view_has_record_type(cv) {
            self.register_record_defaults(names, keys, member_lib, checker_of(member_lib), owner, env, marks, cv)?;
        }
        self.preds.insert(mk, cp)?;
        let row = FnHead::associated_const(key, text, output, (ck, generics), (env, bounds), cv, ra)?;
        self.fns.insert(mk, row)?;
        Ok(())
    }

    /// Snapshot the work. Leave each wait live until its row or refusal is fully filed,
    /// so an interrupted remake needs no fallible insertion to restore unfinished work.
    pub(super) fn pending_const_waits(&self, need: LibKey) -> OwnedVec<'static, (ItemKey, ConstWait)> {
        let mut due: OwnedVec<'static, (ItemKey, ConstWait)> = OwnedVec::new_in(self.work_alloc());
        due.extend(self.const_waits.iter().filter(|(_, w)| w.need == need).map(|(k, w)| (*k, *w)));
        due
    }

    pub(super) fn finish_const_wait(&self, mk: ItemKey) {
        self.fn_gaps.remove(&mk);
        self.const_waits.remove(&mk);
    }

    /// Files the refusal of a waiting impl constant `mk` whose remake failed with `why`: if it
    /// waits on another running sibling leaf, re-registers the wait; in either case records the
    /// gap in `fn_gaps` and marks its regions refused.
    pub(super) fn record_remake_refusal(&mut self, mk: ItemKey, w: ConstWait, why: Why) -> Result<(), RowsError> {
        let ck = checker_of(w.impl_);
        let again = match self.impls.get(&ck) {
            Some(h) => self.waits_on_running(h.self_ty, &h.consts, &why),
            None => None,
        };
        let previous = match again {
            Some(next) if next != w.need => Some(self.const_waits.push_override(mk, ConstWait { need: next, ..w })?),
            Some(_) | None => None,
        };
        let filed = self.fn_gaps.push_override(mk, why).and_then(|gap| {
            self.regions.file_refused(mk).inspect_err(|_| self.fn_gaps.restore_override(mk, gap))
        });
        if let Err(error) = filed {
            if let Some(wait) = previous {
                self.const_waits.restore_override(mk, wait);
            }
            return Err(error);
        }
        if again.is_none() {
            self.const_waits.remove(&mk);
        }
        Ok(())
    }

    /// One waiting constant's row (front2/const_inherent.rs `remake_waiting`), in the frame its
    /// impl's head kept, as [`Store::member_fn`] makes a fn's signature.
    pub(super) fn remake_const<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, w: ConstWait, mk: ItemKey) -> Result<(), Why> {
        let whole = Range::new(0, 0);
        let ck = checker_of(w.impl_);
        let alloc = self.tys.alloc();
        let lost = |what: &str| Why::Program(format!("impl {ck:?}: its constant {mk:?} waited on a leaf, and {what}").into_boxed_str(), whole);
        let frame = self.member_frames.get(&ck).ok_or_else(|| lost("its members' frame is not kept"))?;
        let (module, generics, self_) = (frame.module, frame.generics, frame.self_);
        let mut params = OwnedVec::with_capacity_in(frame.params.len(), alloc);
        params.extend_from_slice_in(&frame.params);
        let mut consts = OwnedVec::with_capacity_in(frame.consts.len(), alloc);
        consts.extend_from_slice_in(&frame.consts);
        let mut bounds = OwnedVec::with_capacity_in(frame.bounds.len(), alloc);
        bounds.extend_from_slice_in(&frame.bounds);
        let head = self.impls.get(&ck).ok_or_else(|| lost("its impl's head is not made"))?;
        let mut self_assoc = OwnedVec::with_capacity_in(head.assoc.len(), alloc);
        self_assoc.extend_from_slice_in(&head.assoc);
        let clauses = self.preds.get(&ck).ok_or_else(|| lost("its impl's clauses are not filed"))?;
        let scope = clauses.scope.clone_in(clauses.scope.alloc());
        let mut inherited: OwnedVec<'static, PClause> = OwnedVec::with_capacity_in(clauses.clauses.len(), alloc);
        inherited.extend_from_slice_in(&clauses.clauses);
        let env = Env { module, params: &params, bounds: Bounds::Done(&bounds), self_, self_assoc: &self_assoc, anon: &[], consts: &consts, body: None };
        let ms = with alloc = alloc { members(names, w.impl_) }
            .map_err(HeadError::lowering_why)?;
        for m in ms.0.iter() {
            if !matches!(m.detail, ItemDetail::Const { .. }) || Name::of(m.name) != w.name {
                continue;
            }
            let low = self.lower_alloc_here(names, w.impl_, m.text, alloc).map_err(HeadError::lowering_why)?;
            let cv = low.view();
            if cv.cfg_out() {
                continue;
            }
            // Both paths use TopLevel. Replay the source reads only for the selected constant.
            signature_settings(names, w.impl_).map_err(HeadError::lowering_why)?;
            return self.impl_const_view(names, keys, w.impl_, m.lib, m.detail, ck, mk, m.text, m.written_by, &env, (&scope, inherited.as_slice()), &bounds, generics, &cv);
        }
        Err(lost("its impl holds no constant of its name that its crate's cfg keeps"))
    }

    /// The running sibling leaf whose lookup must finish before this row can be remade.
    /// The row can name that leaf directly or need a different constant while the impl
    /// is being made for the running leaf.
    fn waits_on_running(&self, self_ty: PTy, consts: &[(Name, ItemKey)], why: &Why) -> Option<LibKey> {
        if !matches!(why, Why::ConstPath(..) | Why::NeedConst(..)) {
            return None;
        }
        let PNode::Adt(adt, List { len: 0, .. }) = self.tys.view().get(self_ty).copied()? else { return None };
        super::const_inherent::running_sibling(&self.maps.inherents, adt, &|n| consts.iter().any(|&(c, _)| c == n))
    }

    /// File a member's program refusal in `fn_gaps`. Pass dependencies and infrastructure
    /// failures up to the container without publishing a refusal.
    #[expect(clippy::too_many_arguments, reason = "the fn's parts and its container's")]
    fn member_fn_head<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, lib: LibKey, key: ItemKey, container: Option<ItemKey>, outer: member_fn::FnParent, inherited: &[PClause], v: &ZirBodyView<'_>, member: &Member<'n>, marks: Option<TextMarks<'n>>, container_const: bool, container_const_unstable: Option<&Unstable>) -> Result<(), Why> {
        names.read_member_signature(member.lib, member.written_by);
        let edition = declaration_edition(names, lib, outer.module, v)?;
        match self.fn_head(names, keys, lib, member.lib, key, container, outer, inherited, v, member.text, member.detail, marks, container_const, container_const_unstable, member.text_inline, edition) {
            Err(why) if propagate_before_gap(&why) => Err(why),
            Err(why) => {
                self.fn_gaps.insert(key, why)?;
                self.regions.file_refused(key)?;
                Ok(())
            }
            Ok(()) => {
                self.fn_gaps.remove(&key);
                Ok(())
            }
        }
    }

    /// Skip registration only when every type decoded and none was a record.
    /// Registration reports malformed rows with the originating library key.
    pub(super) fn view_has_record_type(v: &ZirBodyView<'_>) -> bool {
        for i in 0..v.types.len() {
            let Ok(ti) = u32::try_from(i) else { return true };
            if matches!(v.ty(lf::TypeId(ti)), Ok(lf::TypeRef::Record(_)) | Err(_)) {
                return true;
            }
        }
        false
    }

    /// Registers anonymous constant heads for any `TypeRef::Record` field defaults written in `v`
    /// (`{ width: u32 = 80, name: &str }`) or inherited via structural record spread
    /// (`{ ..Base, hp: u32 = 100 }`), keyed under `RecordSchema::defaults_key()` in
    /// `self.field_defaults` so `Expr::Record { .. }` resolves them via `World::field_defaults`.
    #[cold]
    #[inline(never)]
    #[expect(clippy::too_many_arguments, reason = "owner item head context for structural record defaults")]
    pub(super) fn register_record_defaults<S: NamesSource<'n>>(
        &mut self,
        names: S,
        keys: &Keys,
        lib: LibKey,
        tag_owner: ItemKey,
        owner: Option<(LibKey, &'n str)>,
        env: &Env<'_>,
        marks: Option<TextMarks<'n>>,
        v: &ZirBodyView<'_>,
    ) -> Result<(), Why> {
        let alloc = self.tys.alloc();
        let malformed = |cause| Why::body_source(lib, cause);
        let bad_row = |row| malformed(blaze_zir::body::TextAt::Row(row));
        for i in 0..v.types.len() {
            let ti = blaze_own::blaze_int::len32(i)?;
            let lf::TypeRef::Record(fields) = v.ty(lf::TypeId(ti)).map_err(bad_row)? else { continue };
            let rows = v.rows(fields).map_err(bad_row)?;
            let mut has_default = false;
            let mut has_spread = false;
            for &row in rows {
                let f = lf::Field::decode(row).map_err(bad_row)?;
                if f.default.is_some() {
                    has_default = true;
                }
                if f.name.is_none() {
                    has_spread = true;
                }
            }
            if !has_default && !has_spread {
                continue;
            }
            let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner: lib, owner_key: Some(tag_owner), expanded: None, expanded_marks: None };
            let mut merged = with alloc = alloc {
                guard(CapVec::with_capacity(rows.len()), alloc)
            };
            let mut inherited_any = false;
            let mut spread_ok = true;
            for &row in rows {
                let f = lf::Field::decode(row).map_err(bad_row)?;
                if f.omitted {
                    if let Some(nm) = f.name {
                        let raw = v.name_text(nm).map_err(malformed)?;
                        let text = raw.strip_prefix("r#").unwrap_or(raw);
                        let name = Name::of(text);
                        if let Some(pos) = merged.0.iter().position(|(_, existing, _)| *existing == name) {
                            let _ = merged.0.remove_shift(pos);
                        }
                    }
                    continue;
                }
                match f.name {
                    Some(nm) => {
                        let text = v.name_text(nm).map_err(malformed)?;
                        let name = Name::of(text);
                        self.maps.note_record_field_name(name, text)?;
                        let entry = match f.default {
                            Some(c) => DefaultEntry::Written(f.ty, c),
                            None => DefaultEntry::None,
                        };
                        if let Some(slot) = merged.0.iter_mut().find(|(_, existing, _)| *existing == name) {
                            *slot = (text, name, entry);
                        } else {
                            with alloc = alloc {
                                merged.0.push((text, name, entry));
                            }
                        }
                    }
                    None => {
                        let base_ty = b.ty(&mut self.tys, env, v, f.ty)?;
                        let Some(PNode::Record(base_schema, _)) = self.tys.view().get(base_ty).copied() else {
                            spread_ok = false;
                            break;
                        };
                        let Some(base_names) = self.tys.view().record_names(base_schema) else {
                            spread_ok = false;
                            break;
                        };
                        let base_tag = self.tys.view().record_defaults_tag(base_ty);
                        let base_rk = base_schema.scoped_defaults_key(base_tag);
                        let base_defaults = self.field_defaults.get(&base_rk).map(|ds| ds.as_slice());
                        for (idx, &bnm) in base_names.iter().enumerate() {
                            let Some(btext) = self.maps.record_field_name(bnm) else {
                                spread_ok = false;
                                break;
                            };
                            let entry = match base_defaults.and_then(|ds| ds.get(idx).copied().flatten()) {
                                Some(dk) => {
                                    inherited_any = true;
                                    DefaultEntry::Inherited(dk)
                                }
                                None => DefaultEntry::None,
                            };
                            if let Some(slot) = merged.0.iter_mut().find(|(_, existing, _)| *existing == bnm) {
                                *slot = (btext, bnm, entry);
                            } else {
                                with alloc = alloc {
                                    merged.0.push((btext, bnm, entry));
                                }
                            }
                        }
                        if !spread_ok {
                            break;
                        }
                    }
                }
            }
            if !spread_ok || (!has_default && !inherited_any) {
                continue;
            }
            merged.0.sort_by(|a, b| a.0.cmp(b.0));
            let schema = with alloc = alloc {
                let mut sorted_names = guard(CapVec::with_capacity(merged.0.len()), alloc);
                sorted_names.0.extend_from_iter(merged.0.iter().map(|&(_, name, _)| name));
                tc::RecordSchema::of_sorted_names(&sorted_names.0)
            };
            let defaults_tag = Self::scoped_record_defaults_tag(tag_owner, schema, ti, alloc);
            let scoped_rk = schema.scoped_defaults_key(defaults_tag);
            let mut defaults = OwnedVec::with_capacity_in(merged.0.len(), alloc);
            for (j, &(_, _, entry)) in merged.0.iter().enumerate() {
                let (fty, c) = match entry {
                    DefaultEntry::None => {
                        defaults.push_in(None);
                        continue;
                    }
                    DefaultEntry::Inherited(dk) => {
                        defaults.push_in(Some(dk));
                        continue;
                    }
                    DefaultEntry::Written(fty, c) => (fty, c),
                };
                let ty = b.ty(&mut self.tys, env, v, fty)?;
                let at = v.const_range(c)?;
                let r = v.site(at)?;
                let ty_text = v.text_at(v.type_range(fty)?)?.trim();
                let value_text = v.text_at(at)?.trim();
                let owner_pair = owner.or_else(|| super::locals::owner_scanned_text(names, lib).map(|t| (lib, t)));
                let owner_lib = owner_pair.map_or(lib, |(owner_item, _)| owner_item);
                let located = owner_pair.and_then(|(owner_item, owner_text)| {
                    blaze_scope::expansion_origins::offset_in(owner_text, value_text).map(|offset| (owner_item, offset))
                });
                let site = located.and_then(|(owner_item, offset)| super::anon::head_site_of(names, owner_item, offset, value_text));
                let label = Self::record_default_member_name(owner_lib, j, ty_text, value_text, site, alloc);
                let dk = keys
                    .member(scoped_rk, MemberKind::Anon, label.0.as_str())
                    .map_err(|clash| member_key_why(lib, clash, r))?;
                let src = format_scratch(alloc, format_args!("const _: {ty_text} = {value_text};"));
                let text: &'n str = self.locals.keep_text(src.0.as_str());
                let ty_prefix = "const _: ".len();
                let val_prefix = ty_prefix + ty_text.len() + " = ".len();
                super::anon::file_parts_marks(&mut self.anon_marks, dk, text, marks, &[(ty_prefix, ty_text), (val_prefix, value_text)], alloc)
                    .map_err(|e| Why::Program(format_scratch(alloc, format_args!("{e}")).0.as_str().into(), r))?;
                if let Some((owner_item, offset)) = located {
                    if blaze_zir::nested::may_write_block(value_text) {
                        if let (Ok(len), Ok(prefix)) = (u32::try_from(value_text.len()), u32::try_from(val_prefix)) {
                            self.locals.file_head_anon(dk, super::anon::HeadOwner { item: owner_item, offset, len, expansion: None }, None, &[], prefix);
                        }
                    }
                }
                let scope = Scope::item(v, None, 0, alloc).map_err(Why::Regions)?;
                self.preds.insert(dk, Preds::new_in(scope))?;
                self.fns.insert(dk, FnHead::inline_const(owner_lib, text, env.module, ty, alloc))?;
                defaults.push_in(Some(dk));
            }
            self.field_defaults.insert(scoped_rk, defaults)?;
        }
        Ok(())
    }

    /// A fn's signature and clauses: `env` is its container's (its params `0..parent`),
    /// `inherited` its container's clauses, `v` its own text's, `marks` its text's tokens'
    /// (front2 item_site.rs).
    #[expect(clippy::too_many_arguments, reason = "the fn's parts and its container's")]
    fn fn_head<S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, lib: LibKey, owner_lib: LibKey, key: ItemKey, container: Option<ItemKey>, outer: member_fn::FnParent, inherited: &[PClause], v: &ZirBodyView<'_>, text: &'n str, detail: ItemDetail, marks: Option<TextMarks<'n>>, container_const: bool, container_const_unstable: Option<&Unstable>, text_inline: bool, (krate, config): (Option<usize>, UnitDriverConfig)) -> Result<(), Why> {
        if self.has_variant_key(key) {
            return Err(Why::Program("a function key is already a variant key".into(), Range::new(0, 0)));
        }
        let alloc = self.tys.alloc();
        let parent = outer.parent;
        let mut ps = outer.params;
        let mut cs = outer.consts;
        let local = self.locals.head(key).is_some();
        let owner = if local {
            self.locals.local_head_owner(names, key, text).and_then(|(twin, aligned)| Self::head_owner_member(twin, detail, aligned))
        } else {
            Self::head_owner_member(owner_lib, detail, text)
        };
        let macro_owner = owner.map_or(owner_lib, |(item, _)| item);
        let b = Builder { resolver: Paths { names }, heads: &self.maps, marks, owner, macro_owner, owner_key: Some(key), expanded: None, expanded_marks: None };
        let declared = own_generics(&b, &mut self.tys, outer.module, v, parent, &mut ps, &mut cs)?;
        let mut linear_type_params = outer.linear;
        let mut effect_type_params = outer.effects;
        type_param_marks(v, parent, &mut linear_type_params, &mut effect_type_params)?;
        // Each `impl Trait` parameter type is one more own type parameter, after the declared
        // ones; it has no name, so it is in `anon`, never in `ps`.
        let mut anon_at = OwnedVec::new_in(alloc);
        anon_params(v, parent + declared, &mut anon_at, alloc)?;
        let own = head_offset(declared, anon_at.len())?;
        let anon = with alloc = alloc {
            let mut anon = guard(CapVec::with_capacity(anon_at.len()), alloc);
            for &(t, i) in &anon_at {
                anon.0.push((t, intern(&mut self.tys, PNode::Param(i))?));
            }
            anon
        };
        // Each `impl Trait` in the return type is an opaque type (the Reference, "Impl trait",
        // "Abstract return types": the caller sees only its bounds), keyed by the fn's key and
        // its index ([`super::keys::opaque_key`], [`super::types::return_impls`]'s order; an
        // `async fn`'s `impl Future` is index 0 and the written ones follow). It captures every
        // generic parameter in scope, the fn's and its container's, `impl Trait` parameters
        // too ("Capturing", 2024 edition: "all in-scope generic parameters"; in earlier
        // editions all type and const parameters and only the named lifetimes: lifetimes are
        // erased here, so both editions give the same list): its args are their identity.
        let flags = head_word(v, head::FLAGS)?;
        let is_async = flags & sig::ASYNC != 0;
        let has_body = flags & sig::HAS_BODY != 0;
        let text_prefix = v.fn_text_prefix(detail)?;
        let whole = Range::new(0, text_prefix.unwrap_or(head_offset(0, text.len())?));
        let ident = params(&mut self.tys, 0, parent + own, &cs)?;
        // The return type as the Reference reads it, after macro expansion: one that writes a
        // type macro anywhere (`-> fut!(u8)`, `-> Option<it!(u8)>`, alloy's `-> impl_future!(<Output
        // = T>)`) is lowered again from its own text with every macro expanded
        // ([`super::type_expand`]) and its opaques are the expansion's, numbered in the same
        // preorder; one with no macro is read in place. An `async fn`'s written return type is
        // walked the same way (`-> eyre::Result<impl Provider<N>>`: opaque 1, after the future's 0).
        let written_ret = v.head_opt(head::TY).map(lf::TypeId);
        let mut rets: Vec<lf::TypeId, Alloc<'static>> = Vec::new_in(alloc);
        let expanded = 'expand: {
            let Some(t) = written_ret else { break 'expand None };
            if !super::types::return_impls(v, t, &mut rets)? {
                break 'expand None;
            }
            rets.clear();
            let range = v.type_range(t)?;
            let r = v.site(range)?;
            let ret_text = v.text_at(range)?;
            let x = super::type_expand::expand_type_text(names, outer.module, macro_owner, ret_text, marks, r, alloc)?;
            x.impls(ret_text, r, &mut rets)?;
            Some((ret_text, x))
        };
        // `rv` is the view the return type and its opaques' ids are in: the expansion's, or
        // the item's own. The return opaques are in their own list (`opaques`), never in
        // `anon` with the parameters' `impl`s: two views' type ids are not comparable.
        let (rv, ret) = match &expanded {
            Some((_, x)) => (x.view(), Some(x.root)),
            None => (*v, written_ret),
        };
        let first = u32::from(is_async);
        let opaques = with alloc = alloc {
            let mut opaques = guard(CapVec::with_capacity(rets.len()), alloc);
            for (j, &t) in rets.iter().enumerate() {
                let k = super::keys::opaque_key(key, head_offset(first, j)?);
                opaques.0.push((t, intern(&mut self.tys, PNode::Opaque(k, ident))?));
            }
            opaques
        };
        let Some(mut bounds) = outer.bounds else {
            return Err(Why::Program("a fn's container's bounds were not lowered before the fn".into(), Range::new(0, 0)));
        };
        // The return type's builder: keep `marks` strictly for `rv`'s non-expansion buffer
        // (`ret_text` when expanded, which is inside `marks.text` for macro-written fns and
        // unmarked for file items), and carry `exp_marks` over `x.view().expanded` in
        // `expanded_marks` so non-expansion paths (`Option`, `Result`) never query the expansion
        // buffer's column while constant expressions inside the expansion keep `$crate` marks.
        // Enclosing head ownership is carried through `ExpandedOwner` so item-declaring const
        // blocks in the expansion resolve to the `blaze-scope` expansion block modules created
        // under the direct head call.
        let exp_marks = expanded.as_ref().and_then(|(_, x)| x.expansion_marks());
        let ret_marks = match &expanded {
            Some((ret_text, _)) => marks.filter(|m| blaze_scope::expansion_origins::offset_in(m.text, ret_text).is_some()),
            None => marks,
        };
        let ret_expanded = expanded.as_ref().map(|(ret_text, x)| {
            let head = owner.and_then(|(item, owner_text)| {
                blaze_scope::expansion_origins::offset_in(owner_text, ret_text).map(|base_offset| {
                    super::types::ExpandedHead { item, owner_text, base_offset }
                })
            });
            super::types::ExpandedOwner { head, view: x.view() }
        });
        let rb = Builder { marks: ret_marks, expanded: ret_expanded, expanded_marks: exp_marks, ..b };
        // A LOCAL fn's, const's or static's signature stands in the block it is declared in
        // (the Reference, "Statements", "Item declarations": its scope is the block's), so a
        // written type's first segment is first asked of that block's `use` items: the body
        // scope of the local itself, from which `Locals::find` walks out to its declaration
        // (block_type_uses.rs `through_use`, its local-signature arm). Its head is read at
        // `LocalHead::names_at`, and a block of only `use` items and fns is no module of the
        // names library, so without this a block import named nothing there (alloc's
        // `custom_owner_from_box`: `use core::ptr::NonNull;` then `unsafe fn
        // drop_box_raw<T: ?Sized>(ptr: NonNull<T>)`: E0412; ladder rungs f3-dyn,
        // x0-ref-11-deref-unsized, x0-ref-12-wide-ptr-eq; tests/front2_block_use_types.rs).
        let body = if local { Some(signature_scope(&self.locals, key, outer.module, alloc)) } else { None };
        let env = Env { module: outer.module, params: &ps, bounds: Bounds::Building(&[]), self_: outer.self_, self_assoc: &outer.assoc, anon: &anon.0, consts: &cs, body };
        // A bound whose trait names nothing is the fn's own E0405 (kept below), not its head's
        // refusal: the head is made without it, and its callers are not blamed. Only a fn with
        // a body: its body's check is what says the finding (check.rs `signature_misses`); a
        // bodiless fn's such bound stays its head's error.
        let mut bound_misses = OwnedVec::new_in(alloc);
        let has_own_bounds = !v.rows(v.list(head::GENERICS))?.is_empty() || !v.rows(v.list(head::WHERE))?.is_empty();
        if has_own_bounds {
            if has_body {
                let mut tmp_bounds = Vec::with_capacity_in(bounds.len(), alloc);
                tmp_bounds.extend_from_slice(&bounds);
                b.param_bounds_kept(&mut self.tys, &env, v, parent, &mut tmp_bounds, Some(&mut bound_misses))?;
                if let Some(added) = tmp_bounds.as_slice().get(bounds.len()..) {
                    bounds.extend_from_slice_in(added);
                }
            } else {
                b.param_bounds_in(&mut self.tys, &env, v, parent, &mut bounds)?;
            }
        }
        let env = Env { bounds: Bounds::Done(&bounds), ..env };
        // The return type's env: its opaques by their ids in `rv`; the parameters' `impl`s are
        // not in it (none is written in a return type).
        let ret_env = Env { anon: &opaques.0, ..env };
        let self_ty = match env.self_ {
            SelfTy::Trait(_) => Some(intern(&mut self.tys, PNode::Param(0))?),
            SelfTy::Ty(t, _) => Some(t),
            SelfTy::None => None,
        };
        let mut using_params = UsingParams::new_in(alloc);
        let mut param_regions: OwnedVec<'static, (u32, Name)> = OwnedVec::new_in(alloc);
        let explicit_empty_using = flags & sig::EXPLICIT_EMPTY_USING != 0;
        let mut self_param = false;
        let mut consumes_params = 0u64;
        let mut param_views: OwnedVec<'static, (u16, tc::FieldView)> = OwnedVec::new_in(alloc);
        let effect_edition = config.effect_edition();
        let mut fn_ptr_effects = OwnedVec::new_in(alloc);
        let mut param_defaults = OwnedVec::new_in(alloc);
        let mut default_scalars = OwnedVec::new_in(alloc);
        let mut param_callables = OwnedVec::new_in(alloc);
        // Keep malformed rows on the existing declaration diagnostic path.
        let mut pointer_error = if matches!(detail, ItemDetail::Fn { .. }) {
            super::check::check_result_signature(v, krate.and_then(|index| names.blaze_edition(index)))?;
            pointer_row_error(v, effect_edition)?
        } else {
            None
        };
        // The signature's written types that name nothing (E0412): each the error type here.
        let mut misses: OwnedVec<'static, TypeMiss> = OwnedVec::new_in(alloc);
        let mut view_misses: OwnedVec<'static, HeadMiss> = OwnedVec::new_in(alloc);
        // The signature's region slots, laid in the walks that make its types (D148): one
        // fragment per input, then the return type's. The container group comes from the
        // container's head ([`ContainerRegions`]): `Self`'s regions are its self type's.
        let mut sink = RegionSink::new_in(alloc);
        let container_regions = container.and_then(|c| self.container_regions.get(&c));
        if let Some(c) = container {
            if container_regions.is_none() {
                sink.refuse(RegionRefusal::NoContainer { container: c });
            }
        }
        // The signature, its clauses and its opaque bounds share the same Self and trait slots.
        let self_laid = ContainerRegions::given(container_regions, &env);
        sink.set_given(self_laid);
        let self_given = self_laid.self_.unwrap_or(&[]);
        let self_binders = container_regions.map_or(0, |c| c.self_binders);
        let list = v.list(head::PARAMS);
        let param_rows = v.rows(list)?;
        // The final slot holds the output only while interning the fn pointer.
        let mut inputs = OwnedVec::with_capacity_in(param_rows.len() + 1, alloc);
        let input_names = with alloc = alloc { tc::extract_param_names_from_zir(v) }
            .map_err(|why| Why::Program(format!("cannot read parameter names: {why:?}").into_boxed_str(), Range::new(0, 0)))?;
        let input_names = Covariant::new(input_names, alloc);
        let positional_opt_out = with alloc = alloc { tc::extract_param_positional_opt_out_from_zir(v) }
            .map_err(|why| Why::Program(format!("cannot read positional opt-outs: {why:?}").into_boxed_str(), Range::new(0, 0)))?;
        let positional_opt_out = Covariant::new(positional_opt_out, alloc);
        for (k, &n) in param_rows.iter().enumerate() {
            let prm = lf::Param::decode(n)?;
            // `...` (last, blaze-zir's grammar): no input; `c_variadic` below records it.
            if prm.variadic {
                continue;
            }
            let row = lf::RowIdx(head_offset(list.start, k)?);
            let r = v.site(v.row_range(row.0)?)?;
            sink.set_part(SigPart::Input(head_offset(0, inputs.len())?));
            if has_body {
                if prm.self_kind == lf::SelfKind::No && !prm.is_using && prm.pat.is_none() {
                    return Err(Why::Unsupported("a parameter of a function with a body has no pattern", r));
                }
            } else if let Some(pat_id) = prm.pat {
                // E0642: functions without bodies (trait method declarations, extern fns) only
                // allow simple identifiers (`x`), wildcards (`_`), or (in Rust 2015 traits)
                // omitted patterns — never `ref`, `mut`, tuple/struct destructuring, or `@`.
                let allowed = matches!(
                    v.pat(pat_id)?,
                    lf::Pat::Wild
                        | lf::Pat::Bind { ann: lf::BindAnn { by_ref: None, mutable: false }, sub: None, .. }
                );
                if !allowed {
                    return Err(Why::Unsupported("patterns aren't allowed in functions without bodies", r));
                }
            }
            let input_ix = inputs.len();
            let mut ty = match (prm.self_kind, self_ty) {
                (lf::SelfKind::No | lf::SelfKind::Typed, _) => {
                    let t = prm.ty.ok_or(Why::Unsupported("a parameter with no type", r))?;
                    let parameter = if matches!(v.ty(t)?, lf::TypeRef::Refined { .. })
                        && let Some(pat) = prm.pat
                        && let lf::Pat::Bind { name, ann: lf::BindAnn { by_ref: None, .. }, sub: None, .. } = v.pat(pat)?
                    {
                        Some(v.name_text(name)?)
                    } else {
                        None
                    };
                    ty_or_miss(&b, &mut self.tys, &env, v, t, parameter, text, &mut misses, &mut sink)?
                }
                (lf::SelfKind::Value, Some(s)) => {
                    push_self_slots(&mut sink, &env, None, self_given, self_binders, alloc);
                    s
                }
                (lf::SelfKind::Ref(m), Some(s)) => {
                    // `&'a self`, `&self`: the reference's slot, then `Self`'s.
                    let own = match prm.lifetime {
                        None => sink.new_elided(r),
                        Some(nm) => written_lifetime(v, nm, &mut sink)?,
                    };
                    push_self_slots(&mut sink, &env, Some(own), self_given, self_binders, alloc);
                    let mut eff_m = m;
                    if let Some(vr) = prm.view {
                        if let Some(view) = self.resolve_param_view(names, keys, v, s, m, vr, &mut view_misses)? {
                            let slot = u16::try_from(input_ix).map_err(|_| Why::Unsupported("parameter view slot overflow", r))?;
                            param_views.push_in((slot, view));
                            if view.has_writable() {
                                eff_m = tc::Mutbl::Mut;
                            }
                        }
                    }
                    intern(&mut self.tys, PNode::Ref(eff_m, s))?
                }
                (lf::SelfKind::Ref(_) | lf::SelfKind::Value, None) => return Err(Why::Program("a `self` parameter outside a trait or an impl".into(), r)),
            };
            // Resolve optional `.{...}` view clause on non-self reference parameters (`x: &T.{a, mut b}`).
            if matches!(prm.self_kind, lf::SelfKind::No | lf::SelfKind::Typed) {
                if let Some(ty_id) = prm.ty {
                    if let Ok(lf::TypeRef::Ref { mutbl: outer_m, view: Some(vr), .. }) = v.ty(ty_id) {
                        if let Ok(PNode::Ref(_, pointee)) = self.tys.view().node(ty) {
                            if let Some(view) = self.resolve_param_view(names, keys, v, pointee, outer_m, vr, &mut view_misses)? {
                                let slot = u16::try_from(input_ix).map_err(|_| Why::Unsupported("parameter view slot overflow", r))?;
                                param_views.push_in((slot, view));
                                if view.has_writable() && outer_m != tc::Mutbl::Mut {
                                    ty = intern(&mut self.tys, PNode::Ref(tc::Mutbl::Mut, pointee))?;
                                }
                            }
                        }
                    }
                }
            }
            self_param |= k == 0 && prm.self_kind != lf::SelfKind::No;
            if prm.flags.contains(lf::ParamFlags::HAS_DEFAULT) {
                let range = v.param_default(row).ok_or(Why::Unsupported("invalid parameter default", r))?;
                let expr = v.text_at(range)?.trim();
                let scalar = super::head_record::DefaultScalarType::new(self.tys.view(), ty)
                    .map_err(|why| Why::Unsupported(why, r))?;
                let node = scalar.node;
                // The same bounded evaluator as array lengths recursively evaluates
                // compound expressions under Limits::DEFAULT. NeedConst suspends
                // this head until the typed value and its reads have been filed.
                let at = v.site(range)?;
                let bits = if matches!(node, PNode::Adt(..)) {
                    // Aggregate expressions need the default's own lexical scope.
                    // They have no scalar payload for call lowering.
                    None
                } else if let Some(bits) = super::consts::primitive_bits(expr, node) {
                    Some(bits)
                } else if matches!(expr, "true" | "false")
                    && matches!(node, PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Char)
                {
                    if has_body {
                        let code = tc::DiagCode::Mismatch.code();
                        let message = format!("{code}: mismatched types for parameter default, expected {node:?}, found bool");
                        return Err(Why::Program(message.into_boxed_str(), at));
                    }
                    // Required methods report this at the declaration from the caller.
                    None
                } else if checked_default(expr, node) {
                    Some(b.const_value_bits(&env, expr, at, Some(node))?)
                } else if let Some(bits) = super::types::literal_bits(expr, node, names, env.module, at)? {
                    Some(bits)
                } else {
                    return Err(Why::Unsupported("non-scalar parameter default expression", at));
                };
                if let Some(bits) = bits {
                    super::head_record::validate_default_for_module(names, env.module, scalar, bits)
                        .map_err(|why| Why::Unsupported(why, at))?;
                }
                param_defaults.resize_in(input_ix, false);
                param_defaults.push_in(true);
                default_scalars.resize_in(input_ix, None);
                default_scalars.push_in(bits);
            }
            if input_ix < 64 {
                for &an in v.rows(prm.attrs)? {
                    let a = v.attr(an)?;
                    if is_blaze_attr(v.text_at(a.path)?.trim(), "consumes") {
                        consumes_params |= 1u64 << input_ix;
                        break;
                    }
                }
            }
            if prm.is_using {
                let name = match prm.using_name {
                    Some(nm) => Name(v.name(nm)?),
                    None => Name(0),
                };
                using_params.push(tc::UsingParam {
                    name,
                    mutbl: if prm.using_mut { tc::Mutbl::Mut } else { tc::Mutbl::Not },
                    param_index: head_offset(0, input_ix)?,
                });
            }
            let resolved_pointer = matches!(self.tys.view().get(ty), Some(PNode::FnPtr(..)));
            let bound = match prm.ty {
                Some(tid) if resolved_pointer || matches!(v.ty(tid)?, lf::TypeRef::FnPtr { .. }) =>
                    pointer_bound(&b, self.tys.view(), &env, v, tid, effect_edition)?,
                Some(_) | None => None,
            };
            // An unresolved nested type makes the whole input PNode::Error.
            if resolved_pointer && let Some(bound) = bound {
                fn_ptr_effects.push_in((head_offset(0, input_ix)?, bound));
            }
            use tc::effect_row::EffectRowDecodeError;
            let callable = match prm.ty {
                None => None,
                // Legacy capability rows live only in fn_ptr_effects. The callable
                // decoder accepts intrinsic effects only.
                Some(_) if !config.unifies_callable_effects()
                    && bound.is_some_and(blaze_effects::EffectSet::has_legacy_capability_bits) => None,
                // The decoder supplies an implicit pure row for Blaze pointers.
                // Legacy declarations only constrain explicitly marked slots.
                Some(id) if !config.unifies_callable_effects()
                    && matches!(v.ty(id)?, lf::TypeRef::FnPtr { pure: false, effects: None, .. }) => None,
                Some(id) => match tc::effect_row::decode_zir_callable(v, id) {
                    // The ZIR decoder resolves names and variables but does not check
                    // device eligibility. Keep the first diagnostic even for Fn paths,
                    // which the pointer-type walk does not visit.
                    Ok(Some((_, row))) if !row.base().device_violations().is_pure() => {
                        pointer_error.get_or_insert((blaze_effects::MarkError::DeviceHostEffect, r));
                        None
                    }
                    Ok(contract) => contract,
                    Err(EffectRowDecodeError::InvalidZir(error)) => return Err(error.into()),
                    // Preserve the diagnostic from the marks reader in the invalid head below.
                    Err(EffectRowDecodeError::UnknownEffect(_) | EffectRowDecodeError::RepeatedEffect(_))
                        if pointer_error.is_some() => None,
                    Err(error) => return Err(Why::Program(format!("invalid callable parameter: {error:?}").into_boxed_str(), r)),
                },
            };
            if let Some(contract) = callable {
                param_callables.resize_in(input_ix, None);
                param_callables.push_in(Some(contract));
            }
            if let Some(tid) = prm.ty {
                let mut regs = [Name(0); 8];
                let n = blaze_typeck::zir::collect_type_regions(v, tid, &mut regs)?;
                for &reg in regs.get(..n).ok_or(Why::Unsupported("too many type regions", Range::new(0, 0)))? {
                    param_regions.push_in((head_offset(0, input_ix)?, reg));
                }
            }
            inputs.push_in(ty);
        }
        if !default_scalars.is_empty() {
            param_defaults.resize_in(inputs.len(), false);
            default_scalars.resize_in(inputs.len(), None);
        }
        if !param_callables.is_empty() {
            param_callables.resize_in(inputs.len(), None);
        }
        // A check across the inputs and the container (below) is the signature's as a whole.
        sink.set_part(SigPart::Whole);
        // The item's lifetimes in `regions::Numbering`'s three groups: the container's, its
        // own as declared, one per distinct elided input lifetime in input slot order.
        let own_names = with alloc = alloc {
            let mut own_names = guard(CapVec::new(), alloc);
            for &row in v.rows(v.list(head::GENERICS))? {
                if let lf::GenericParam::Lifetime { name, .. } = lf::GenericParam::decode(row)? {
                    let t = v.name_text(name)?;
                    own_names.0.push((Name(v.name(name)?), t.strip_prefix('\'').unwrap_or(t)));
                }
            }
            own_names
        };
        // Number only surviving slots, in first-use order. A failed type walk may leave gaps.
        let elided_ids = with alloc = alloc {
            let mut ids = guard(Map::<u32, u32>::new(), alloc);
            for f in sink.frags() {
                for s in sink.slots_of(*f) {
                    if let SlotKind::Elided(id) = s.kind {
                        let ordinal = head_offset(0, ids.0.len())?;
                        ids.0.entry(id).or_insert(ordinal);
                    }
                }
            }
            ids
        };
        let numbering = Numbering { container: container_regions.map_or(0, |c| c.count), own: head_offset(0, own_names.0.len())?, elided: head_offset(0, elided_ids.0.len())? };
        // Every fragment so far is an input's; the next one is the return type's.
        let inputs_laid = sink.frags().len();
        // The fn's lifetimes by name (D148): its container's, then its own, numbered after the
        // container's group (`Numbering`'s first two groups; its elided ones have no name).
        let container_scope = match container {
            Some(c) => Some(self.container_scopes.get(&c).ok_or(Why::Regions(RegionsRefusal::Disagree { what: "a member whose container's lifetimes are not filed (its trait or impl head was not made first)" }))?),
            None => None,
        };
        let fn_scope = Scope::item(v, container_scope, container_scope.map_or(0, Scope::params), alloc).map_err(Why::Regions)?;
        // Where the two numberings meet: the container group the signature is numbered with is
        // the one its clauses' names are.
        if let (Some(cr), Some(cs)) = (container_regions, container_scope) {
            if cr.count != cs.params() {
                sink.refuse(RegionRefusal::not_laid(NotLaidWhy::ContainerDisagree, whole));
            }
        }
        // How the signature elides (D148): numbered by `numbering`, the output rule over the
        // inputs' fragments. `fn_regions` below lays the signature by it, and a return opaque's
        // bounds take `'_` by it ([`FnSig::opaque_elided`]).
        let receiver = self_param
            && matches!(
                (inputs.first().copied(), self_ty),
                (Some(t), Some(s)) if receiver_has_single_ref(self.tys.view(), t, s, &HeadsArity { heads: b.heads, opaques: &[], names: b.resolver.names })
            );
        let sig = FnSig { numbering, own: &own_names.0, elided: &elided_ids.0, container: container_regions, inputs_laid, receiver, item_fn: matches!(detail, ItemDetail::Fn { .. }), is_async, whole };
        // A return opaque's scope: the fn's names, and `'_` (`-> impl Trait + '_`,
        // `-> impl Iterator<Item = &u8>`) by the output rule, or why it gives none (soft).
        // Asked BEFORE the return type is walked: the output rule reads the inputs alone, and a
        // refusal of the return type's own slots (an opaque whose captures are not decided,
        // types.rs `RegionSink::opaque`) says nothing of them. Asked after the walk, that
        // refusal was `'_`'s answer, and `-> impl Tr + '_` lost its outlives clause
        // (region_tests `an_elided_bound_takes_the_output_rule`).
        // Only written opaques consume this scope. The implicit async future uses fn_scope.
        let opaque = if opaques.0.is_empty() {
            None
        } else {
            let elided = sig.opaque_elided(&sink);
            Some((fn_scope.with_elided(elided), elided.ok()))
        };
        // Each return opaque's captured lifetimes (the Reference, "Impl trait", "Capturing"):
        // every lifetime in scope, `Param(0..count)`, for an `async fn`'s future and in edition
        // 2024. Before 2024 an RPIT captures the lifetimes its bounds name (RFC 3498, "Rust 2021
        // and earlier"; `'_` the output rule's). Where the rule itself refuses (a `'_` with no
        // output lifetime), the opaque's slots are refused by name, never guessed.
        let in_scope = numbering.count().ok();
        let edition_2024 = names.crate_of(lib).and_then(|c| names.edition_of(c)).is_some_and(|e| matches!(e, blaze_surface::Edition::E2024));
        // A trait's method, and a trait impl's: its `-> impl Trait` captures every generic
        // parameter in scope, lifetimes too, in EVERY edition (the Reference, "Impl trait",
        // "Capturing": "return-position `impl Trait` in traits and trait implementations ...
        // automatically capture all in-scope generic parameters, including lifetime
        // parameters"; RFC 3425). Read as a free fn's pre-2024 rule, tokio-like `fn sleep(&self,
        // d: Duration) -> impl Future` captured nothing decided and every caller's borrow
        // check was refused "a region position the signature's walk does not lay" (tempo: 452,
        // first crates/zones/node/src/role.rs).
        //
        // A written `use<..>` decides the set exactly, under every rule (RFC 3617; in a trait
        // since Rust 1.87, `precise_capturing_in_traits`): commonware-runtime 2026.10.0's
        // `Clock::sleep(&self, d: Duration) -> impl Future<Output = ()> + Send + 'static +
        // use<Self>` captures `Self` and NO lifetime, `&self`'s elided one included. Skipped as
        // "not decided here" before, its every caller's borrow check was refused "a region
        // position the signature's walk does not lay" (tempo: 485, first
        // crates/contracts/src/precompiles/tip20_channel_reserve.rs). The set is now carried as
        // the regions it lists ([`Captures`]), so a proper subset (`use<'b>` of `'a, 'b`; a
        // pre-2024 RPIT naming one of two) is laid as well as the whole.
        let in_trait = matches!(env.self_, SelfTy::Trait(_) | SelfTy::Ty(_, Some(_)));
        let rule = if edition_2024 || in_trait { hreg::Capture::All } else { hreg::Capture::Named };
        let mut captures = guard(CapVec::new(), alloc);
        let mut captured: OwnedVec<'static, Region> = OwnedVec::new_in(alloc);
        let mut written_start = 0usize;
        if let Some(n) = in_scope {
            if is_async {
                with alloc = alloc {
                    captures.0.push((super::keys::opaque_key(key, 0), n));
                }
                for i in 0..n {
                    captured.push_in(Region::Param(i));
                }
                written_start = captured.len();
            }
            if let Some((scope, elided)) = &opaque {
                for (j, &(t, _)) in opaques.0.iter().enumerate() {
                    // The rule's own refusal (a `'_` the output rule gives none for, `'static` in
                    // `use<..>`) leaves the opaque undecided: its slots are refused by name.
                    let lo = captured.len();
                    let result = hreg::captures(&rv, scope, alloc, Some(t), rule, n, *elided, &mut captured);
                    if let (Ok(()), Ok(len)) = (result, u32::try_from(captured.len() - lo)) {
                        with alloc = alloc {
                            captures.0.push((super::keys::opaque_key(key, head_offset(first, j)?), len));
                        }
                    } else {
                        captured.truncate(lo);
                    }
                }
            }
        }
        for &(k, n) in captures.0.iter() {
            self.maps.opaque_lifetimes.insert(k, n)?;
        }
        let all_captures = Captures { counts: &captures.0, regions: captured.as_slice() };
        sink.set_opaques(all_captures);
        sink.set_part(SigPart::Output);
        let written = match ret {
            // An expanded return type's ranges are in its expansion's text, not the fn's: a
            // miss there stays the refusal it was.
            Some(t) if expanded.is_none() => ty_or_miss(&rb, &mut self.tys, &ret_env, &rv, t, None, text, &mut misses, &mut sink)?,
            Some(t) => rb.ty_regions(&mut self.tys, &ret_env, &rv, t, &mut sink)?,
            None => {
                sink.push(&[], 0);
                intern(&mut self.tys, PNode::Tuple(List::EMPTY))?
            }
        };
        let mut return_regions: OwnedVec<'static, Name> = OwnedVec::new_in(alloc);
        if let Some(t) = ret {
            let mut regs = [Name(0); 8];
            let n = blaze_typeck::zir::collect_type_regions(&rv, t, &mut regs)?;
            return_regions.extend_from_slice_in(regs.get(..n).ok_or(Why::Unsupported("too many type regions", Range::new(0, 0)))?);
        }
        // Filed with the bounds' misses once the predicates are made (below); none is kept for
        // a head refused between here and there.
        self.type_misses.remove(&key);
        let mut kept = OwnedVec::with_capacity_in(misses.len() + view_misses.len(), self.tys.alloc());
        kept.extend(misses.iter().map(TypeMiss::kept));
        kept.extend(view_misses.into_iter());
        if flags & sig::GEN != 0 {
            return Err(Why::Unsupported("a `gen fn`", whole));
        }
        let c_variadic = flags & sig::VARIADIC != 0;
        // Each opaque's bounds as written, with the opaque type as `Self`, are its own
        // predicates (the checker's `Predicates(k)`); the written ones' bounds are made after
        // the fn's own bounds are known (a bound may name `T::Item`).
        if let Some((scope, elided)) = &opaque {
            // Successful runs are in written order. A refused opaque has no run to advance.
            let mut next = usize::try_from(first).map_err(|_| Why::Unsupported("capture range overflow", whole))?;
            for (j, &(t, me)) in opaques.0.iter().enumerate() {
                let k = super::keys::opaque_key(key, head_offset(first, j)?);
                let mut op = Preds::new_in(scope.clone_in(alloc));
                rb.impl_bounds(&mut self.tys, &ret_env, &rv, &[(t, me)], self.sized, &mut op)?;
                let filed = if let Some((count, &(_, len))) = in_scope.zip(all_captures.counts.get(next).filter(|&&(item, _)| item == k))
                {
                    let end = usize::try_from(len).ok().and_then(|n| written_start.checked_add(n)).ok_or(Why::Unsupported("capture range overflow", whole))?;
                    let run = captured.as_slice().get(written_start..end).ok_or(Why::Unsupported("invalid capture range", whole))?;
                    written_start = end;
                    next += 1;
                    opaque_filed(&rb, &mut self.tys, &self.maps, &ret_env, &rv, (&op, me), (count, run, all_captures, Some((t, rule, *elided))), (self_laid, scope), alloc)?
                } else {
                    Err(RegionGap::Laid(RegionRefusal::not_laid(NotLaidWhy::OpaqueCaptures, whole), SigPart::Output))
                };
                file_regions(self, k, filed)?;
                self.preds.insert(k, op)?;
                self.opaques.insert(k, (key, head_offset(first, j)?))?;
            }
        }
        // An `async fn f(..) -> T` is `fn f(..) -> impl Future<Output = T>` (the Reference,
        // "Async functions": "async fn example(x: &str) -> usize { x.len() }" is "roughly
        // equivalent to" "fn example<'a>(x: &'a str) -> impl Future<Output = usize> + 'a"):
        // its output is opaque 0 with the bounds `Future`, `Output = T` and `Sized`. Its body
        // is an async block (a coroutine): the checker's and the code builder's, not the head's.
        let mut async_info: Option<(ItemKey, ItemKey, List)> = None;
        let output = if is_async {
            let k = super::keys::opaque_key(key, 0);
            let me = intern(&mut self.tys, PNode::Opaque(k, ident))?;
            let args = intern_list(&mut self.tys, &[me])?;
            // Its clauses are derived (`Future`, `Output = T`, `Sized`); `Future` and `Output = T`
            // are laid below once `written_output` is numbered by `fn_regions`.
            let mut op = Preds::new_in(fn_scope.clone_in(alloc));
            // Keep the coroutine root and its opaque so typeck can report
            // BlazeEditionAsyncDenied even when the unit has no Future lang item.
            let future = match self.sized {
                Some(sized) => super::langs::future_trait(Paths { names }, sized)
                    .map_err(|e| Why::Program(format!("the `Future` trait of an `async fn`: {e}").into_boxed_str(), whole))?,
                None if config.denies_async() => None,
                None => return Err(Why::Unsupported("an `async fn` in a program with no `Sized` (no core)", whole)),
            };
            if let Some(fut) = future {
                let fut_ck = checker_of(fut);
                op.push(PClause::Trait { trait_: fut_ck, args }, hreg::Src::Derived);
                op.push(PClause::Projection { trait_: fut_ck, args, name: Name::of("Output"), term: written }, hreg::Src::Derived);
                async_info = Some((k, fut_ck, args));
            } else if !config.denies_async() {
                return Err(Why::Unsupported("an `async fn` in a program whose core has no `future::Future`", whole));
            }
            if let Some(s) = self.sized {
                op.push(PClause::Trait { trait_: checker_of(s), args }, hreg::Src::Derived);
            }
            let filed = if let Some(count) = in_scope {
                let count_usize = usize::try_from(count).map_err(|_| Why::Unsupported("invalid capture range", whole))?;
                let run = captured.as_slice().get(..count_usize).ok_or(Why::Unsupported("invalid capture range", whole))?;
                opaque_filed(&rb, &mut self.tys, &self.maps, &ret_env, &rv, (&op, me), (count, run, all_captures, None), (self_laid, &fn_scope), alloc)?
            } else {
                Err(RegionGap::Laid(RegionRefusal::not_laid(NotLaidWhy::AsyncCount, whole), SigPart::Output))
            };
            file_regions(self, k, filed)?;
            self.preds.insert(k, op)?;
            self.opaques.insert(k, (key, 0))?;
            me
        } else {
            written
        };
        let header = tc::FnPtrHeader { abi: abi_of(v, whole)?, safety: if flags & sig::UNSAFE != 0 { tc::Safety::Unsafe } else { tc::Safety::Safe }, c_variadic: false };
        // A fn an `extern` block in a body declares ([`super::foreign_locals`]): its own text
        // carries no ABI, its block's does, and it "is implicitly unsafe unless the safe
        // function qualifier is present" (the Reference, "External blocks").
        // A foreign STATIC of such a block takes the same answer (a static's head is made here
        // too, `Want::Fn` of a static): its block's ABI and `unsafe` unless written `safe`
        // (the Reference, [items.extern.static.safety]), exactly as `module_foreign_header`
        // answers a module-level block's static. Before, only a `ForeignKind::Fn` was taken
        // here and a body's foreign static fell through to the names source, which holds no
        // row for an item declared in a body (its key is derived at lowering, locals.rs): "a fn
        // with no body whose `extern` block the names source did not answer".
        //
        // The answer comes from where the head's TEXT came from (rule 30): an item whose text
        // is the body lowering's (`Locals::head`) is answered by `Locals` alone, never by the
        // names source, which cannot know it; any other item by the names source's row.
        let header = match self.locals.foreign(key) {
            Some(f) => tc::FnPtrHeader { abi: super::types::fn_ptr_abi(f.abi, whole)?, safety: if f.safe { tc::Safety::Safe } else { tc::Safety::Unsafe }, c_variadic: false },
            // An item declared in a body outside every `extern` block: a fn or static with no
            // body there is no Rust ("Functions", [items.fn.body]; "Static items": a static
            // outside an extern block has an initializer), refused by name.
            None if local && !has_body => return Err(Why::Unsupported(LOCAL_NO_BODY, whole)),
            None if local => header,
            // A fn a MODULE-LEVEL `extern` block declares: its block's ABI, and `unsafe` unless
            // written `safe` (super::foreign_head). Read as its own head before, it was a safe
            // Rust fn: aws-lc-rs's `EVP_aead_chacha20_poly1305` was no `unsafe extern "C" fn`
            // pointer (E0308) and libc's variadic `open` was refused as a `...` on a Rust fn.
            None => super::foreign_head::module_foreign_header(names, lib, container.is_some(), flags, header, whole)?,
        };
        if c_variadic && !header.abi.takes_c_variadic() {
            return Err(Why::Unsupported("`...` on a fn of an ABI other than \"C\" or \"system\" (the Reference, [items.extern.variadic.conventions])", whole));
        }
        if !has_body && has_infer_hole(self.tys.view(), written, alloc) {
            return Err(Why::Program("inferred return/error type `_` requires a function body".into(), whole));
        }
        let mut preds = Preds::new_in(fn_scope.clone_in(alloc));
        preds.inherit(inherited);
        if has_body {
            preds.keep_trait_misses();
        }
        b.predicates(&mut self.tys, &env, v, parent, None, self.sized, &mut preds)?;
        b.impl_bounds(&mut self.tys, &env, v, &anon.0, self.sized, &mut preds)?;
        let where_anons = Self::file_where_consts(names, &mut self.tys, &self.locals, &mut self.anon_marks, &self.fns, &self.preds, key, lib, owner, b.marks, env.module, v, &env, &bounds, parent + own, keys, &mut preds)?;
        // The bounds' E0405s: one per bound path (the parameter-bound walk and the predicates
        // walk each meet it), in text order. One the words cannot be made for (a path not in
        // the fn's own text) stays the head's error, as before.
        if let Some(found) = preds.trait_misses.take() {
            bound_misses.extend(found.iter().copied());
        }
        bound_misses.sort_by_key(|m| (m.1.start, m.1.end));
        crate::guarded::dedup_sorted_by(&mut bound_misses, |a, b| a.1 == b.1);
        for &(e, at) in bound_misses.iter() {
            let miss = TypeMiss::of_trait(names, text, e, at, alloc).ok_or(Why::Resolve(crate::resolve::ResolveError::Path(e), at))?;
            kept.push_in(miss.kept_as(MissOf::Trait));
        }
        kept.sort_by_key(|m| (m.at.start, m.at.end));
        if !kept.is_empty() {
            self.type_misses.insert(key, kept)?;
        }
        self.preds.insert(key, preds)?;
        let (module, self_) = (outer.module, outer.self_);
        // A free fn's const parameters are filed under its own key. A member's `lib` is its
        // CONTAINER's key (a member has no library key): filing there replaced the trait's or
        // impl's row with the container's plus this member's, so after `Iterator::next_chunk<const
        // N: usize>` the trait's index 1 read as a const parameter, and `sum<S>`'s `S` (index 1
        // too) was refused "a const parameter in a type position" when the trait's members
        // were made again. A member's own are in its `FnHead::consts`.
        if container.is_none() {
            self.maps.const_params.insert(lib, OwnedVec::from_slice_in(&cs, alloc))?;
        }
        // `#[rustc_legacy_const_generics(1)]` (stdarch's `vget_lane_u64(v, 0)`): the positions
        // of the call arguments that are the fn's own const generic arguments.
        let mut legacy_const_generics = OwnedVec::new_in(alloc);
        // The ZIR signature flags carry proof and spec. Recover ghost only from
        // a parser-remapped qualifier, never an identifier, comment or attribute.
        let mut flags = flags;
        if matches!(detail, ItemDetail::Fn { .. }) && sig::fn_mode(flags) == tc::FnMode::Exec
            && let Some(id) = krate
            && let Some(prefix) = whole.get(text)
            && prefix.contains("ghost")
        {
            let ed = super::const_words::module_edition(names, module);
            let input = parser::LexedStr::new(ed, prefix).to_input(ed);
            let tokens = input.tokens().with_extensions(names.blaze_extensions(id))
                .with_verification(names.verification_enabled(id));
            let parsed = parser::Reparser::top_level_item().parse(tokens);
            use parser::{Step, SyntaxKind as K};
            let mut steps = parsed.iter();
            if matches!(steps.next(), Some(Step::Enter { kind: K::FN })) {
                // Only direct FN tokens are modifiers. ATTR owns its entire token tree.
                let mut nested = 0usize;
                for step in steps {
                    match step {
                        Step::Enter { .. } => nested += 1,
                        Step::Exit if nested == 0 => break,
                        Step::Exit => nested -= 1,
                        Step::Token { kind: K::FN_KW, .. } if nested == 0 => break,
                        Step::Token { kind: K::GHOST_KW, .. } if nested == 0 => {
                            flags = sig::with_fn_mode(flags, tc::FnMode::Spec);
                            break;
                        }
                        Step::Token { .. } | Step::Error { .. } | Step::FloatSplit { .. } => {}
                    }
                }
            }
        }
        let mut qualifiers = FnQualifiers::of_flags(flags).note_lifetimes(text);
        let mut const_unstable: Option<Unstable> = None;
        let mut allow_const_fn_unstable = OwnedVec::new_in(alloc);
        let mut seen_unstable = guard(blaze_hash::cap::Set::new(), alloc);
        let mut cost = tc::CostContract::NONE;
        let mut saw_cost = false;
        let mut parametric = super::parametric::ParametricAttr::Unmarked;
        // Its declared effect row (effect-check.md, "Rows and marks"): a wrong form is kept as
        // the error the effect check names, never as unmarked.
        let mut effect_marks = blaze_effects::MarksReader::for_edition(effect_edition);
        if effect_edition.forbids_capability_effects() && signature_capability(v)?.is_some() {
            effect_marks.read_sig_error(blaze_effects::MarkError::CapabilityEffectInRow);
        }
        if let Some((error, _)) = pointer_error {
            effect_marks.read_sig_error(error);
        }
        if flags & sig::PURE != 0 {
            effect_marks.read_sig_pure();
        }
        let open_effect_base = match v.fn_effect_row()? {
            Some(row_ref) => read_effect_row(v, row_ref, &mut effect_marks)?,
            None => None,
        };
        if container_const {
            qualifiers.0 |= FnQualifiers::CONST.0;
        }
        if matches!(detail, ItemDetail::Static { .. } | ItemDetail::Const { .. }) {
            qualifiers.0 |= FnQualifiers::INITIALIZER;
        }
        let attrs = v.list(head::ATTRS);
        for (i, &n) in v.rows(attrs)?.iter().enumerate() {
            let a = v.attr(n)?;
            let path = v.text_at(a.path)?.trim();
            qualifiers.attribute(path);
            let mark_args = match a.meta {
                lf::AttrMeta::Path => blaze_effects::Args::None,
                lf::AttrMeta::Tokens => blaze_effects::Args::Tokens(v.text_at(a.args)?),
                lf::AttrMeta::KeyValue | lf::AttrMeta::Unsafe => blaze_effects::Args::Other,
            };
            effect_marks.read(path, mark_args);
            if super::parametric::ParametricAttr::recognizes(path) {
                let site = v.site(a.path)?;
                parametric.read(mark_args, site)?;
            }
            if path == "rustc_legacy_const_generics" {
                let r = v.site(v.row_range(head_offset(attrs.start, i)?)?)?;
                legacy_positions(v.text_at(a.args)?, r, &mut legacy_const_generics)?;
            } else if path == CONST_UNSTABLE_ATTR {
                const_unstable = Some(Unstable::of_args(v.text_at(a.args)?)?);
            } else if path == ALLOW_CONST_FN_UNSTABLE_ATTR && a.meta == lf::AttrMeta::Tokens {
                parse_allow_const_fn_unstable(v.text_at(a.args)?, &mut allow_const_fn_unstable, &mut seen_unstable.0);
            } else if super::fn_attrs::is_cost_attr(path) {
                if saw_cost {
                    cost = tc::CostContract::INVALID;
                } else {
                    saw_cost = true;
                    cost = if a.meta == lf::AttrMeta::Tokens {
                        super::fn_attrs::parse_fn_cost(v.text_at(a.args)?)
                    } else {
                        tc::CostContract::INVALID
                    };
                }
            }
        }
        if const_unstable.is_none() && qualifiers.is_const() && !qualifiers.is_const_stable() {
            if let Some(cu) = container_const_unstable {
                const_unstable = Some(cu.copy_owned());
            }
        }
        // Only a bodyless free declaration can bind a std-internal name. Compare every
        // active link_name against the name the binding rule uses, including a local
        // declaration's spelling in its enclosing extern block.
        if qualifiers.internal_symbol() && !has_body && container.is_none() {
            let name = if self.locals.foreign(key).is_some() {
                super::panic_entry::local_name(self, key).map_err(|error| Why::Unsupported(error.form(), whole))?
            } else {
                names.name_of(lib)
            };
            if let Some(name) = name {
                // The value cooked as the native image reads it (links.rs `symbol_of`: a value
                // written as a macro call is the names' row of the item, as the link table's).
                let edition = names
                    .crate_of(lib)
                    .and_then(|c| names.edition_of(c))
                    .ok_or(Why::Unsupported("a std-internal declaration of a crate whose edition is not read", whole))?;
                for &n in v.rows(attrs)? {
                    let attr = v.attr(n)?;
                    if v.text_at(attr.path)?.trim() != "link_name" {
                        continue;
                    }
                    let values_at = super::links::values_key(names, self, lib);
                    let renamed = super::links::with_symbol_of(
                        v.text_at(attr.args)?, Some(values_at), |item| names.attr_value(item, "link_name"), edition,
                        |res| res.map(|symbol| symbol != name)
                            .map_err(|error| Why::Program(format!("invalid `#[link_name]`: {error:?}").into_boxed_str(), whole)),
                    )?;
                    if renamed {
                        qualifiers.0 |= FnQualifiers::RENAMED_INTERNAL;
                        break;
                    }
                }
            }
        }
        // The signature's regions (D148), from the slots the walks above laid: numbered,
        // elided by the Reference's rules, late-bound marked, laid over `FnPtr(inputs..,
        // output)` and filed in the form the record writes ([`super::head_record::FiledRegions`]).
        inputs.push_in(output);
        let sig_list = intern_list(&mut self.tys, &inputs);
        let _ = inputs.pop();
        let sig_list = sig_list?;
        let sig_ty = intern(&mut self.tys, PNode::FnPtr(sig_list, header))?;
        // Every ADT's, trait's and associated type's count the column asks is read from the
        // names (D155: its crate's items record), whatever this store made before; no need is
        // raised for a count.
        let async_clause_nodes = match async_info {
            Some((op_k, fut_ck, fut_args)) => {
                let ex_tr = intern(&mut self.tys, PNode::ExTrait(fut_ck, fut_args))?;
                let ex_pr = intern(&mut self.tys, PNode::ExProj { trait_: fut_ck, name: Name::of("Output"), args: fut_args, term: written })?;
                Some((op_k, ex_tr, ex_pr))
            }
            None => None,
        };
        let mut async_op_filed: Option<(ItemKey, Result<super::head_record::FiledRegions, RegionGap>)> = None;
        let filed = match fn_regions(v, &sink, &sig, alloc)? {
            Err(why) => Err(RegionGap::placed(&sink, why)),
            Ok((params, sig_slots, written_slots)) => {
                // An opaque a member's container's record counted is counted as it counted it
                // ([`MemberArity`]); every declared count is the names' (D155).
                let counts = container.and_then(|c| self.regions.made(c)).map(super::head_record::FiledRegions::arity);
                let arity = MemberArity { container: counts, heads: HeadsArity { heads: &self.maps, opaques: sink.opaques(), names } };
                let view = self.tys.view();
                match (RegionCol::lay(&view, sig_ty, &arity, &sig_slots.0, alloc), written_slots.map(|w| RegionCol::lay(&view, written, &arity, &w.0, alloc)).transpose()) {
                    (Ok(sig_col), Ok(written_col)) => {
                        let captures = in_scope.and_then(|count| usize::try_from(count).ok().map(|len| (count, len)));
                        if let (Some((op_k, ex_tr, ex_pr)), Some((count, cap_len))) = (async_clause_nodes, captures) {
                            // The implicit future is always opaque zero and captures every parameter.
                            let cap_regs = captured.as_slice().get(..cap_len).ok_or(Why::Unsupported("invalid capture range", whole))?;
                            let mut op_hr = HeadRegions::new_in(LifetimeParams::new_in(count, alloc), alloc);
                            op_hr.opaque_captures = Some(count);
                            if let Ok(tr_col) = RegionCol::lay(&view, ex_tr, &arity, cap_regs, alloc) {
                                op_hr.clauses.push(tc::region_facts::ClauseRegions { nth: 0, binders: 0, col: tr_col });
                            }
                            if let Some(wc) = written_col.as_ref() {
                                let proj_regs = with alloc = alloc {
                                    let mut proj_regs = guard(CapVec::with_capacity(cap_len + wc.as_slice().len()), alloc);
                                    proj_regs.0.extend_from_slice(cap_regs);
                                    proj_regs.0.extend_from_slice(wc.as_slice());
                                    proj_regs
                                };
                                if let Ok(pr_col) = RegionCol::lay(&view, ex_pr, &arity, &proj_regs.0, alloc) {
                                    op_hr.clauses.push(tc::region_facts::ClauseRegions { nth: 1, binders: 0, col: pr_col });
                                }
                            }
                            let op_filed = super::head_record::FiledRegions::new(op_hr, &arity, view, alloc).map_err(RegionGap::Record);
                            async_op_filed = Some((op_k, op_filed));
                        }
                        let mut hr = HeadRegions::new_in(params, alloc);
                        hr.sig = Some(sig_col);
                        hr.written_output = written_col;
                        // Its clauses' columns and outlives (heads_regions.rs `fill_clauses`), in
                        // the numbering `params` is: the container's group first, so an inherited
                        // clause's column is its container's as filed (a trait's members' from
                        // `trait_inherits`, an impl's from its filed regions).
                        let container_heads = container.map_or(Ok(None), |c| match self_ {
                            SelfTy::Trait(_) => trait_columns(&self.trait_inherits, &self.trait_inherit_refusals, c),
                            SelfTy::Ty(..) | SelfTy::None => Ok(self.regions.made(c).map(super::head_record::FiledRegions::regions)),
                        });
                        let preds = self.preds.get(&key).ok_or(Why::Regions(RegionsRefusal::Disagree { what: "a fn whose clauses, filed above, are gone" }))?;
                        let own_bounds = with_own_param_bounds(&b, &mut self.tys, &self.regions, &arity, &env, v, preds, &fn_scope, self_laid, sink.captures(), alloc)?;
                        let fn_given = SelfGiven { param_bounds: &own_bounds, ..self_laid };
                        let laid = lay_listed(&b, &mut self.tys, &env, v, (preds, &[]), fn_given, sink.captures(), alloc)?;
                        let cx = hreg::Cx { v, facts: &arity, supers: Some(&arity), written: &laid, scope: &fn_scope, made: &[], alloc };
                        match container_heads.and_then(|columns| hreg::fill_clauses(&cx, &mut self.tys, preds, columns, &mut hr)) {
                            Ok(()) => {
                                let view = self.tys.view();
                                super::head_record::FiledRegions::new(hr, &arity, view, alloc).map_err(RegionGap::Record)
                            }
                            Err(why @ RegionsRefusal::Shadowed { .. }) => return Err(Why::Regions(why)),
                            Err(why) => Err(RegionGap::Clauses(why)),
                        }
                    }
                    (Err(e), _) | (_, Err(e)) => Err(RegionGap::Laid(RegionRefusal::Regions(e), SigPart::Whole)),
                }
            }
        };
        if let Some((op_k, op_filed)) = async_op_filed {
            if op_filed.is_ok() {
                file_regions(self, op_k, op_filed)?;
            }
        }
        for &(cond_key, head_owner, prefix) in where_anons.0.iter() {
            self.locals.file_head_anon(cond_key, head_owner, None, &[], prefix);
        }
        file_regions(self, key, filed)?;
        let fn_owner_lib = owner.map_or(lib, |(k, _)| k);
        let has_rec = Self::view_has_record_type(v);
        if has_rec {
            let rec_env = Env { module, params: &ps, bounds: Bounds::Done(&bounds), self_, self_assoc: &outer.assoc, anon: &anon.0, consts: &cs, body: None };
            self.register_record_defaults(names, keys, fn_owner_lib, key, owner, &rec_env, marks, v)?;
        }
        // Signature and attribute checks can both invalidate a parsed open row.
        let effects = effect_marks.finish();
        let open_effect_base = open_effect_base.filter(|_| !matches!(effects, blaze_effects::ItemRow::Malformed(_)));
        parametric.file(
            self, names, key,
            FnHead {
                lib,
                text,
                text_prefix,
                text_inline,
                container,
                parent,
                own,
                declared,
                self_param,
                header,
                unsafe_hazards: v.fn_hazards(),
                c_variadic,
                qualifiers,
                const_unstable,
                allow_const_fn_unstable,
                cost,
                authority: FnAuthority::from_head(effects, open_effect_base, using_params, explicit_empty_using),
                linear_type_params,
                consumes_params,
                param_views,
                fn_ptr_effects,
                effect_type_params,
                legacy_const_generics,
                inputs,
                input_names,
                positional_opt_out,
                param_defaults,
                default_scalars,
                param_callables,
                output,
                return_regions,
                param_regions,
                has_body,
                module,
                params: ps,
                consts: cs,
                bounds,
                self_,
                self_assoc: outer.assoc,
            },
        )
    }

    /// Resolve a parsed `.{...}` view clause (`&self.{a, mut b}`, `&T.{a, mut b}`, `&self.{.. - b}`)
    /// against the pointee struct ADT's declared fields, emitting `HeadMiss` entries on unknown or
    /// duplicate field names or non-struct targets.
    fn resolve_param_view<S: NamesSource<'n>>(
        &self,
        names: S,
        keys: &Keys,
        v: &ZirBodyView<'_>,
        pointee: PTy,
        outer_mutbl: tc::Mutbl,
        view_row: lf::RowIdx,
        view_misses: &mut OwnedVec<'static, HeadMiss>,
    ) -> Result<Option<tc::FieldView>, Why> {
        let clause_range = v.site(v.row_range(view_row.0)?)?;
        let not_struct = || HeadMiss {
            at: clause_range,
            words: "view type `.{...}` is only supported on struct types".into(),
            of: MissOf::ViewField,
        };
        let node = self.tys.view().node(pointee);
        let Ok(PNode::Adt(adt_key, _)) = node else {
            if !matches!(node, Ok(PNode::Error)) {
                view_misses.push_in(not_struct());
            }
            return Ok(None);
        };

        // Preserve the first position for duplicate names, but count all fields for complements.
        let work_alloc = self.work_alloc();
        let mut positions = guard(Map::<Name, usize>::new(), work_alloc);
        let mut field_count = 0usize;
        let mut add_field = |name: Name| {
            with alloc = work_alloc {
                positions.0.entry(name).or_insert(field_count);
            }
            field_count += 1;
        };
        if let Some(adt) = self.adts.get(&adt_key) {
            if adt.kind != tc::AdtKind::Struct {
                view_misses.push_in(not_struct());
                return Ok(None);
            }
            if let Some(var) = adt.variants.first() {
                let fields = adt.fields.as_slice().get(var.fields.range())
                    .ok_or(Why::Unsupported("invalid field range", clause_range))?;
                for f in fields {
                    add_field(f.name);
                }
            }
        } else if let Some(super::keys::Origin::Item(adt_lib)) = keys.origin(adt_key) {
            let mut slot = None;
            let Ok(frame) = self.lower_frame(names, *adt_lib, &mut slot) else {
                return Ok(None);
            };
            if frame.detail != ItemDetail::Struct {
                view_misses.push_in(not_struct());
                return Ok(None);
            }
            let av = frame.low.view();
            for (idx, &row) in av.rows(av.list(head::FIELDS))?.iter().enumerate() {
                let fld = lf::Field::decode(row)?;
                let nm = match fld.name {
                    Some(n) => Name::of(av.name_text(n)?),
                    None => Name::of_index(head_offset(0, idx)?),
                };
                add_field(nm);
            }
        } else {
            return Ok(None);
        }

        let clause = v.view_clause(view_row)?;
        let mut seen = tc::FieldSet::EMPTY;
        let mut readable = tc::FieldSet::EMPTY;
        let mut writable = tc::FieldSet::EMPTY;
        let mut excluded = tc::FieldSet::EMPTY;
        let outer_mut = outer_mutbl == tc::Mutbl::Mut;

        for row_ix in clause.fields.start..clause.fields.start + clause.fields.len {
            let vf = v.view_field(v.row(lf::RowIdx(row_ix))?)?;
            let ftext = v.name_text(vf.name)?;
            let frange = v.site(v.name_range(vf.name)?)?;
            let miss = |words| HeadMiss { at: frange, words, of: MissOf::ViewField };
            let Some(&pos) = positions.0.get(&Name::of(ftext)) else {
                view_misses.push_in(miss(format!("unknown field `{ftext}` in view type `.{{...}}`").into_boxed_str()));
                continue;
            };
            let pos = u16::try_from(pos).unwrap_or(tc::FieldSet::MAX_FIELDS);
            if pos >= tc::FieldSet::MAX_FIELDS {
                view_misses.push_in(miss(format!("field `{ftext}` exceeds the 256-field view type limit").into_boxed_str()));
                continue;
            }
            let bit = tc::FieldSet::singleton(pos);
            if !seen.is_disjoint(&bit) {
                view_misses.push_in(miss(format!("duplicate field `{ftext}` in view type `.{{...}}`").into_boxed_str()));
                continue;
            }
            seen = seen.union(bit);
            match vf.kind {
                lf::ViewFieldKind::Exclude => excluded = excluded.union(bit),
                lf::ViewFieldKind::Mut => {
                    writable = writable.union(bit);
                    readable = readable.union(bit);
                }
                lf::ViewFieldKind::Default if !clause.exclude => {
                    readable = readable.union(bit);
                    if outer_mut {
                        writable = writable.union(bit);
                    }
                }
                lf::ViewFieldKind::Default => {}
            }
        }

        let view = if clause.exclude {
            let n_fields = u16::try_from(field_count).unwrap_or(tc::FieldSet::MAX_FIELDS).min(tc::FieldSet::MAX_FIELDS);
            // In a complement, only explicit `mut` entries contribute writable overrides.
            tc::FieldView::from_complement(n_fields, excluded, outer_mut, writable)
        } else {
            tc::FieldView::new(readable, writable)
        };
        Ok(Some(view))
    }
}

/// Whether any type node reachable from `root` in `tys` is `PNode::Infer` (`_`).
pub(crate) fn has_infer_hole(tys: tc::PTys<'_>, root: PTy, alloc: Alloc<'_>) -> bool {
    with alloc = alloc {
        let mut work = guard(CapVec::new(), alloc);
        work.0.push(root);
        let mut steps = 0u32;
        while let Some(t) = work.0.pop() {
            steps += 1;
            if steps > 1 << 16 {
                return false;
            }
            let Ok(node) = tys.node(t) else { return false };
            if matches!(node, PNode::Infer) {
                return true;
            }
            if tys.children_of(node, &mut ExtendScratch(&mut work.0, alloc)).is_err() {
                return false;
            }
        }
        false
    }
}

/// A fn head's regions as the walk lays them (D148, piece L1a): numbering by declaration,
/// elision's three rules and E0106, a fn pointer's own variables. Each test has a planted
/// control that the property it checks would catch.
#[cfg(test)]
mod region_tests {
    use super::{Store, Want};
    use crate::front2::keys::{Keys, MemberKind, checker_of, member_key_of};
    use crate::front2::source::NamesSource;
    use crate::front2::tables::head_tests::{a, cells, world_of};
    use blaze_id::ItemKey as LibKey;
    use blaze_typeck::ItemKey;
    use blaze_typeck::regions::Region;
    use std::format;
    use std::string::String;
    use std::vec::Vec;

    const APP: &str = "pub fn f<'a, 'b>(y: &'b u8, x: &'a u8) -> &'a u8 { x }
pub struct S<'x> { r: &'x u8 }
impl<'x> S<'x> {
    pub fn g(&self, x: &u8) -> &u8 { x }
}
pub fn p(q: fn(&u8) -> &u8) {}
";

    const E0106: &str = "pub fn h(x: &u8, y: &u8) -> &u8 { x }\n";

    #[test]
    fn inferred_output_copies_only_reachable_nodes_in_source_order() {
        use blaze_typeck::{List, PNode, PTy, PTys};

        let (names, sized, frame) = world_of(APP);
        let owner = checker_of(item(names, "f"));
        let mut store = Store::new(sized, frame, a());
        // The stack visits Char before Bool. The unrelated Error must never be copied.
        let nodes = [PNode::Bool, PNode::Error, PNode::Char, PNode::Tuple(List { start: 0, len: 2 })];
        let children = [PTy(0), PTy(2)];
        assert_eq!(store.file_inferred_output(owner, PTys::flat(&nodes, &children), PTy(3)), Some(PTy(2)));
        assert_eq!(store.tys.view().get(PTy(0)), Some(&PNode::Bool));
        assert_eq!(store.tys.view().get(PTy(1)), Some(&PNode::Char));
    }

    #[test]
    fn inferred_output_counts_the_root_and_repeated_children_against_the_pop_limit() {
        use blaze_typeck::{List, PNode, PTy, PTys};

        let (names, sized, frame) = world_of(APP);
        let owner = checker_of(item(names, "f"));
        let mut store = Store::new(sized, frame, a());
        let children = std::vec![PTy(0); 65_536];
        let nodes = [
            PNode::Bool,
            PNode::Tuple(List { start: 0, len: 65_535 }),
            PNode::Tuple(List { start: 0, len: 65_536 }),
        ];
        let from = PTys::flat(&nodes, &children);
        assert_eq!(store.file_inferred_output(owner, from, PTy(1)), Some(PTy(1)));
        assert_eq!(store.file_inferred_output(owner, from, PTy(2)), None);
        assert_eq!(store.inferred_outputs.get(&owner), Some(&PTy(1)));
    }

    #[test]
    fn covariance_assertions_accept_shared_and_unused_parameters() {
        let (names, sized, frame) = world_of("
            #[blaze::covariant('a, T)]
            pub struct Shared<'a, T> { value: &'a T }
            #[blaze::covariant(T)]
            #[blaze::covariant('a, U)]
            pub enum Maybe<'a, T, U> { None, Some(&'a T) }
            #[blaze::covariant(T)]
            pub struct Outer<T> { inner: Inner<T> }
            #[blaze::covariant(T)]
            pub struct Inner<T> { next: *const Outer<T>, value: T }
        ");
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        for name in ["Shared", "Maybe", "Outer"] {
            store.ensure(names, &mut keys, Want::Adt(item(names, name)))
                .unwrap_or_else(|err| panic!("{name} should accept covariance: {err:?}"));
        }
    }

    #[test]
    fn covariance_assertions_reject_bad_fields_at_the_definition() {
        let (names, sized, frame) = world_of("
            pub trait Index { type Ptr<T>; }
            #[blaze::covariant(T)]
            pub struct RawParts<T, I: Index> { len: usize, ptr: I::Ptr<T> }
            #[blaze::covariant('a, T)]
            pub struct Unique<'a, T> { first: &'a T, exclusive: &'a mut T }
            #[blaze::covariant(T)]
            pub enum Action<T> { Idle, Call { callback: fn(T) } }
            #[blaze::covariant(T)]
            #[blaze::covariant('a)]
            pub struct Borrow<'a, T> { data: T, consume: fn(&'a u8) }
            #[blaze::covariant(U)]
            pub struct Typo<T> { value: T }
            pub struct Mutable<T> { value: *mut T }
            #[blaze::covariant(T)]
            pub struct Wrapper<T> { storage: Mutable<T> }
        ");
        for (name, details) in [
            ("RawParts", &["T", "invariant", "ptr"][..]),
            ("Unique", &["T", "invariant", "exclusive"]),
            ("Action", &["T", "contravariant", "callback"]),
            ("Borrow", &["'a", "contravariant", "consume"]),
            ("Typo", &["U", "unknown"]),
            ("Wrapper", &["T", "invariant", "storage"]),
        ] {
            let mut store = Store::new(sized, frame, a());
            let mut keys = Keys::new_in(a());
            let key = item(names, name);
            let err = crate::must_err(store.ensure(names, &mut keys, Want::Adt(key)), "invalid covariance");
            let super::HeadError::Item(at, why) = err else { panic!("{name}: {err:?}") };
            assert_eq!(at, key);
            let super::Why::Program(message, _) = *why else { panic!("{name}: {why:?}") };
            assert!(message.contains(name), "{name}: {message}");
            for &expected in details {
                assert!(message.contains(expected), "{name}: expected {expected:?} in {message}");
            }
        }
    }

    #[test]
    fn variant_publication_rejects_another_owner_or_marker_before_writing() {
        let (names, sized, frame) = world_of("pub enum E { A(u8), B } pub enum F { C }");
        let key = item(names, "E");
        let owner = checker_of(key);
        let other = checker_of(item(names, "F"));
        let mut source = Store::new(sized, frame, a());
        crate::must_ok(source.ensure(names, &mut Keys::new_in(a()), Want::Adt(key)), "lower E");
        let row = crate::must_some(source.adts.get(&owner), "E");
        let first = row.variants[0].key;
        let last = row.variants[1].key;
        assert!(source.validate_adt_publication(owner, row, &[]).is_ok());
        assert!(source.validate_adt_publication(other, row, &[]).is_err());
        for prior in [
            (other, false, row.variants[1].ctor),
            (owner, true, row.variants[1].ctor),
            (owner, false, super::tc::CtorKind::Tuple),
        ] {
            let mut store = Store::new(sized, frame, a());
            assert!(crate::must_ok(store.variant_non_exhaustive.insert(last, prior), "insert the prior variant").is_none());
            let err = crate::must_err(store.ensure(names, &mut Keys::new_in(a()), Want::Adt(key)), "conflicting variant");
            let super::HeadError::Item(at, why) = err else { panic!("unexpected error: {err:?}") };
            assert_eq!(at, key);
            let super::Why::Program(message, _) = *why else { panic!("expected a variant conflict") };
            assert!(message.contains("variant key"), "{message}");
            assert_eq!(store.variant_non_exhaustive.get(&last), Some(&prior));
            assert!(!store.variant_non_exhaustive.contains_key(&first));
            assert!(!store.ctors.contains_key(&first));
            assert!(!store.adts.contains_key(&owner));
        }
    }

    #[test]
    fn frozen_constructors_require_a_tuple_variant_in_either_import_order() {
        use crate::front2::head_record::{self, Head, HeadAt};

        #[derive(Clone, Copy, Debug)]
        enum Change {
            None,
            Generics,
            Arity,
            Input,
            Output,
        }
        let (names, sized, frame) = world_of(
            "pub struct S(pub u8); pub enum E { A(u8), B, C { x: u8 } }
             pub struct G<T>(pub T); pub enum H<T, const N: usize> { A(T) }",
        );
        for name in ["S", "E", "G", "H"] {
            let key = item(names, name);
            let owner = checker_of(key);
            let want = Want::Adt(key);
            let mut source = Store::new(sized, frame, a());
            crate::must_ok(source.ensure(names, &mut Keys::new_in(a()), want), "lower ADT");
            let variants = &crate::must_some(source.adts.get(&owner), "ADT").variants;
            // A tuple struct has its own synthetic member key, distinct from the ADT.
            let tuple = variants[0].key;
            assert_ne!(tuple, owner);
            let freeze = |at| crate::must_ok(head_record::encode(
                crate::must_ok(head_record::from_store(&source, at), "head"), source.tys.view(), a(),
            ), "freeze");
            let adt = freeze(HeadAt::Adt(key));
            let ctor = freeze(HeadAt::Ctor(tuple));
            let keys = variants.iter().map(|v| v.key).chain(core::iter::once(ItemKey(123)));
            let changes = [Change::Generics, Change::Arity, Change::Input, Change::Output];
            for (candidate, change) in keys.map(|k| (k, Change::None)).chain(changes.into_iter().map(|c| (tuple, c))) {
                for adt_first in [true, false] {
                    let store = Store::new(sized, frame, a());
                    let file_adt = || {
                        let head = crate::must_ok(head_record::decode(&adt, None, &store.tys, a()), "decode ADT");
                        store.file_one_head(want, HeadAt::Adt(key), head)
                    };
                    let file_ctor = |change| {
                        let mut head = crate::must_ok(head_record::decode(&ctor, None, &store.tys, a()), "decode constructor");
                        let Head::Ctor { key, sig, .. } = &mut head else { panic!("expected constructor") };
                        *key = candidate;
                        match change {
                            Change::None => {}
                            Change::Generics => sig.generics += 1,
                            Change::Arity => sig.inputs.clear(),
                            Change::Input => sig.inputs[0] = sig.output,
                            Change::Output => sig.output = sig.inputs[0],
                        }
                        store.file_one_head(want, HeadAt::Ctor(candidate), head)
                    };
                    let result = if adt_first {
                        crate::must_ok(file_adt(), "ADT first");
                        file_ctor(change)
                    } else {
                        crate::must_ok(file_ctor(change), "constructor first");
                        crate::must_ok(file_ctor(change), "replaying the same key must not count twice");
                        if !matches!(change, Change::None) {
                            assert!(file_ctor(Change::None).is_err(), "conflicting replay {change:?}");
                        }
                        file_adt()
                    };
                    let valid = candidate == tuple && matches!(change, Change::None);
                    assert_eq!(result.is_ok(), valid, "{name} {candidate:?} {change:?} adt_first={adt_first}");
                    assert_eq!(store.adts.contains_key(&owner), adt_first || valid);
                    assert_eq!(store.ctors.contains_key(&candidate), !adt_first || valid);
                }
            }
        }
    }

    #[test]
    fn unsigned_discriminants_keep_all_bits_and_advance_in_u128() {
        let (names, sized, frame) = world_of(
            "#[repr(u128)] pub enum E { A = 170141183460469231731687303715884105727, B, C = 340282366920938463463374607431768211455 }",
        );
        let key = item(names, "E");
        let mut store = Store::new(sized, frame, a());
        crate::must_ok(store.ensure(names, &mut Keys::new_in(a()), Want::Adt(key)), "lower E");
        let row = crate::must_some(store.adts.get(&checker_of(key)), "E");
        assert_eq!(&row.discrs[..], &[i128::MAX, i128::MIN, -1]);

        for (app, code) in [
            ("#[repr(u128)] pub enum E { A = 340282366920938463463374607431768211455, B }", "E0370"),
            ("#[repr(u128)] pub enum E { A = 340282366920938463463374607431768211455, B = 340282366920938463463374607431768211455 }", "E0081"),
        ] {
            let (names, sized, frame) = world_of(app);
            let mut store = Store::new(sized, frame, a());
            let err = crate::must_err(store.ensure(names, &mut Keys::new_in(a()), Want::Adt(item(names, "E"))), code);
            let super::HeadError::Item(_, why) = err else { panic!("expected item error") };
            let super::Why::Program(message, _) = *why else { panic!("expected {code}") };
            assert!(message.contains(code) && message.contains("340282366920938463463374607431768211455"));
        }
    }

    #[test]
    fn enum_duplicate_reports_the_first_variant_index_on_both_paths() {
        for (app, repeated) in [
            ("pub enum E { A, B, C, D, F = 3 }", 4),
            ("pub enum E { A, B, C, D, F, G, H, I, J, K, L, M, N, O, P, Q, R = 3 }", 16),
        ] {
            let (names, sized, frame) = world_of(app);
            let mut store = Store::new(sized, frame, a());
            let mut keys = Keys::new_in(a());
            let err = crate::must_err(store.ensure(names, &mut keys, Want::Adt(item(names, "E"))), "duplicate discriminant");
            match err {
                super::HeadError::Item(_, why) => {
                    let super::Why::Program(message, _) = *why else { panic!("expected E0081") };
                    assert_eq!(&*message, format!("discriminant value `3` assigned more than once (E0081): variants 3 and {repeated}"));
                }
                other => panic!("expected E0081, got {other:?}"),
            }
        }
    }

    #[test]
    fn identical_body_text_changes_identity_with_verification_gate() {
        use crate::front2::consts::item_code_id;
        let (plain, _, _) = world_of("fn run() {}");
        let (feature, _, _) = world_of("#![feature(blaze_verify)] fn run() {}");
        let (edition, _, _) = world_of("#![blaze::edition = \"2027\"] fn run() {}");
        let key = checker_of(item(plain, "run"));
        let text = Some("fn run() {}");
        let disabled = item_code_id(plain, key, text);
        let enabled = item_code_id(feature, key, text);
        assert_ne!(disabled, enabled);
        assert_eq!(enabled, item_code_id(edition, key, text));
    }

    #[test]
    fn implicit_callable_purity_belongs_to_the_defining_edition() {
        use crate::front2::tables::head_tests::world_with_std;
        use blaze_unit_graph::StdIs;

        for (std, implicit) in [(StdIs::Rust, false), (StdIs::Bstd(edition::BlazeEdition::Blaze2026_11), true)] {
            let (names, sized, frame) = world_with_std(
                "#![no_std]\nfn f(unmarked: fn(), marked: fn() / {}, stateful: fn() / {state}) {}",
                std,
            );
            let mut store = Store::new(sized, frame, a());
            let (want, key) = free("f")(names);
            crate::must_ok(store.ensure(names, &mut Keys::new_in(a()), want), "lower callable parameters");
            let head = crate::must_some(store.fns.get(&key), "function head");
            let [unmarked, Some((_, pure)), Some((_, state))] = head.param_callables.as_slice() else {
                panic!("missing explicit callable contracts");
            };
            assert!(pure.base().is_pure());
            assert_eq!(state.base(), blaze_effects::EffectSet::STATE);
            assert_eq!(unmarked.map(|(_, row)| row), implicit.then_some(*pure));
        }
    }

    #[test]
    fn function_grant_and_input_slots_survive_head_replay() {
        use crate::front2::head_record::{self, Head, HeadAt};
        use crate::front2::tables::head_tests::world_with_std;
        use blaze_unit_graph::StdIs;
        use blaze_zir::{UnsafeHazard, UnsafeHazardSet, UnsafeHazards};

        let edition = edition::BlazeEdition::Blaze2026_11;
        let (names, sized, frame) = world_with_std(
            "#![no_std]\nunsafe(ptr) fn f(tag: u8, run: fn() / {state}, n: u32 = 5) {}",
            StdIs::Bstd(edition),
        );
        assert_eq!(names.blaze_edition(0), Some(edition));
        let mut store = Store::new(sized, frame, a());
        let (want, key) = free("f")(names);
        crate::must_ok(store.ensure(names, &mut Keys::new_in(a()), want), "lower signature");
        let head = crate::must_some(store.fns.get(&key), "function head");
        assert_eq!(head.unsafe_hazards, Some(UnsafeHazards::Scoped(UnsafeHazardSet::singleton(UnsafeHazard::Ptr))));
        assert_eq!(head.param_defaults.as_slice(), &[false, false, true]);
        assert!(matches!(head.param_callables.as_slice(), [None, Some((_, row)), None]
            if row.base() == blaze_effects::EffectSet::STATE));
        let record = crate::must_ok(head_record::from_store(&store, HeadAt::Fn(key)), "function record");
        let bytes = crate::must_ok(head_record::encode(record, store.tys.view(), a()), "encode head");
        let opened = crate::must_ok(head_record::decode(&bytes, Some(head.text), &store.tys, a()), "decode head");
        let Head::Fn { head: back, .. } = opened else { panic!("expected a function head") };
        assert_eq!(back.unsafe_hazards, head.unsafe_hazards);
        assert_eq!(back.param_defaults.as_slice(), head.param_defaults.as_slice());
        assert_eq!(back.param_callables.as_slice(), head.param_callables.as_slice());
    }

    #[test]
    fn invalid_open_effect_row_preserves_only_the_error_in_the_head_record() {
        use crate::front2::head_record::{self, Head, HeadAt};
        use blaze_effects::{ItemRow, MarkError};

        let (names, sized, frame) = world_of("fn f() / {device, block, ..e} {}");
        let mut store = Store::new(sized, frame, a());
        let (want, key) = free("f")(names);
        crate::must_ok(store.ensure(names, &mut Keys::new_in(a()), want), "lower malformed row");
        let head = crate::must_some(store.fns.get(&key), "function head");
        assert_eq!(head.authority.effects(), ItemRow::Malformed(MarkError::DeviceHostEffect));
        assert_eq!(head.authority.open_effect_base(), None);
        let record = crate::must_ok(head_record::from_store(&store, HeadAt::Fn(key)), "function record");
        let bytes = crate::must_ok(head_record::encode(record, store.tys.view(), a()), "encode head");
        let opened = crate::must_ok(head_record::decode(&bytes, Some(head.text), &store.tys, a()), "decode head");
        assert!(matches!(&opened, Head::Fn { head: back, .. }
            if back.authority.effects() == head.authority.effects() && back.authority.open_effect_base().is_none()));
    }

    #[test]
    fn verification_modes_reach_signatures_and_round_trip_through_head_records() {
        use crate::front2::head_record::{self, Head, HeadAt};
        use blaze_typeck::FnMode;

        let (names, sized, frame) = world_of("#![feature(blaze_verify)]
            #[cfg_attr(any(), marker(fn))]
            ghost fn model() -> bool { true }
            spec fn legacy_model() -> bool { true }
            proof fn lemma() {}
            fn run() {}");
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        for (name, mode) in [("model", FnMode::Spec), ("legacy_model", FnMode::Spec), ("lemma", FnMode::Proof), ("run", FnMode::Exec)] {
            let (want, key) = free(name)(names);
            store.ensure(names, &mut keys, want).unwrap_or_else(|e| panic!("ensure {name}: {e:?}"));
            let head = crate::must_some(store.fns.get(&key), "function head");
            assert_eq!(head.fn_sig(head.output, store.tys.view()).fn_mode, mode);
            let record = crate::must_ok(head_record::from_store(&store, HeadAt::Fn(key)), "function record");
            let bytes = crate::must_ok(head_record::encode(record, store.tys.view(), a()), "encode head");
            let opened = crate::must_ok(head_record::decode(&bytes, Some(head.text), &store.tys, a()), "decode head");
            let Head::Fn { head: back, .. } = &opened else {
                panic!("expected a function record for {name}");
            };
            assert_eq!(back.sig_meta().fn_mode, mode);
            let facts = head_record::FnRowFacts::from_fn_head(head, false, false);
            let mut row = facts.to_le_bytes();
            let restored = crate::must_ok(head_record::FnRowFacts::from_le_bytes(row), "decode fn row");
            assert_eq!(restored.fn_mode, mode);
            row[7] = 3;
            assert!(head_record::FnRowFacts::from_le_bytes(row).is_err());
        }
    }

    #[test]
    fn function_mode_preserves_other_qualifiers() {
        use super::{FnQualifiers, sig, tc};
        for mode in [tc::FnMode::Exec, tc::FnMode::Proof, tc::FnMode::Spec] {
            let flags = sig::with_fn_mode(sig::CONST | sig::PURE, mode);
            let q = FnQualifiers::of_flags(flags);
            assert_eq!(q.fn_mode(), mode);
            assert!(q.is_const() && q.pure());
            assert_eq!(FnQualifiers::from_bits(q.bits()), Some(q));
        }
        assert!(FnQualifiers::from_bits(FnQualifiers::MODE_MASK).is_none());
    }

    #[test]
    fn parser_cfg_matches_linear_lookup_before_and_after_a_miss() {
        use blaze_zir::body::Cfg;

        let mut atoms = [("feature", Some("a")); 17];
        atoms[16] = ("feature", Some("z"));
        for _ in 0..2 {
            let mut linear = super::CrateCfg::atoms_only(&atoms);
            let mut parser = super::CrateCfg::atoms_only(&atoms).for_parser();
            for value in [Some("z"), None, Some("a"), Some("z"), Some("b")] {
                assert_eq!(parser.atom("feature", value), linear.atom("feature", value));
            }
            atoms.reverse();
        }
    }

    /// The free fn `name` of the app crate (crate 0 of `world_of`).
    fn item(names: crate::front2::tables::head_tests::Src, name: &str) -> LibKey {
        let mut found = None;
        NamesSource::each_item(names, 0, &mut |key, _| {
            if NamesSource::name_of(names, key) == Some(name) {
                found = Some(key);
            }
        });
        found.unwrap_or_else(|| panic!("`{name}` in the fixture"))
    }

    /// The fn of `want` made in a fresh store: its signature's regions and late-bound
    /// parameters, or why there are none.
    fn sig_of(app: &'static str, want: impl Fn(crate::front2::tables::head_tests::Src) -> (Want, ItemKey)) -> Result<(Vec<Region>, Vec<bool>), String> {
        let (names, sized, frame) = world_of(app);
        let (w, key) = want(names);
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        store.ensure(names, &mut keys, w).map_err(|e| format!("ensure: {e:?}"))?;
        if let Some(why) = store.fn_gaps.get(&key) {
            return Err(format!("{why:?}"));
        }
        let Some(filed) = store.regions.made(key) else {
            return Err(format!("no regions filed: {:?}", store.region_gaps.get(&key)));
        };
        let hr = filed.regions();
        let sig = hr.sig.as_ref().ok_or_else(|| String::from("no signature column"))?;
        let mut late = Vec::new();
        for i in 0..hr.params.count() {
            late.push(hr.params.is_late(i).map_err(|e| format!("{e:?}"))?);
        }
        Ok((sig.as_slice().to_vec(), late))
    }

    fn free(name: &'static str) -> impl Fn(crate::front2::tables::head_tests::Src) -> (Want, ItemKey) {
        move |names| {
            let lib = item(names, name);
            (Want::Fn(lib), checker_of(lib))
        }
    }

    /// The numbering by declaration a planted bug would replace: first appearance in the
    /// inputs (`'b` met first would be `Param(0)`).
    fn by_first_appearance(laid: &[Region]) -> Vec<Region> {
        let mut seen: Vec<Region> = Vec::new();
        laid.iter()
            .map(|&r| match r {
                Region::Param(_) => {
                    let i = match seen.iter().position(|&s| s == r) {
                        Some(i) => i,
                        None => {
                            seen.push(r);
                            seen.len() - 1
                        }
                    };
                    Region::Param(crate::must_ok(u32::try_from(i), "region index"))
                }
                other => other,
            })
            .collect()
    }

    /// `fn f<'a, 'b>(y: &'b u8, x: &'a u8) -> &'a u8` lays `[Param(1), Param(0), Param(0)]`:
    /// `'a` is 0 and `'b` is 1 by declaration, wherever they are first written. Control: the
    /// first-appearance numbering (the planted bug) lays `[Param(0), Param(1), Param(1)]`,
    /// which this test refuses.
    #[test]
    fn a_fn_numbers_its_lifetimes_by_declaration() {
        let (sig, late) = sig_of(APP, free("f")).unwrap_or_else(|e| panic!("`f`'s regions: {e}"));
        let want = [Region::Param(1), Region::Param(0), Region::Param(0)];
        assert_eq!(sig, want, "ORACLE: `f`'s signature column");
        let planted = by_first_appearance(&sig);
        assert_eq!(planted, [Region::Param(0), Region::Param(1), Region::Param(1)], "CONTROL: the planted numbering");
        assert_ne!(planted[..], want[..], "CONTROL: first-appearance numbering passes the oracle");
        // Both are used in the inputs and named by no bound: late-bound.
        assert_eq!(late, [true, true], "`'a` and `'b` late-bound");
    }

    /// `impl<'x> S<'x> { fn g(&self, x: &u8) -> &u8 }` elides its output to `&self`'s
    /// lifetime: `'x` is the container's `Param(0)`, `&self`'s elided lifetime `Param(1)`,
    /// `x`'s `Param(2)`; the column over `FnPtr(&S<'x>, &u8, &u8)` is `[1, 0, 2, 1]`.
    /// Control: the output does not take `x`'s lifetime (the one-input rule would, were it
    /// asked first; with two input lifetimes and no receiver rule it would be E0106).
    #[test]
    fn a_method_elides_its_output_to_self() {
        let g = |names| {
            let mut found = None;
            for w in cells(names).iter() {
                if let Want::MemberFn(lib, k) = *w {
                    if k == member_key_of(checker_of(lib), MemberKind::Fn, "g") {
                        found = Some((*w, k));
                    }
                }
            }
            crate::must_some(found, "`S::g`'s cell")
        };
        let (sig, late) = sig_of(APP, g).unwrap_or_else(|e| panic!("`g`'s regions: {e}"));
        assert_eq!(sig, [Region::Param(1), Region::Param(0), Region::Param(2), Region::Param(1)], "ORACLE: `g`'s signature column");
        assert_ne!(sig[3], sig[2], "CONTROL: the output took `x`'s lifetime");
        // The container's `'x` is early-bound; the two elided inputs are late.
        assert_eq!(late, [false, true, true], "`g`'s late-bound parameters");
    }

    /// `fn h(x: &u8, y: &u8) -> &u8` is E0106: two input lifetimes, no receiver. Control: the
    /// same fn with one input (`fn h(x: &u8) -> &u8`) is laid, its output `x`'s.
    #[test]
    fn two_inputs_and_an_elided_output_is_e0106() {
        let refused = crate::must_err(sig_of(E0106, free("h")), "ORACLE: `h` was laid");
        assert!(refused.contains("E0106"), "ORACLE: `h`'s refusal names E0106: {refused}");
        let (sig, _) = sig_of("pub fn h(x: &u8) -> &u8 { x }\n", free("h")).unwrap_or_else(|e| panic!("CONTROL: one input refused: {e}"));
        assert_eq!(sig, [Region::Param(0), Region::Param(0)], "CONTROL: one input's lifetime is the output's");
    }

    /// A `'static` inside a type alias's definition is no input lifetime of a signature that
    /// names the alias (`harness::client::ordered`'s `&[SessionInfo]`): the one elided `&` is
    /// the output's. Control: the same `'static` written in the signature itself is a second
    /// input lifetime, E0106. Flips if `AliasSlot::Static` is laid `Slot::written` again.
    #[test]
    fn an_aliass_own_static_is_no_input_lifetime() {
        const ALIAS: &str = "pub struct Foo<'a>(pub &'a u8);\npub type S = Foo<'static>;\npub fn h(x: &u8, s: S) -> &u8 { let _ = s; x }\n";
        const DIRECT: &str = "pub struct Foo<'a>(pub &'a u8);\npub fn h(x: &u8, s: Foo<'static>) -> &u8 { let _ = s; x }\n";
        if let Err(e) = sig_of(ALIAS, free("h")) {
            panic!("ORACLE: an alias's own `'static` was counted as an input lifetime: {e}");
        }
        let refused = crate::must_err(sig_of(DIRECT, free("h")), "CONTROL: a written `'static` beside an elided `&` was laid");
        assert!(refused.contains("E0106"), "CONTROL: the refusal names E0106: {refused}");
    }

    /// Smart-pointer reference receivers (`self: &Arc<Self>`, `self: Pin<&mut Self>` — as in
    /// `commonware-runtime`'s `Opens::open(self: &Arc<Self>, partition: &str, name: &[u8]) ->
    /// Opened<'_>`) elide output lifetimes to that single receiver reference's lifetime (RFC 2394).
    /// Controls: two references on the receiver spine (`self: &&Self`) or zero references
    /// (`self: Box<Self>`) with multiple ref inputs MUST still report E0106.
    #[test]
    fn a_smart_pointer_ref_receiver_elides_output_to_self() {
        const SRC: &str = "\
pub struct Wrap<T>(T);
pub struct Guard<'a>(&'a u8);
pub struct Opens;
impl Opens {
    pub fn open_ref_wrap(self: &Wrap<Self>, a: &u8, b: &u8) -> Guard<'_> { loop {} }
    pub fn open_wrap_ref(self: Wrap<&mut Self>, a: &u8, b: &u8) -> Guard<'_> { loop {} }
    pub fn bad_double_ref(self: &&Self, a: &u8) -> Guard<'_> { loop {} }
    pub fn bad_no_ref(self: Wrap<Self>, a: &u8, b: &u8) -> Guard<'_> { loop {} }
}
";
        let method = |name: &'static str| {
            move |names: crate::front2::tables::head_tests::Src| {
                let mut found = None;
                for w in cells(names).iter() {
                    if let Want::MemberFn(lib, k) = *w {
                        if k == member_key_of(checker_of(lib), MemberKind::Fn, name) {
                            found = Some((*w, k));
                        }
                    }
                }
                found.unwrap_or_else(|| panic!("`Opens::{name}`'s cell"))
            }
        };
        let (sig_rw, late_rw) = sig_of(SRC, method("open_ref_wrap")).unwrap_or_else(|e| panic!("`open_ref_wrap` refused: {e}"));
        assert_eq!(sig_rw, [Region::Param(0), Region::Param(1), Region::Param(2), Region::Param(0)], "ORACLE: `&Wrap<Self>` elides output to receiver ref");
        assert_eq!(late_rw, [true, true, true], "`open_ref_wrap` late-bound elided inputs");

        let (sig_wr, late_wr) = sig_of(SRC, method("open_wrap_ref")).unwrap_or_else(|e| panic!("`open_wrap_ref` refused: {e}"));
        assert_eq!(sig_wr, [Region::Param(0), Region::Param(1), Region::Param(2), Region::Param(0)], "ORACLE: `Wrap<&mut Self>` elides output to receiver ref");
        assert_eq!(late_wr, [true, true, true], "`open_wrap_ref` late-bound elided inputs");

        let err_double = crate::must_err(sig_of(SRC, method("bad_double_ref")), "CONTROL: `&&Self` with extra ref input must be E0106");
        assert!(err_double.contains("E0106"), "CONTROL: `&&Self` refusal names E0106: {err_double}");

        let err_none = crate::must_err(sig_of(SRC, method("bad_no_ref")), "CONTROL: `Wrap<Self>` with two ref inputs must be E0106");
        assert!(err_none.contains("E0106"), "CONTROL: `Wrap<Self>` refusal names E0106: {err_none}");
    }

    /// A fn pointer argument `fn(&u8) -> &u8` binds its own lifetime: both slots are
    /// `Late { binder: 1, var: 0 }` (the signature's root fn pointer is binder 0, the argument
    /// binder 1), and the fn has no lifetime parameter. Control: they are not the fn's
    /// parameters (a producer that numbered the inner elision in the fn's group would lay
    /// `Param(0)` and count one parameter).
    #[test]
    fn a_fn_pointer_argument_binds_its_own_lifetimes() {
        let (sig, late) = sig_of(APP, free("p")).unwrap_or_else(|e| panic!("`p`'s regions: {e}"));
        let inner = Region::Late { binder: 1, var: 0 };
        assert_eq!(sig, [inner, inner], "ORACLE: `p`'s signature column");
        assert!(late.is_empty(), "CONTROL: the fn pointer's lifetime became a parameter of `p`: {late:?}");
        assert!(!sig.contains(&Region::Param(0)), "CONTROL: the inner elision was numbered in `p`'s group");
    }

    /// D148 end to end: the signature walk's numbering (L1a) and the clauses' (L1b, through
    /// the container's and the fn's `Scope`) meet in one head. `g`'s lifetimes are the
    /// container's `'x` (`Param(0)`), its own `'a` (`Param(1)`), then `&self`'s elided one
    /// (`Param(2)`); its column over `FnPtr(&S<'x>, &'a T, &'a T)` is `[2, 0, 1, 1]`; its
    /// clauses give one `T: 'a` (`TypeOutlives` at `Param(1)`) and one `'x: 'a`
    /// (`RegionOutlives(Param(0), Param(1))`); and its head record opens to the same regions
    /// and writes the same bytes again (rule 26). Control (rule 23): without `where 'x: 'a`
    /// the region outlives goes, so it is read from the clause, and its swapped numbering
    /// (`'a` first, the planted bug of numbering the fn's own before its container's) is not
    /// what is filed.
    #[test]
    fn a_member_s_clauses_and_signature_share_one_numbering() {
        use crate::front2::head_record::{self, Head, HeadAt};
        use blaze_typeck::region_facts::Outlives;
        const FIXTURE: &str = "pub struct S<'x> { r: &'x u8 }
impl<'x> S<'x> {
    pub fn g<'a, T: 'a>(&self, x: &'a T) -> &'a T where 'x: 'a { x }
}
";
        const NO_WHERE: &str = "pub struct S<'x> { r: &'x u8 }
impl<'x> S<'x> {
    pub fn g<'a, T: 'a>(&self, x: &'a T) -> &'a T { x }
}
";
        let (p0, p1, p2) = (Region::Param(0), Region::Param(1), Region::Param(2));
        // The made store, `g`'s key, and its outlives as filed.
        let made = |app: &'static str| {
            let (names, sized, frame) = world_of(app);
            let mut found = None;
            for w in cells(names).iter() {
                if let Want::MemberFn(lib, k) = *w {
                    if k == member_key_of(checker_of(lib), MemberKind::Fn, "g") {
                        found = Some((*w, k));
                    }
                }
            }
            let (w, key) = crate::must_some(found, "`S::g`'s cell");
            let mut store = Store::new(sized, frame, a());
            let mut keys = Keys::new_in(a());
            store.ensure(names, &mut keys, w).unwrap_or_else(|e| panic!("ensure: {e:?}"));
            assert!(store.fn_gaps.get(&key).is_none(), "`g` refused: {:?}", store.fn_gaps.get(&key));
            (store, key)
        };
        let (store, key) = made(FIXTURE);
        let filed = store.regions.made(key).unwrap_or_else(|| panic!("ORACLE: no regions filed for `g`: {:?}", store.region_gaps.get(&key)));
        let hr = filed.regions();
        assert_eq!(hr.params.count(), 3, "ORACLE: `g`'s lifetimes are `'x`, `'a` and `&self`'s");
        let sig = crate::must_some(hr.sig.as_ref(), "`g`'s signature column");
        assert_eq!(sig.as_slice(), [p2, p0, p1, p1], "ORACLE: `g`'s signature column");
        let types: Vec<Region> = hr.outlives.iter().filter_map(|o| match *o { Outlives::Type { region, .. } => Some(region), Outlives::Region { .. } => None }).collect();
        let regions: Vec<(Region, Region)> = hr.outlives.iter().filter_map(|o| match *o { Outlives::Region { long, short } => Some((long, short)), Outlives::Type { .. } => None }).collect();
        assert_eq!(types, [p1], "ORACLE: one `T: 'a`, at `'a`'s number");
        assert_eq!(regions, [(p0, p1)], "ORACLE: one `'x: 'a`, the container's `'x` first");
        assert!(!regions.contains(&(p1, p0)), "CONTROL: the fn's own lifetimes were numbered before its container's");
        // The head record: opened, the same regions; written again, the same bytes.
        let text = crate::must_some(store.fns.get(&key), "`g`'s head").text;
        let bytes = head_record::encode(head_record::from_store(&store, HeadAt::Fn(key)).unwrap_or_else(|e| panic!("from the store: {e}")), store.tys.view(), a()).unwrap_or_else(|e| panic!("encode: {e}"));
        let opened = head_record::decode(&bytes, Some(text), &store.tys, a()).unwrap_or_else(|e| panic!("decode: {e}"));
        let Head::Fn { regions: Some(back), .. } = &opened else {
            panic!("ORACLE: `g`'s record opened with no regions")
        };
        assert!(back.regions().same(hr), "ORACLE: `g`'s regions changed in the round trip");
        let again = head_record::encode(opened.as_ref(), store.tys.view(), a()).unwrap_or_else(|e| panic!("re-encode: {e}"));
        assert_eq!(&again[..], &bytes[..], "ORACLE: `g`'s record written again is other bytes (rule 26)");
        // CONTROL: the cause removed, the effect goes; the rest stays.
        let (bare, bare_key) = made(NO_WHERE);
        let bare_filed = bare.regions.made(bare_key).unwrap_or_else(|| panic!("CONTROL: no regions filed: {:?}", bare.region_gaps.get(&bare_key)));
        let bare_hr = bare_filed.regions();
        assert!(!bare_hr.outlives.iter().any(|o| matches!(o, Outlives::Region { .. })), "CONTROL: a region outlives with no `'x: 'a` written");
        assert!(bare_hr.outlives.iter().any(|o| matches!(*o, Outlives::Type { region, .. } if region == p1)), "CONTROL: `T: 'a` went with the where clause");
        assert!(!bare_hr.same(hr), "CONTROL: `same` cannot tell the two heads apart");
    }

    /// serde's shape: `deserialize_seq<V: Visitor<'de>>(self, v: V) -> V::Value` counts
    /// `Visitor`'s lifetimes for its bound and its projection, and those counts are facts of
    /// `Visitor`'s TEXT (D155: its crate's items record, read through the names), whichever way
    /// the store got `Visitor`'s head; the projection's slot is the bound's `'de` (types.rs
    /// `projection_slots`). Oracle: the member's regions are laid (one slot, the projection's
    /// `'de`) in a fresh store asked for the member first, and alike in a store that filed
    /// `Visitor`'s head from its record (which carries no count). Control (rule 23): with the
    /// names answering no count for `Visitor` (`Records::plant_no_lifetimes`) the member's
    /// regions are refused by name, in a fresh store, so the names are what counted it.
    #[test]
    fn a_member_counts_a_restored_trait_s_lifetimes() {
        use crate::front2::head_record::{self, Head, HeadAt};
        const SERDE: &str = "pub trait Visitor<'de> {
    type Value;
}
pub trait Deserializer<'de> {
    fn deserialize_seq<V: Visitor<'de>>(self, v: V) -> V::Value;
}
";
        let (names, sized, frame) = world_of(SERDE);
        let visitor = item(names, "Visitor");
        let deserializer = item(names, "Deserializer");
        let member = member_key_of(checker_of(deserializer), MemberKind::Fn, "deserialize_seq");
        let laid = |store: &Store<'_>| -> Result<Vec<Region>, String> {
            if let Some(why) = store.fn_gaps.get(&member) {
                return Err(format!("refused: {why:?}"));
            }
            let filed = store.regions.made(member).ok_or_else(|| format!("no regions filed: {:?}", store.region_gaps.get(&member)))?;
            let sig = filed.regions().sig.as_ref().ok_or_else(|| String::from("no signature column"))?;
            Ok(sig.as_slice().to_vec())
        };
        // A fresh store asked for the member first.
        let mut fresh = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        fresh.ensure(names, &mut keys, Want::Members(deserializer)).unwrap_or_else(|e| panic!("ensure the members: {e:?}"));
        let first = laid(&fresh).unwrap_or_else(|e| panic!("ORACLE: asked first, `deserialize_seq`'s regions: {e}"));
        // `self: Self` and `v: V` hold none; `V::Value`'s one is the bound's `'de`, the
        // container's first lifetime.
        assert_eq!(first, [Region::Param(0)], "ORACLE: `V::Value`'s one slot is `Visitor<'de>`'s `'de`");
        // `Visitor`'s head alone, as its own cell freezes it: its record.
        let mut own = Store::new(sized, frame, a());
        let mut own_keys = Keys::new_in(a());
        own.ensure(names, &mut own_keys, Want::Head(visitor)).unwrap_or_else(|e| panic!("ensure `Visitor`'s head: {e:?}"));
        let bytes = head_record::encode(head_record::from_store(&own, HeadAt::Trait(visitor)).unwrap_or_else(|e| panic!("from the store: {e}")), own.tys.view(), a())
            .unwrap_or_else(|e| panic!("encode: {e}"));
        // A store seeded with that record, then asked for the member.
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        let opened = head_record::decode(&bytes, None, &store.tys, a()).unwrap_or_else(|e| panic!("decode: {e}"));
        assert!(matches!(opened, Head::Trait { .. }), "`Visitor`'s record is not a trait's");
        store.file_heads(names, Want::Head(visitor), [(HeadAt::Trait(visitor), opened)]).unwrap_or_else(|e| panic!("file `Visitor`'s head: {e:?}"));
        assert!(store.maps.trait_lifetimes.get(&checker_of(visitor)).is_none(), "ORACLE: filing `Visitor`'s record filed a count for the walk (D155: the names hold it)");
        store.ensure(names, &mut keys, Want::Members(deserializer)).unwrap_or_else(|e| panic!("ensure the members over `Visitor`'s record: {e:?}"));
        let restored = laid(&store).unwrap_or_else(|e| panic!("ORACLE: `Visitor` filed from its record, `deserialize_seq`'s regions: {e}"));
        assert_eq!(restored, first, "ORACLE: the member's column depends on how `Visitor`'s head was got (rule 25)");
        // CONTROL: the names answer no count for `Visitor`; a fresh store refuses the column.
        names.plant_no_lifetimes(visitor);
        let mut planted = Store::new(sized, frame, a());
        let mut planted_keys = Keys::new_in(a());
        let refused = match planted.ensure(names, &mut planted_keys, Want::Members(deserializer)) {
            Ok(()) => crate::must_err(laid(&planted), "CONTROL: with `Visitor`'s count unanswered the member's regions were laid"),
            Err(e) => format!("ensure the members: {e:?}"),
        };
        let kind = planted.region_gaps.get(&member).map(super::RegionGap::unlaid);
        assert_eq!(kind, Some(crate::front2::head_record::Unlaid::Counts), "CONTROL: the refusal is not `Counts`: {refused}");
        std::println!("deserialize_seq: {first:?} fresh and restored; without the count: {refused}");
    }

    /// The derive's shape (D155): an impl written by a macro expansion, whose member returns
    /// `Self` (`#[derive(Clone)]`'s `fn clone(&self) -> Self` over `Named<'a>`), asked for first
    /// in a FRESH store over records. `Self` is `Named<'a>`, and the walk counts `Named`'s
    /// lifetimes from its crate's items record through the names, with no head of `Named`
    /// made. Oracle: the member's `regions.sig` is laid, `'a` (the impl's first lifetime) at
    /// `Self`'s one slot, as a hand-written impl of the same text lays it. Control (rule 23):
    /// with the names answering no count for `Named` (`Records::plant_no_lifetimes`) the
    /// column is refused by name as `Unlaid::Counts`, so the names are what counted it.
    #[test]
    fn an_expansion_written_impl_returning_self_lays_its_regions() {
        const DERIVED: &str = "pub trait Dup: Sized {
    fn dup(&self) -> Self;
}
pub struct Named<'a> {
    name: &'a u8,
}
macro_rules! dup_by_derive {
    ($t:ident) => {
        impl<'a> Dup for $t<'a> {
            fn dup(&self) -> Self {
                $t { name: self.name }
            }
        }
    };
}
dup_by_derive!(Named);
";
        const BY_HAND: &str = "pub trait Dup: Sized {
    fn dup(&self) -> Self;
}
pub struct Named<'a> {
    name: &'a u8,
}
impl<'a> Dup for Named<'a> {
    fn dup(&self) -> Self {
        Named { name: self.name }
    }
}
";
        // The one impl of the app crate, and its `dup`.
        let the_impl = |names: crate::front2::tables::head_tests::Src| -> (Want, ItemKey) {
            let mut found = None;
            NamesSource::each_item(names, 0, &mut |key, _| {
                if NamesSource::text_of(names, key).is_some_and(|t| t.impl_header.is_some()) {
                    assert!(found.replace(key).is_none(), "the fixture has one impl");
                }
            });
            let lib = found.unwrap_or_else(|| panic!("the fixture's impl: the expansion's items were not served"));
            (Want::MemberFn(lib, member_key_of(checker_of(lib), MemberKind::Fn, "dup")), member_key_of(checker_of(lib), MemberKind::Fn, "dup"))
        };
        let derived = sig_of(DERIVED, the_impl).unwrap_or_else(|e| panic!("ORACLE: the expansion-written `dup`'s regions: {e}"));
        let by_hand = sig_of(BY_HAND, the_impl).unwrap_or_else(|e| panic!("ORACLE: the hand-written `dup`'s regions: {e}"));
        // `&self`: the reference's own slot, then `Self`'s `'a`; the output: `Self`'s `'a`.
        assert!(derived.0.contains(&Region::Param(0)), "ORACLE: `Self`'s `'a` is not the impl's first lifetime: {:?}", derived.0);
        assert_eq!(derived, by_hand, "ORACLE: the expansion-written impl lays another column than the hand-written one");
        // CONTROL: the names answer no count for `Named`; a fresh store refuses the column.
        let (names, sized, frame) = world_of(DERIVED);
        names.plant_no_lifetimes(item(names, "Named"));
        let (w, key) = the_impl(names);
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        let ensured = store.ensure(names, &mut keys, w);
        assert!(store.regions.made(key).is_none(), "CONTROL: with `Named`'s count unanswered `dup`'s column was laid ({ensured:?})");
        // The refusal is the count's: the member's own walk (`Counts`), or the impl's header
        // walk (`Named<'a>` as its self type: `Counts` on the impl) leaving the member no
        // container (`NoContainer`).
        use crate::front2::head_record::Unlaid;
        let Want::MemberFn(lib, _) = w else { unreachable!("`the_impl` asks for a member fn") };
        let kind = store.region_gaps.get(&key).map(super::RegionGap::unlaid);
        let impl_kind = store.region_gaps.get(&checker_of(lib)).map(super::RegionGap::unlaid);
        assert!(
            kind == Some(Unlaid::Counts) || (kind == Some(Unlaid::NoContainer) && impl_kind == Some(Unlaid::Counts)),
            "CONTROL: the refusal is not the count's: `dup` {:?}, the impl {:?} ({ensured:?})",
            store.region_gaps.get(&key),
            store.region_gaps.get(&checker_of(lib)),
        );
        std::println!("dup: {derived:?} expansion-written and by hand; without the count: {kind:?}, the impl {impl_kind:?}");
    }

    /// std's `Mutex::lock` shape (the real two-crate fixture's `std_calls`, refused
    /// `LifetimeArgs` before the fix): `MutexGuard<'a, T: ?Sized + 'a>` declares one lifetime,
    /// written behind its own outer attribute (`#[rustc_assert_variance(covariant)] 'a`,
    /// library/std/src/sync/poison/mutex.rs:277), and `LockResult<T>` is an alias with one type
    /// parameter and none of its own; `fn lock(&self) -> LockResult<MutexGuard<'_, T>>` writes
    /// the guard's one lifetime as `'_`. Oracle: the items record counts the guard's 1 and the
    /// alias's 0 (blaze-zir `declared_lifetimes`: an attribute before a parameter kept
    /// the walk off the parameter's start, and counted 0), and `lock`'s regions are laid in a
    /// fresh store. Control (rule 23): the same method writing the guard with TWO lifetimes is
    /// refused `LifetimeArgs` by name, and the making store's detail names the path, the
    /// declared 1 and the written 2 (`RegionGap::say`, rule 19), so the comparison is the one
    /// the oracle passes.
    #[test]
    fn a_mutex_shaped_lock_lays_its_regions() {
        // `#![no_std]`: the prelude is core's, where the fixture's `Sized` lives (without it the
        // prelude is std's, absent from this world, and `?Sized` did not resolve).
        const MUTEX: &str = "#![no_std]
pub struct Mutex<T: ?Sized> {
    data: T,
}
pub struct MutexGuard<
    #[rustc_assert_variance(covariant)] 'a,
    #[rustc_assert_variance(invariant)] T: ?Sized + 'a,
> {
    lock: &'a Mutex<T>,
}
pub enum Res<T, E> {
    Good(T),
    Bad(E),
}
pub struct PoisonError<T> {
    data: T,
}
pub type LockResult<T> = Res<T, PoisonError<T>>;
impl<T: ?Sized> Mutex<T> {
    pub fn lock(&self) -> LockResult<MutexGuard<'_, T>> {
        loop {}
    }
}
";
        const WRITTEN: &str = "LockResult<MutexGuard<'_, T>>";
        const TWO: &str = "LockResult<MutexGuard<'_, '_, T>>";
        // The one impl's `lock`.
        let the_lock = |names: crate::front2::tables::head_tests::Src| -> (Want, ItemKey) {
            let mut found = None;
            NamesSource::each_item(names, 0, &mut |key, _| {
                if NamesSource::text_of(names, key).is_some_and(|t| t.impl_header.is_some()) {
                    assert!(found.replace(key).is_none(), "the fixture has one impl");
                }
            });
            let lib = found.unwrap_or_else(|| panic!("the fixture's impl"));
            let mk = member_key_of(checker_of(lib), MemberKind::Fn, "lock");
            (Want::MemberFn(lib, mk), mk)
        };
        let (names, _, _) = world_of(MUTEX);
        assert_eq!(NamesSource::declared_lifetimes(names, item(names, "MutexGuard")), Some(1), "ORACLE: the record counts `MutexGuard`'s attributed `'a`");
        assert_eq!(NamesSource::declared_lifetimes(names, item(names, "LockResult")), Some(0), "ORACLE: `LockResult<T>` declares no lifetime");
        let laid = sig_of(MUTEX, the_lock).unwrap_or_else(|e| panic!("ORACLE: `Mutex::lock`'s regions: {e}"));
        assert!(!laid.0.is_empty(), "ORACLE: `lock`'s signature holds `&self`'s and the guard's slots: {laid:?}");
        // CONTROL: the guard written with two lifetimes.
        let two = MUTEX.replace(WRITTEN, TWO);
        let two: &'static str = std::boxed::Box::leak(two.into_boxed_str());
        let (names, sized, frame) = world_of(two);
        let (w, key) = the_lock(names);
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        let ensured = store.ensure(names, &mut keys, w);
        assert!(store.regions.made(key).is_none(), "CONTROL: `MutexGuard<'_, '_, T>` was laid ({ensured:?})");
        let gap = store.region_gaps.get(&key).unwrap_or_else(|| panic!("CONTROL: no gap filed for `lock` ({ensured:?})"));
        assert_eq!(gap.unlaid(), crate::front2::head_record::Unlaid::LifetimeArgs, "CONTROL: not refused `LifetimeArgs`: {gap:?}");
        let text = store.fns.get(&key).map(|f| f.text).unwrap_or_else(|| panic!("CONTROL: `lock`'s head was not filed whole"));
        let mut said = String::new();
        gap.say(text, &mut said).unwrap_or_else(|e| panic!("say: {e}"));
        assert!(said.contains("MutexGuard<'_, '_, T>") && said.contains("declares 1") && said.contains("written with 2"), "CONTROL: the detail does not name the path and both counts: {said}");
        std::println!("lock: {laid:?}; written with two: {said}");
    }

    /// zerovec's header (tempo, 1,076 bodies): `impl<T: AsULE> AsRef<ZeroSlice<T>> for
    /// &[T::ULE]`, an elided header lifetime over a projection. Its lifetime part counts the
    /// self type in its own grain (one `Hidden` position for the projection) and the regions in
    /// the region counter's (`T::ULE` has no slot), so the two self lengths differ and both are
    /// right. Oracle: the impl's regions made fresh and the ones a store files from its record
    /// are `same`, and the record's head is filed. Control (rule 23): the old restore rule (the
    /// two self lengths equal) refuses this record, so it was the cause; and a planted
    /// disagreement on the group (a lifetime part declaring more than the regions count) files
    /// the head whole and refuses only its regions, by name (`UnreadWhy::Refused`).
    #[test]
    fn an_elided_header_over_a_projection_restores_its_regions() {
        use crate::front2::head_record::{self, Head, HeadAt};
        use blaze_typeck::region_facts::UnreadWhy;
        const ZEROVEC: &str = "pub trait AsULE {
    type ULE;
}
pub struct ZeroSlice<T> { t: T }
pub trait AsRef2<T> {}
impl<T: AsULE> AsRef2<ZeroSlice<T>> for &[T::ULE] {}
";
        let (names, sized, frame) = world_of(ZEROVEC);
        let mut lib = None;
        for w in cells(names).iter() {
            if let Want::Impl(k) = *w {
                lib = Some(k);
            }
        }
        let lib = crate::must_some(lib, "the impl's cell");
        let ck = checker_of(lib);
        let mut fresh = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        fresh.ensure(names, &mut keys, Want::Impl(lib)).unwrap_or_else(|e| panic!("ensure the impl: {e:?}"));
        crate::must_ok(fresh.make_lives(names, &keys, &[HeadAt::Impl(ck)]), "make impl regions");
        let made = fresh.regions.made(ck).unwrap_or_else(|| panic!("ORACLE: the impl's regions were not made fresh: {:?}", fresh.region_gaps.get(&ck)));
        let bytes = head_record::encode(head_record::from_store(&fresh, HeadAt::Impl(ck)).unwrap_or_else(|e| panic!("from the store: {e}")), fresh.tys.view(), a())
            .unwrap_or_else(|e| panic!("encode: {e}"));
        let open = |store: &Store<'_>| head_record::decode(&bytes, None, &store.tys, a()).unwrap_or_else(|e| panic!("decode: {e}"));
        // CONTROL: the old restore rule compared the two self lengths, and they differ here.
        {
            let probe = Store::new(sized, frame, a());
            let Head::Impl { life: Some(Ok(l)), regions: Some(r), .. } = open(&probe) else {
                panic!("ORACLE: the impl's record holds no lifetime part or no regions")
            };
            let (self_col, _) = crate::must_some(r.regions().impl_header.as_ref(), "the impl's header columns");
            assert_ne!(self_col.as_slice().len(), l.self_regions.len(), "CONTROL: the two self lengths agree, so the old rule was not the cause");
        }
        // ORACLE: restored, the head is filed and its regions are the fresh ones.
        let restored = Store::new(sized, frame, a());
        let opened = open(&restored);
        restored.file_heads(names, Want::Impl(lib), [(HeadAt::Impl(ck), opened)]).unwrap_or_else(|e| panic!("ORACLE: the impl's record failed its head: {e:?}"));
        assert!(restored.impls.contains_key(&ck), "ORACLE: the impl's head was not filed");
        let back = restored.regions.made(ck).unwrap_or_else(|| panic!("ORACLE: restored, the impl's regions: {}", restored.regions.unread(ck)));
        assert_eq!(back.regions().params.count(), made.regions().params.count(), "ORACLE: the impl's group made fresh and restored differ");
        // Across two stores the encodings are compared (`same` is within one table): the
        // restored store writes the fresh store's bytes (rule 26).
        let again = head_record::encode(head_record::from_store(&restored, HeadAt::Impl(ck)).unwrap_or_else(|e| panic!("from the restored store: {e}")), restored.tys.view(), a())
            .unwrap_or_else(|e| panic!("re-encode: {e}"));
        assert_eq!(&again[..], &bytes[..], "ORACLE: the impl's record restored and written again is other bytes (rule 26)");
        // CONTROL: a disagreement planted on the group files the head and refuses the regions.
        let planted = Store::new(sized, frame, a());
        let mut opened = open(&planted);
        if let Head::Impl { life: Some(Ok(l)), .. } = &mut opened {
            l.lifetimes += 4;
        }
        planted.file_heads(names, Want::Impl(lib), [(HeadAt::Impl(ck), opened)]).unwrap_or_else(|e| panic!("CONTROL: a regions disagreement failed the head: {e:?}"));
        assert!(planted.impls.contains_key(&ck), "CONTROL: the planted impl's head was not filed");
        let gap = crate::must_some(planted.region_gaps.get(&ck), "retained restore disagreement");
        assert!(matches!(gap, super::RegionGap::Restore(super::RegionsRefusal::Disagree { .. })));
        assert_eq!(gap.unlaid(), head_record::Unlaid::Disagree);
        assert_eq!(planted.regions.unlaid_of(ck), Some(gap.unlaid()));
        let why = planted.regions.unread(ck).why;
        assert!(matches!(why, UnreadWhy::Refused { .. }), "CONTROL: the planted disagreement was not refused by name: {why:?}");
    }

    #[test]
    fn member_failures_keep_their_cause_before_gap_publication() {
        use super::{AssocRegionsFailed, HeadError, Infrastructure, KeyClash, Range, RowsError, Why};
        use crate::front2::keys::KeyFailure;

        let (names, ..) = world_of(APP);
        let lib = item(names, "S");
        let at = Range::new(3, 7);
        let clash = KeyClash { key: checker_of(lib), cause: KeyFailure::Rows(RowsError::ReentrantInsert) };
        let storage = super::member_key_why(lib, clash.clone(), at);
        let lowering = HeadError::lowering(lib, &[at]).lowering_why();
        for error in [RowsError::Full { max: 37 }, RowsError::ReentrantInsert] {
            let why = Why::from(error);
            assert!(super::propagate_before_gap(&why));
            assert!(matches!(AssocRegionsFailed::Built(why).into_refusal(lib), Err(HeadError::Item(key, why))
                if key == lib && matches!(why.as_ref(), Why::Infrastructure(detail)
                    if matches!(detail.as_ref(), Infrastructure::Rows(got) if *got == error))));
        }
        if let Err(cause) = blaze_own::blaze_int::len32(usize::MAX) {
            let why = Why::from(cause);
            assert!(super::propagate_before_gap(&why));
            assert!(matches!(AssocRegionsFailed::Built(why).into_refusal(lib), Err(HeadError::Item(key, why))
                if key == lib && matches!(why.as_ref(), Why::Infrastructure(detail)
                    if matches!(detail.as_ref(), Infrastructure::Narrowed(got) if *got == cause))));
        }
        for why in [&storage, &lowering, &HeadError::NoText(lib).lowering_why()] {
            assert!(super::propagate_before_gap(why));
            assert!(crate::front2::consts::why_infra_head_error(why, lib).is_some());
        }
        for failed in [AssocRegionsFailed::Head(HeadError::lowering(lib, &[at])), AssocRegionsFailed::Built(HeadError::lowering(lib, &[at]).lowering_why())] {
            assert!(matches!(failed.into_refusal(lib), Err(HeadError::Item(key, why))
                if key == lib && matches!(why.as_ref(), Why::Infrastructure(detail)
                    if matches!(detail.as_ref(), Infrastructure::Lowering { item, atoms } if *item == lib && atoms.as_slice() == &[at]))));
        }
        assert!(AssocRegionsFailed::Built(Why::Program("invalid member".into(), at)).into_refusal(lib).is_ok());
        assert!(matches!(storage, Why::Infrastructure(detail)
            if matches!(detail.as_ref(), Infrastructure::KeyStorage { item, clash: got } if *item == lib && *got == clash)));
        assert!(matches!(lowering, Why::Infrastructure(detail)
            if matches!(detail.as_ref(), Infrastructure::Lowering { item, atoms } if *item == lib && atoms.as_slice() == &[at])));
        assert!(!super::propagate_before_gap(&Why::Program("invalid member".into(), at)));
    }

    #[test]
    fn container_storage_failures_preserve_the_row_error() {
        use super::{ContainerError, FilingCause, FilingFailure, HeadAt, HeadError, RegionsRefusal, RowsError};
        use crate::front2::keys::KeyFailure;

        let (names, sized, frame) = world_of(APP);
        let lib = item(names, "S");
        let key = checker_of(lib);
        let store = Store::new(sized, frame, a());
        for error in [RowsError::Full { max: 37 }, RowsError::ReentrantInsert] {
            let refusal = RegionsRefusal::Disagree { what: "container lifetime count" };
            let direct = ContainerError::Rows(error).fatal(&store, key);
            let public = direct.public(Want::Impl(lib), HeadAt::Impl(key));
            assert!(matches!(public, HeadError::Key(clash) if clash.key == key && clash.cause == KeyFailure::Rows(error)));
            let failure = FilingFailure::Detail(FilingCause::GapStorage { refusal, error });
            let public = failure.public(Want::Impl(lib), HeadAt::Impl(key));
            let recovered = crate::must_some(crate::front2::consts::head_infra_error(&public), "filing failure");
            let message = format!("{recovered}");
            assert!(message.contains(&format!("{refusal}")));
            assert!(message.contains(&format!("{error}")));
            assert!(store.region_gaps.get(&key).is_none());
        }
    }

    #[test]
    fn restored_region_failures_keep_the_original_cause() {
        use super::{ContainerError, RegionGap, RegionsRefusal, trait_columns};

        let (names, sized, frame) = world_of(APP);
        let key = checker_of(item(names, "S"));
        let store = Store::new(sized, frame, a());
        let refusal = RegionsRefusal::Unaligned { nth: 17 };
        let columns = || trait_columns(&store.trait_inherits, &store.trait_inherit_refusals, key);
        assert!(matches!(columns(), Ok(None)));
        crate::must_ok(store.trait_inherit_refusals.insert(key, refusal), "record inherited refusal");
        assert_eq!(columns().err(), Some(refusal));
        assert!(store.trait_inherits.get(&key).is_none());
        assert!(store.region_gaps.get(&key).is_none());

        if let Err(cause) = blaze_own::blaze_int::len32(usize::MAX) {
            let failure = ContainerError::LifetimeCount(cause).retain(&store, key);
            assert!(failure.is_err());
            assert!(matches!(store.region_gaps.get(&key), Some(RegionGap::LifetimeCount(got)) if *got == cause));
        }
    }

    #[test]
    fn invalid_filed_text_retains_the_failing_byte() {
        use super::{Head, HeadAt, OwnedVec};
        let (names, sized, frame) = world_of(APP);
        let key = item(names, "S");
        let store = Store::new(sized, frame, a());
        let why = OwnedVec::from_slice_in(&[b'a', 0xff], a());
        let failed = store.file_heads(names, Want::Head(key), [(HeadAt::Alias(key), Head::AliasRefused { key, why })]);
        let error = crate::must_some(failed.err(), "invalid UTF-8");
        let recovered = crate::must_some(crate::front2::consts::head_infra_error(&error), "filing failure");
        assert!(matches!(recovered, super::HeadError::Item(_, why)
            if matches!(why.as_ref(), super::Why::Infrastructure(detail)
                if matches!(detail.as_ref(), super::Infrastructure::Filing {
                    cause: super::FilingCause::Text { error, .. }, ..
                } if error.valid_up_to() == 1 && error.error_len() == Some(1)))));
    }

    #[test]
    fn lowering_evidence_belongs_to_each_failure() {
        use super::{HeadError, Range};
        use crate::front2::body::BodyError;
        use crate::front2::item_shown::head_error_shown;
        use crate::front2::tables::head_tests::{CORE, paired_world_with_core};

        let (solved, names, _) = paired_world_with_core(APP, CORE);
        assert!(NamesSource::head_lowerings(solved).is_none());
        let lib = item(names, "S");
        let atoms = [Range::new(2, 7)];
        let first = HeadError::lowering(lib, &atoms);
        let second = BodyError::Head { item: lib, error: HeadError::lowering(lib, &[]) };
        assert!(format!("{second}").contains("malformed lowering input"));
        assert!(head_error_shown(solved, &first).contains(&format!("{atoms:?}")));
        let recovered = crate::must_some(crate::front2::consts::body_infra_head_error(&second), "lowering failure");
        assert!(head_error_shown(names, &recovered).contains("malformed lowering input"));
    }

    const ELIDED_BOUNDS: &str = "pub trait Tr {}
pub fn o(x: &u8) -> impl Tr + '_ { loop {} }
pub fn n() -> impl Tr + '_ { loop {} }
pub fn w<T>(t: T) where T: '_ {}
pub fn d(x: &u8) -> &(dyn Tr + '_) { loop {} }
pub fn p<'a>(x: &u8) -> impl Tr + '_ { loop {} }
";

    /// `'_` in a return opaque's bound is the output rule's region (tempo tt_2d_pool.rs:736,
    /// `-> impl Iterator<Item = ..> + '_`): `o`'s opaque has `TypeOutlives(_, Param(0))`, `x`'s
    /// elided lifetime, and its regions are laid. CONTROL (the cause removed: no input lifetime
    /// for the rule to take): `n`'s head is made, its opaque's outlives clause is left out and
    /// its regions are refused by name, never the head's error. `'_` in a where clause (E0637)
    /// is the same soft refusal; `dyn Tr + '_` in a return type is elided by the output rule.
    #[test]
    fn an_elided_bound_takes_the_output_rule() {
        use blaze_typeck::PClause;
        let (names, sized, frame) = world_of(ELIDED_BOUNDS);
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        // A fn's return opaques are numbered from 0, from 1 in an `async fn` (opaque 0 is its
        // future): `fn_head`'s `first`. These fns are not async.
        let opaque_of = |name: &str| -> (ItemKey, ItemKey) {
            let k = checker_of(item(names, name));
            (k, crate::front2::keys::opaque_key(k, 0))
        };
        for name in ["o", "n", "w", "d", "p"] {
            store.ensure(names, &mut keys, Want::Fn(item(names, name))).unwrap_or_else(|e| panic!("ensure {name}: {e:?}"));
            let (fk, _) = opaque_of(name);
            assert!(store.fn_gaps.get(&fk).is_none(), "ORACLE: {name}'s head was refused: {:?}", store.fn_gaps.get(&fk));
        }
        let outlives = |k: ItemKey| -> Vec<Region> {
            let p = store.preds.get(&k).unwrap_or_else(|| panic!("the opaque's predicates"));
            p.clauses.iter().filter_map(|c| if let PClause::TypeOutlives { region, .. } = c { Some(*region) } else { None }).collect()
        };
        let (_, ok) = opaque_of("o");
        assert_eq!(outlives(ok), [Region::Param(0)], "ORACLE: `o`'s `+ '_` is not `x`'s lifetime");
        assert!(store.regions.made(ok).is_some(), "ORACLE: `o`'s opaque's regions: {}", store.regions.unread(ok));
        // CONTROL: no input lifetime, no region; the head stands and the regions say why.
        let (_, nk) = opaque_of("n");
        assert!(outlives(nk).is_empty(), "CONTROL: `n`'s `+ '_` was given a region");
        assert!(store.regions.made(nk).is_none(), "CONTROL: `n`'s opaque's regions were laid");
        let (wk, _) = opaque_of("w");
        assert!(store.regions.made(wk).is_none(), "CONTROL: `w`'s `T: '_` (E0637) was laid");
        // `p`'s opaque names one of its two lifetimes (the elided `Param(1)`, not `'a`): under
        // 2021 it captures that one alone (RFC 3498, "Rust 2021 and earlier"), a proper subset
        // now laid as the list it is (types.rs `Captures`), never `'a` with it. `'_` is still
        // `x`'s, and the clause is there (asked after the walk, it was dropped).
        let (_, pk) = opaque_of("p");
        assert_eq!(outlives(pk), [Region::Param(1)], "ORACLE: `p`'s `+ '_` lost `x`'s lifetime to its return type's own refusal");
        assert!(store.regions.made(pk).is_some(), "ORACLE: `p`'s opaque captures `x`'s lifetime alone and its regions are laid: {}", store.regions.unread(pk));
        assert_eq!(store.maps.opaque_lifetimes.get(&pk).copied(), Some(1), "ORACLE: `p`'s opaque captures one lifetime");
        let (psig, _) = sig_of(ELIDED_BOUNDS, free("p")).unwrap_or_else(|e| panic!("`p`'s regions: {e}"));
        assert!(!psig.contains(&Region::Param(0)), "CONTROL: `p`'s signature column holds `'a`, which nothing in it names or captures: {psig:?}");
        assert_eq!(psig.last().copied(), Some(Region::Param(1)), "ORACLE: `p`'s opaque slot is `x`'s lifetime: {psig:?}");
        // `-> &(dyn Tr + '_)`: the reference's and the object's lifetimes are both `x`'s.
        let (sig, _) = sig_of(ELIDED_BOUNDS, free("d")).unwrap_or_else(|e| panic!("`d`'s regions: {e}"));
        assert!(sig.len() >= 2 && sig.iter().all(|&r| r == Region::Param(0)), "ORACLE: `d`'s signature column: {sig:?}");
    }

    /// An impl header naming a raw identifier (`impl<T> Tr for r#return<T>`, and an inherent
    /// impl of it) is made: its path's segment is `return` (types.rs `path_texts_of`, as
    /// blaze-scope lower.rs `unraw` files the name). CONTROL: the raw text as a segment
    /// resolves to nothing, the path that "did not resolve" before.
    #[test]
    fn a_raw_identifier_in_an_impl_header_resolves() {
        use crate::resolve::{Ns, Paths};
        const RAW: &str = "pub trait Tr {}
pub struct r#return<T> { t: T }
impl<T> Tr for r#return<T> {}
impl<T> r#return<T> {
    pub fn get(&self) -> &T { &self.t }
}
";
        let (names, sized, frame) = world_of(RAW);
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        let mut impls = 0;
        for w in cells(names).iter() {
            if let Want::Impl(k) = *w {
                store.ensure(names, &mut keys, Want::Impl(k)).unwrap_or_else(|e| panic!("ORACLE: the impl over `r#return`: {e:?}"));
                assert!(store.impls.contains_key(&checker_of(k)), "ORACLE: the impl over `r#return` was not filed");
                impls += 1;
            }
        }
        assert_eq!(impls, 2, "ORACLE: the fixture's two impls");
        let root = crate::must_some(NamesSource::root_module(names, 0), "the app crate's root");
        let paths = Paths { names };
        assert!(paths.path(root, false, &["return"], Ns::Type).is_ok(), "ORACLE: `return` names the struct");
        assert!(paths.path(root, false, &["r#return"], Ns::Type).is_err(), "CONTROL: the raw text resolved; the test does not see the cause");
    }

    #[test]
    fn record_sorting_union_flatten_dedup_and_fallible_lowering() {
        use crate::front2::buckets;
        use crate::front2::types::{Bounds, Builder, Env, SelfTy};
        use crate::resolve::Paths;
        use blaze_zir::body::{Cfg, CfgAnswer, form as lf, head};
        use blaze_typeck::{IntTy, Name, PNode, RecordSchema, Shape, UintTy};

        struct NoCfg;
        impl Cfg for NoCfg {
            fn atom(&mut self, name: &str, _value: Option<&str>) -> CfgAnswer {
                panic!("unexpected cfg atom `{name}`")
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let exts = parser::Extensions::RECORDS.with(parser::Extensions::ERROR_UNIONS);

        const SRC: &str = "
pub struct A;
pub struct B;
";
        let (names, sized, frame) = world_of(SRC);
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        for name in ["A", "B"] {
            let lib = item(names, name);
            store.ensure(names, &mut keys, Want::Adt(lib)).unwrap_or_else(|e| panic!("ensure `{name}`: {e:?}"));
        }
        let root = crate::must_some(NamesSource::root_module(names, 0), "root module");
        let env = Env {
            module: root,
            params: &[],
            bounds: Bounds::Done(&[]),
            self_: SelfTy::None,
            self_assoc: &[],
            anon: &[],
            consts: &[],
            body: None,
        };

        let lower_param_ty = |store: &mut Store<'_>, sig_text: &str| -> blaze_typeck::PTy {
            let low = blaze_zir::body::lower_signature_with_extensions(sig_text, blaze_scope::Edition::E2024, exts, &mut NoCfg, alloc)
                .unwrap_or_else(|e| panic!("lower `{sig_text}`: {e:?}"));
            let v = low.view();
            assert!(v.diags.is_empty(), "diags for `{sig_text}`: {:?}", v.diags);
            let row = crate::must_ok(v.rows(v.list(head::PARAMS)), "params")[0];
            let p = crate::must_ok(lf::Param::decode(row), "param");
            let ty_id = crate::must_some(p.ty, "param type");
            let b = Builder { resolver: Paths { names }, heads: &store.maps, marks: None, owner: None, macro_owner: root, owner_key: None, expanded: None, expanded_marks: None };
            b.ty(&mut store.tys, &env, &v, ty_id).unwrap_or_else(|e| panic!("Builder::ty `{sig_text}`: {e:?}"))
        };

        // 1. `{ b: u8, a: i32 }` and `{ a: i32, b: u8 }` lower to identical `PNode::Record`.
        let rec_ba_ty = lower_param_ty(&mut store, "pub fn f(x: { b: u8, a: i32 });");
        let rec_ab_ty = lower_param_ty(&mut store, "pub fn f(x: { a: i32, b: u8 });");
        let rec_xy_ty = lower_param_ty(&mut store, "pub fn f(x: { x: i32, y: u8 });");
        let uni_ty = lower_param_ty(&mut store, "pub fn f(x: A | (B | A));");

        let tys = store.tys.view();
        assert_eq!(rec_ba_ty, rec_ab_ty, "`{{ b: u8, a: i32 }}` and `{{ a: i32, b: u8 }}` must lower to identical PTy");
        let expected_ab_schema = RecordSchema::of_sorted_names(&[Name::of("a"), Name::of("b")]);
        let PNode::Record(ab_schema, ab_fields) = crate::must_ok(tys.node(rec_ba_ty), "rec_ba node") else {
            panic!("expected PNode::Record, got {:?}", tys.node(rec_ba_ty));
        };
        assert_eq!(ab_schema, expected_ab_schema);
        let ab_list = crate::must_ok(tys.list(ab_fields), "ab fields");
        assert_eq!(ab_list.len(), 2);
        assert_eq!(crate::must_ok(tys.node(ab_list[0]), "a field"), PNode::Int(IntTy::I32));
        assert_eq!(crate::must_ok(tys.node(ab_list[1]), "b field"), PNode::Uint(UintTy::U8));
        assert_eq!(buckets::shape_of(tys, rec_ba_ty), Some(Shape::Record(expected_ab_schema.0, 2)));

        // 2. `{ x: i32, y: u8 }` and `{ a: i32, b: u8 }` lower to distinct `PNode::Record` (different RecordSchema).
        let PNode::Record(xy_schema, _) = crate::must_ok(tys.node(rec_xy_ty), "rec_xy node") else {
            panic!("expected PNode::Record for rec_xy");
        };
        assert_ne!(xy_schema, ab_schema, "distinct field names must yield distinct RecordSchema");
        assert_ne!(rec_xy_ty, rec_ba_ty, "`{{ x: i32, y: u8 }}` must be distinct from `{{ a: i32, b: u8 }}`");

        // 3. `A | (B | A)` flattens and deduplicates cleanly to `PNode::Union([A, B])`.
        let PNode::Union(uni_members) = crate::must_ok(tys.node(uni_ty), "uni node") else {
            panic!("expected PNode::Union, got {:?}", tys.node(uni_ty));
        };
        let members = crate::must_ok(tys.list(uni_members), "uni members");
        assert_eq!(members.len(), 2, "`A | (B | A)` must flatten and deduplicate to 2 members");
        let a_key = checker_of(item(names, "A"));
        let b_key = checker_of(item(names, "B"));
        assert!(matches!(tys.node(members[0]), Ok(PNode::Adt(k, _)) if k == a_key));
        assert!(matches!(tys.node(members[1]), Ok(PNode::Adt(k, _)) if k == b_key));
        assert_eq!(buckets::shape_of(tys, uni_ty), Some(Shape::Union(2)));
    }

    #[test]
    fn record_spread_canonical_schema_override_regions_and_error() {
        use blaze_id::{ContentId, CrateItemKey};
        use blaze_scope::graph::Sysroot;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_scope::task::Serial;
        use blaze_surface::Edition;
        use blaze_typeck::{IntTy, Name, PNode, RecordSchema, UintTy};
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        const SRC: &str = "#![blaze::records]
#![feature(no_core, lang_items)]
#![no_core]

#[lang = \"sized\"]
trait Sized {}

pub type Transform = { x: i32, y: i32, scale: i32 };
pub type Combat = { atk: u32, hp: u8 };
pub type Actor = { ..Transform, hp: u32 };
pub type FlatActor = { hp: u32, scale: i32, x: i32, y: i32 };
pub type Boss = { ..Actor, ..Combat, hp: u32, shield: u32 };
pub type FlatBoss = { atk: u32, hp: u32, scale: i32, shield: u32, x: i32, y: i32 };
pub type Bad = { ..u32, hp: u32 };
pub type WithRef<'a> = { name: &'a str, x: i32 };
pub type NamedActor<'a> = { ..WithRef<'a>, hp: u32 };
pub fn use_named<'a>(a: NamedActor<'a>) -> &'a str { a.name }
";
        struct SrcText(&'static str);
        impl<'a> SourceTexts<'a> for SrcText {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == "/app/lib.rs").then_some(self.0)
            }
        }
        let g = a();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let bump = frame.alloc(blaze_own::Erased::new(&frame)).bump();
        let crates = [CrateInput {
            name: "app",
            key: CrateItemKey(ContentId::of("record spread test", b"app")),
            edition: Edition::E2024,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: false, entry: false },
            root: "/app/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        }];
        let sysroot = Sysroot::default();
        let solved = crate::must_ok(resolve_crates(&crates, sysroot, &SrcText(SRC), &Serial, bump), "resolve_crates");
        let names = &solved;
        let find = |wanted: &str| -> LibKey {
            let mut found = None;
            NamesSource::each_item(names, 0, &mut |key, _| {
                if NamesSource::name_of(names, key) == Some(wanted) {
                    found = Some(key);
                }
            });
            found.unwrap_or_else(|| panic!("`{wanted}` in fixture"))
        };
        let sized = Some(find("Sized"));
        let mut store = Store::new(sized, &frame, g);
        let mut keys = Keys::new_in(a());

        for name in ["Actor", "FlatActor", "Boss", "FlatBoss", "NamedActor"] {
            let lib = find(name);
            store.ensure(names, &mut keys, Want::Head(lib)).unwrap_or_else(|e| panic!("ensure `{name}`: {e:?}"));
        }
        let use_named_key = find("use_named");
        store.ensure(names, &mut keys, Want::Fn(use_named_key)).unwrap_or_else(|e| panic!("ensure `use_named`: {e:?}"));

        let actor_ty = crate::must_some(store.maps.aliases.get(&find("Actor")).copied().flatten(), "Actor alias").1;
        let flat_actor_ty = crate::must_some(store.maps.aliases.get(&find("FlatActor")).copied().flatten(), "FlatActor alias").1;
        assert_eq!(actor_ty, flat_actor_ty, "`{{ ..Transform, hp: u32 }}` must equal `{{ hp: u32, scale: i32, x: i32, y: i32 }}`");

        let tys = store.tys.view();
        let PNode::Record(actor_schema, actor_fields) = crate::must_ok(tys.node(actor_ty), "actor node") else {
            panic!("expected PNode::Record for Actor");
        };
        let expected_actor_schema = RecordSchema::of_sorted_names(&[Name::of("hp"), Name::of("scale"), Name::of("x"), Name::of("y")]);
        assert_eq!(actor_schema, expected_actor_schema);
        let af = crate::must_ok(tys.list(actor_fields), "actor fields");
        assert_eq!(af.len(), 4);
        assert_eq!(crate::must_ok(tys.node(af[0]), "hp"), PNode::Uint(UintTy::U32));
        assert_eq!(crate::must_ok(tys.node(af[1]), "scale"), PNode::Int(IntTy::I32));
        assert_eq!(crate::must_ok(tys.node(af[2]), "x"), PNode::Int(IntTy::I32));
        assert_eq!(crate::must_ok(tys.node(af[3]), "y"), PNode::Int(IntTy::I32));

        // Multi-spread + field override (`hp: u32` overrides `Combat`'s `hp: u8` without duplicating `hp`).
        let boss_ty = crate::must_some(store.maps.aliases.get(&find("Boss")).copied().flatten(), "Boss alias").1;
        let flat_boss_ty = crate::must_some(store.maps.aliases.get(&find("FlatBoss")).copied().flatten(), "FlatBoss alias").1;
        assert_eq!(boss_ty, flat_boss_ty, "`Boss` must canonically equal `FlatBoss`");

        // Lifetime-bearing spread lays regions cleanly without region gaps.
        assert!(store.maps.alias_slots.get(&find("NamedActor")).is_some(), "NamedActor<'a> must lay alias region slots");
        assert!(store.region_gaps.get(&checker_of(use_named_key)).is_none(), "use_named must have no region gap");

        // Non-record spread `..u32` is rejected cleanly in `alias_gaps`.
        let bad_key = find("Bad");
        store.ensure(names, &mut keys, Want::Head(bad_key)).unwrap_or_else(|e| panic!("ensure `Bad`: {e:?}"));
        assert!(store.maps.aliases.get(&bad_key).copied().flatten().is_none(), "`Bad` must be refused");
        let gap = crate::must_some(store.maps.alias_gaps.get(&bad_key), "Bad alias gap");
        assert!(gap.text.contains("record type spread"), "unexpected gap message: {}", gap.text);
    }

    #[test]
    fn record_spread_defaults_and_nested_elision_end_to_end() {
        use crate::refusal::SourceFile;
        use crate::run::{NewFront, run};

        const NEW: NewFront<'static> = NewFront {
            package: "ladder",
            edition: "blaze-2026.11",
            shelf: None,
            overflow: blaze_build::OverflowChecks::Off,
        };
        const HEAD: &str = "#![blaze::records]
#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for u8 {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for bool {}
";

        let run_src = |body: &str| -> Result<u8, crate::guarded::Guarded<'static, blaze_own::cap::String>> {
            let alloc = blaze_own::testing::heap().alloc();
            let text = crate::guarded::format_scratch(alloc, format_args!("{HEAD}{body}"));
            let files = [SourceFile { path: "src/main.rs", text: text.0.as_str() }];
            run(&files, "src/main.rs", None, NEW, blaze_own::testing::heap().shared())
                .map_err(|e| crate::guarded::format_scratch(alloc, format_args!("{e}")))
        };

        // 1. Structural record spread with inherited, overridden, and multi-spread defaults,
        //    plus flat structural compatibility and width-subtyping to base record.
        let spread_ok = run_src("
type Transform = { x: i32 = 0, y: i32 = 0, scale: i32 = 1 };
type Combat = { atk: u32 = 10, hp: u32 = 50 };
type Actor = { ..Transform, hp: u32 = 100 };
type Boss = { ..Actor, ..Combat, hp: u32 = 200, shield: u32 = 15 };

fn take_flat(r: { hp: u32, scale: i32, x: i32, y: i32 }) -> i32 {
    if r.hp == 100 { r.x + r.y + r.scale + 100 } else { 0 }
}

fn take_transform(t: Transform) -> i32 {
    t.x + t.y + t.scale
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let a: Actor = { x: 10 };
    let b: Boss = { y: 5 };
    // take_flat(a) = 10 + 0 + 1 + 100 = 111
    // take_transform(b) = 0 + 5 + 1 = 6
    // Check the unsigned defaults independently of the signed score.
    if b.atk == 10 && b.shield == 15 && b.hp == 200 { take_flat(a) + take_transform(b) + 45 } else { 0 }
}
");
        assert_eq!(spread_ok.as_ref().copied().map_err(|msg| msg.0.as_str()), Ok(162));

        // 2. Re-declaring a field without a default clears the inherited default.
        let cleared_err = run_src("
type Transform = { x: i32 = 0, y: i32 = 0, scale: i32 = 1 };
type Actor = { ..Transform, hp: u32 = 100 };
type RequiredHp = { ..Actor, hp: u32, tag: u8 = 7 };

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let r: RequiredHp = { x: 1 };
    r.x
}
");
        assert!(cleared_err.is_err(), "omitting cleared-default field `hp` must fail typecheck");

        let cleared_ok = run_src("
type Transform = { x: i32 = 0, y: i32 = 0, scale: i32 = 1 };
type Actor = { ..Transform, hp: u32 = 100 };
type RequiredHp = { ..Actor, hp: u32, tag: u8 = 7 };

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let r: RequiredHp = { hp: 34 };
    if r.hp == 34 && r.tag == 7 { r.x + r.y + r.scale + 41 } else { 0 }
}
");
        assert_eq!(cleared_ok.as_ref().copied().map_err(|msg| msg.0.as_str()), Ok(42));

        // 3. Nested partial record default elision:
        //    `{ transform: { x: 10 } }`, `{ transform: { .. }, hp: 20 }`, `{ .. }`,
        //    `{ transform: { x: 10, ..base.transform }, ..base }`, `{ transform: { x: 7 }, ..base }`.
        let nested_ok = run_src("
type Transform = { x: i32 = 0, y: i32 = 0, scale: i32 = 1 };
type Entity = { transform: Transform = { x: 0, y: 0, scale: 1 }, hp: i32 = 100 };

fn score(e: Entity) -> i32 {
    e.transform.x + e.transform.y + e.transform.scale + e.hp
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let e1: Entity = { transform: { x: 10 } };
    let e2: Entity = { transform: { .. }, hp: 20 };
    let e3: Entity = { .. };
    let base: Entity = { transform: { x: 3, y: 4, scale: 2 }, hp: 10 };
    let e4: Entity = { transform: { x: 10, ..base.transform }, ..base };
    let e5: Entity = { transform: { x: 7 }, ..base };
    // score(e1) = 10 + 0 + 1 + 100 = 111
    // score(e2) = 0 + 0 + 1 + 20 = 21
    // score(e3) = 0 + 0 + 1 + 100 = 101
    // score(e4) = 10 + 4 + 2 + 10 = 26
    // score(e5) = 7 + 0 + 1 + 10 = 18
    // total - 200 = 277 - 200 = 77
    score(e1) + score(e2) + score(e3) + score(e4) + score(e5) - 200
}
");
        assert_eq!(nested_ok.as_ref().copied().map_err(|msg| msg.0.as_str()), Ok(77));
    }

    #[test]
    fn alias_const_eval_propagates_no_text_instead_of_caching_alias_gap() {
        use super::{HeadError, Why};
        use blaze_scope::graph::Sysroot;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};
        use crate::front2::source::{Load, LoadedExpansion, Log, Records as SourceRecords};
        use crate::front2::tables::head::HeadCells;

        const SRC: &str = "#![no_core]
#[lang = \"sized\"]
pub trait Sized {}

#[rustc_intrinsic]
pub const fn size_of<T>() -> usize;

macro_rules! gen_missing {
    () => {
        pub struct MissingTarget;
        pub const fn missing_const_fn() -> usize { 4 }
    };
}
gen_missing!();

pub struct WrapperWithMissingField {
    pub field: MissingTarget,
}

pub fn non_const_fn() -> usize { 4 }

pub type AliasDirectMissing = MissingTarget;
pub type AliasConstNoText = [u8; { missing_const_fn() + 1 }];
pub type AliasAdtLayoutNoText = [u8; { size_of::<WrapperWithMissingField>() }];
pub type AliasUserRefusal = [u8; { non_const_fn() + 1 }];
";

        struct Mem(&'static str);
        impl<'a> SourceTexts<'a> for Mem {
            fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
                (path == "/0/lib.rs").then_some(self.0)
            }
        }

        struct MissingExpansionsLoad<'n> {
            names: &'n [u8],
            items: &'n [u8],
        }

        impl<'n> Load<'n> for MissingExpansionsLoad<'n> {
            fn names(&self, krate: usize) -> Option<&'n [u8]> {
                (krate == 0).then_some(self.names)
            }
            fn items(&self, krate: usize) -> Option<&'n [u8]> {
                (krate == 0).then_some(self.items)
            }
            fn file(&self, krate: usize, _path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'n str> {
                (krate == 0).then_some(SRC)
            }
            fn expansion(&self, _krate: usize, _call: LibKey) -> Option<LoadedExpansion<'n>> {
                // Simulates an unserved macro expansion record (`OldForm` / `Missing` in CAS).
                None
            }
        }

        let bump = blaze_own::testing::bump();
        let g = blaze_own::testing::heap().alloc();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::Tag::Other), "frame");
        let crate_key = blaze_id::CrateItemKey(blaze_ids::ContentId::of("blaze-ladder alias no-text test", b"app"));
        let input = CrateInput {
            name: "app",
            key: crate_key,
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/0/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[("target_pointer_width", Some("64")), ("target_arch", Some("aarch64"))],
            script: None,
        };
        let solved = resolve_crates(&[input], Sysroot::default(), &Mem(SRC), &blaze_scope::task::Serial, bump)
            .unwrap_or_else(|e| panic!("resolve fixture: {e:?}"));
        let c = &solved.crates()[0];
        let names_bytes = blaze_scope::resolve::aligned(&crate::must_ok(blaze_scope::names_record::encode(blaze_own::Arena::of(bump), c), "names record"), bump);
        let items_bytes = blaze_scope::resolve::aligned(&crate::must_ok(blaze_scope::items_record::encode(c, g), "items record"), bump);
        let load: &MissingExpansionsLoad<'_> = frame.alloc(MissingExpansionsLoad { names: names_bytes, items: items_bytes });
        let crate_keys: &[blaze_id::CrateItemKey] = frame.alloc_slice_copy(&[crate_key]);
        let crate_names: &[&str] = frame.alloc_slice_copy(&["app"]);
        let log: &Log<'_> = frame.alloc(Log::new(crate_names, g));
        let names: &SourceRecords<'_> = frame.alloc(SourceRecords::new(crate_keys, load, log, &frame, g));

        let find = |wanted: &str| -> LibKey {
            let mut found = None;
            solved.each_item(0, &mut |key, _| {
                if solved.name_of(key) == Some(wanted) {
                    found = Some(key);
                }
            });
            found.unwrap_or_else(|| panic!("`{wanted}` in fixture"))
        };

        let sized = Some(find("Sized"));
        let missing_target = find("MissingTarget");
        let missing_const_fn = find("missing_const_fn");
        let alias_direct = find("AliasDirectMissing");
        let alias_const_no_text = find("AliasConstNoText");
        let alias_adt_layout_no_text = find("AliasAdtLayoutNoText");
        let alias_user_refusal = find("AliasUserRefusal");

        // 1. Direct missing expansion text inside `Store::alias` (`type AliasDirectMissing = MissingTarget;`):
        //    `Store::step` propagates `Err(HeadError::NoText)` instead of recording a cached `AliasGap`.
        let mut store = Store::new(sized, &frame, g);
        let mut keys = Keys::new();
        match store.ensure(names, &mut keys, Want::Head(alias_direct)) {
            Err(HeadError::NoText(k)) => assert_eq!(k, missing_target),
            other => panic!("direct NoText in alias must propagate HeadError::NoText, got {other:?}"),
        }
        assert!(!store.maps.alias_gaps.contains_key(&alias_direct), "NoText must not record AliasGap");
        assert!(!store.maps.aliases.contains_key(&alias_direct), "NoText must not record aliases entry");

        // 2. Infrastructure `HeadError::NoText` during const evaluation of a type alias's anonymous
        //    const expression must NOT be swallowed into `anon_failed` or persisted as an `AliasGap`.
        let index = crate::must_ok(crate::front2::index::Index::from_source(names, &[0]), "index");
        let prepared = blaze_scope::body_macros::Prepares::new_in(bump);
        let mut store = Store::new(sized, &frame, g);
        let mut keys = Keys::new();
        let need_c = match store.ensure(names, &mut keys, Want::Head(alias_const_no_text)) {
            Err(HeadError::Item(k, why)) if k == alias_const_no_text => {
                let Why::NeedConst(c, _) = *why else { panic!("expected NeedConst") };
                c
            }
            other => panic!("expected NeedConst for AliasConstNoText, got {other:?}"),
        };
        {
            let mut consts = crate::front2::consts::Consts::default();
            let mut buckets = Some(crate::front2::buckets::Buckets::for_source_in(names, &index, g));
            let mut r = crate::front2::check::Records {
                names,
                keys: &mut keys,
                index: &index,
                store: &mut store,
                buckets: &mut buckets,
                order: crate::front2::check::BuildOrder::AsAsked,
                consts: Some((&mut consts, &prepared)),
            };
            let err = crate::must_err(crate::front2::check::eval_len(&mut r, need_c), "eval_len must propagate NoText instead of Ok(())");
            assert!(
                matches!(err.infra_head_error(), Some(HeadError::NoText(k)) if k == missing_const_fn),
                "eval_len error must carry infra HeadError::NoText({missing_const_fn:?}), got {err:?}"
            );
        }
        assert!(store.maps.anon_failed.is_empty(), "NoText must never be filed in anon_failed");
        assert!(!store.maps.alias_gaps.contains_key(&alias_const_no_text), "NoText must never record AliasGap");

        // Also verify `SeededHeads::cell` (`freeze_seeded`) refuses with `FreezeFailure::Head(HeadError::NoText)`
        // and never produces a poisoned `BZFZ` record containing `AliasGap`.
        let mut consts_src = crate::front2::tables::head::StoreConsts { names, index: &index, prepared: &prepared };
        let mut seeded = crate::front2::tables::head::SeededHeads::new(crate::front2::tables::head::SeededHeadsOpts {
            names,
            sized,
            pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP,
            known: None,
            owners: None,
            consts: Some(&mut consts_src),
            frame: &frame,
            scratch: g,
            alloc: g,
        });
        let err = match seeded.cell(Want::Head(alias_const_no_text)) {
            Ok(_) => panic!("freeze_seeded must NOT freeze a poisoned AliasGap BZFZ on HeadError::NoText"),
            Err(err) => err,
        };
        let own_err = match err.failure() {
            Some(crate::front2::tables::head::FreezeFailure::Again { failed, .. }) => {
                match seeded.failure(*failed).map(|(f, _)| f) {
                    Some(crate::front2::tables::head::CellFailure::Own(inner)) => inner,
                    other => panic!("expected CellFailure::Own for {failed:?}, got {other:?}"),
                }
            }
            Some(_) | None => &err,
        };
        match own_err.failure() {
            Some(crate::front2::tables::head::FreezeFailure::Head { error: HeadError::NoText(k), .. }) => {
                assert_eq!(*k, missing_const_fn);
            }
            other => panic!("expected FreezeFailure::Head(HeadError::NoText), got {other:?}"),
        }

        // 2b. Wrapped `HeadError::Item(_, Why::Resolve(ResolveError::NoText { .. }, _))` during
        //     `adt_row` layout evaluation (`size_of::<WrapperWithMissingField>()`) inside a type
        //     alias's anonymous const expression must also propagate `HeadError::NoText` instead
        //     of being stringified into `ConstFail::AdtRow` and cached as an `AliasGap`.
        let mut store = Store::new(sized, &frame, g);
        let mut keys = Keys::new();
        let adt_need = match store.ensure(names, &mut keys, Want::Head(alias_adt_layout_no_text)) {
            Err(HeadError::Item(k, why)) if k == alias_adt_layout_no_text => {
                let Why::NeedConst(c, _) = *why else { panic!("expected NeedConst") };
                c
            }
            other => panic!("expected NeedConst for AliasAdtLayoutNoText, got {other:?}"),
        };
        {
            let mut consts = crate::front2::consts::Consts::default();
            let mut buckets = Some(crate::front2::buckets::Buckets::for_source_in(names, &index, g));
            let mut r = crate::front2::check::Records {
                names,
                keys: &mut keys,
                index: &index,
                store: &mut store,
                buckets: &mut buckets,
                order: crate::front2::check::BuildOrder::AsAsked,
                consts: Some((&mut consts, &prepared)),
            };
            let err = crate::must_err(crate::front2::check::eval_len(&mut r, adt_need), "eval_len must propagate wrapped NoText from adt_row");
            assert!(
                matches!(err.infra_head_error(), Some(HeadError::NoText(k)) if k == missing_target),
                "adt_row wrapped NoText must carry infra HeadError::NoText({missing_target:?}), got {err:?}"
            );
        }
        assert!(store.maps.anon_failed.is_empty(), "wrapped adt_row NoText must never be filed in anon_failed");
        assert!(!store.maps.alias_gaps.contains_key(&alias_adt_layout_no_text), "wrapped adt_row NoText must never record AliasGap");

        let mut consts_src = crate::front2::tables::head::StoreConsts { names, index: &index, prepared: &prepared };
        let mut seeded = crate::front2::tables::head::SeededHeads::new(crate::front2::tables::head::SeededHeadsOpts {
            names,
            sized,
            pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP,
            known: None,
            owners: None,
            consts: Some(&mut consts_src),
            frame: &frame,
            scratch: g,
            alloc: g,
        });
        let err = match seeded.cell(Want::Head(alias_adt_layout_no_text)) {
            Ok(_) => panic!("freeze_seeded must NOT freeze a poisoned AliasGap BZFZ on wrapped adt_row NoText"),
            Err(err) => err,
        };
        let own_err = match err.failure() {
            Some(crate::front2::tables::head::FreezeFailure::Again { failed, .. }) => {
                match seeded.failure(*failed).map(|(f, _)| f) {
                    Some(crate::front2::tables::head::CellFailure::Own(inner)) => inner,
                    other => panic!("expected CellFailure::Own for {failed:?}, got {other:?}"),
                }
            }
            Some(_) | None => &err,
        };
        match own_err.failure() {
            Some(crate::front2::tables::head::FreezeFailure::Head { error: HeadError::NoText(k), .. }) => {
                assert_eq!(*k, missing_target);
            }
            other => panic!("expected FreezeFailure::Head(HeadError::NoText({missing_target:?})), got {other:?}"),
        }

        // 3. Positive control: a genuine user const-eval refusal (calling a non-`const fn`) STILL
        //    records `AliasGap` and freezes cleanly as a refused alias.
        let mut store = Store::new(sized, &frame, g);
        let mut keys = Keys::new();
        let user_need = match store.ensure(names, &mut keys, Want::Head(alias_user_refusal)) {
            Err(HeadError::Item(k, why)) if k == alias_user_refusal => {
                let Why::NeedConst(c, _) = *why else { panic!("expected NeedConst") };
                c
            }
            other => panic!("expected NeedConst for AliasUserRefusal, got {other:?}"),
        };
        {
            let mut consts = crate::front2::consts::Consts::default();
            let mut buckets = Some(crate::front2::buckets::Buckets::for_source_in(names, &index, g));
            let mut r = crate::front2::check::Records {
                names,
                keys: &mut keys,
                index: &index,
                store: &mut store,
                buckets: &mut buckets,
                order: crate::front2::check::BuildOrder::AsAsked,
                consts: Some((&mut consts, &prepared)),
            };
            crate::must_ok(crate::front2::check::eval_len(&mut r, user_need), "genuine user const refusal files into anon_failed and returns Ok");
        }
        assert!(store.maps.anon_failed.contains_key(&user_need), "user const refusal must be recorded in anon_failed");
        crate::must_ok(store.ensure(names, &mut keys, Want::Head(alias_user_refusal)), "user const refusal must settle into AliasGap");
        assert!(store.maps.aliases.get(&alias_user_refusal).copied().flatten().is_none());
        let gap = crate::must_some(store.maps.alias_gaps.get(&alias_user_refusal), "user const refusal must record AliasGap");
        assert!(gap.text.contains("non_const_fn"), "AliasGap should explain the user const refusal: {}", gap.text);

        let mut consts_src = crate::front2::tables::head::StoreConsts { names, index: &index, prepared: &prepared };
        let mut seeded = crate::front2::tables::head::SeededHeads::new(crate::front2::tables::head::SeededHeadsOpts {
            names,
            sized,
            pointers: crate::front2::receiver::Pointers::NOT_LOOKED_UP,
            known: None,
            owners: None,
            consts: Some(&mut consts_src),
            frame: &frame,
            scratch: g,
            alloc: g,
        });
        assert!(seeded.cell(Want::Head(alias_user_refusal)).is_ok(), "genuine user const refusal must still freeze as AliasGap");
    }

    /// Regression test for `serde_derive` / `syn::derive::data_struct` (`MarkMiss::NotInText`):
    /// a file-written `fn` whose return type mixes a directly-written path (`WhereClause`) with a
    /// type macro (`Token![;]`) expanding via `$crate::...` must keep `Builder::marks` as the
    /// enclosing item's marks (`None` for file-written items, outer marks for macro-written items)
    /// while still resolving `$crate`-hygienic paths/consts inside the expansion via `ExpandedOwner`.
    #[test]
    fn fn_return_type_with_macro_keeps_outer_path_marks_and_expansion_marks() {
        use blaze_id::{ContentId, CrateItemKey};
        use blaze_scope::graph::Sysroot;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_scope::task::Serial;
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        const SRC: &str = "#![feature(no_core, lang_items)]
#![no_core]

#[lang = \"sized\"]
trait Sized {}

pub mod token {
    pub struct Semi;
}

pub struct WhereClause;
pub struct Fields;
pub enum Opt<T> { Some(T), None }
pub enum Res<T, E> { Ok(T), Err(E) }
pub struct Err;

#[macro_export]
macro_rules! Token {
    [;] => { $crate::token::Semi };
}

pub fn data_struct() -> Res<(Opt<WhereClause>, Fields, Opt<Token![;]>), Err> {
    loop {}
}

macro_rules! define_fn {
    () => {
        pub fn macro_written_fn() -> Res<(Opt<WhereClause>, Opt<Token![;]>), Err> {
            loop {}
        }
    };
}
define_fn!();
";
        struct SrcText(&'static str);
        impl<'a> SourceTexts<'a> for SrcText {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == "/app/lib.rs").then_some(self.0)
            }
        }
        let g = a();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let bump = frame.alloc(blaze_own::Erased::new(&frame)).bump();
        let crates = [CrateInput {
            name: "app",
            key: CrateItemKey(ContentId::of("fn return macro marks test", b"app")),
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/app/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        }];
        let solved = crate::must_ok(resolve_crates(&crates, Sysroot::default(), &SrcText(SRC), &Serial, bump), "resolve_crates");
        let names = &solved;
        let find = |wanted: &str| -> LibKey {
            let mut found = None;
            NamesSource::each_item(names, 0, &mut |key, _| {
                if NamesSource::name_of(names, key) == Some(wanted) {
                    found = Some(key);
                }
            });
            found.unwrap_or_else(|| panic!("`{wanted}` in fixture"))
        };
        let sized = Some(find("Sized"));
        let mut store = Store::new(sized, &frame, g);
        let mut keys = Keys::new();

        // Both the file-written fn and the macro-written fn with mixed outer path + type macro
        // must lower cleanly without `MarkMiss::NotInText`.
        let data_struct_key = find("data_struct");
        store.ensure(names, &mut keys, Want::Fn(data_struct_key))
            .unwrap_or_else(|e| panic!("ensure `data_struct` failed: {e:?}"));
        let macro_fn_key = find("macro_written_fn");
        store.ensure(names, &mut keys, Want::Fn(macro_fn_key))
            .unwrap_or_else(|e| panic!("ensure `macro_written_fn` failed: {e:?}"));
    }

    #[test]
    fn immovable_self_ref_and_out_ref_end_to_end() {
        use crate::refusal::SourceFile;
        use crate::run::{NewFront, run};

        const NEW: NewFront<'static> = NewFront {
            package: "ladder",
            edition: "blaze-2026.11",
            shelf: None,
            overflow: blaze_build::OverflowChecks::Off,
        };
        const HEAD: &str = "#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

impl Copy for u8 {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for usize {}
impl Copy for bool {}
impl<T> Copy for *const T {}
impl<T> Copy for *mut T {}
";

        let run_src = |body: &str| -> Result<u8, crate::guarded::Guarded<'static, blaze_own::cap::String>> {
            let alloc = blaze_own::testing::heap().alloc();
            let text = crate::guarded::format_scratch(alloc, format_args!("{HEAD}{body}"));
            let files = [SourceFile { path: "src/main.rs", text: text.0.as_str() }];
            run(&files, "src/main.rs", None, NEW, blaze_own::testing::heap().shared())
                .map_err(|e| crate::guarded::format_scratch(alloc, format_args!("{e}")))
        };

        // 1. Constructing `#[blaze::immovable]` via `let x = ...` and via `&out x` (wiring a real
        //    self-pointer to `buf` at `x`'s permanent home slot), borrowing `&x` / `&mut x`, and
        //    destructuring into movable fields MUST compile, typecheck, borrowcheck, and run cleanly!
        let ok = run_src("
#[blaze::immovable]
struct Doc {
    buf: i32,
    ptr: *const i32,
}

fn init_doc(dst: &out Doc, v: i32) {
    *dst = Doc { buf: v, ptr: &raw const v };
    let p: *const i32 = &raw const (*dst).buf;
    (*dst).ptr = p;
}

fn read_doc(d: &Doc) -> i32 {
    let same = d.ptr == &raw const d.buf;
    if same { d.buf } else { 0 }
}

fn bump_doc(d: &mut Doc, delta: i32) {
    d.buf = d.buf + delta;
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let initial = 10;
    let mut a = Doc { buf: initial, ptr: &raw const initial };
    a.ptr = &raw const a.buf;
    bump_doc(&mut a, 5);
    let r1 = read_doc(&a);

    let mut b: Doc;
    init_doc(&out b, 20);
    bump_doc(&mut b, 7);
    let r2 = read_doc(&b);

    let Doc { buf, ptr: _ } = a;
    r1 + r2 + buf
}
");
        // r1 = 15, r2 = 27, buf = 15 => 57
        assert_eq!(ok.as_ref().copied().map_err(|msg| msg.0.as_str()), Ok(57), "immovable `&out` self-ref init + `&`/`&mut` borrow + destructure must run cleanly");

        // 2a. Moving an initialized `#[blaze::immovable]` local via `let y = x;` MUST FAIL.
        let err_let = run_src("
#[blaze::immovable]
struct Doc { val: i32 }

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let x = Doc { val: 1 };
    let y = x;
    y.val
}
");
        let err_let_msg = crate::must_err(err_let, "`let y = x` on immovable must fail");
        let err_let_msg = err_let_msg.0.as_str();
        assert!(
            err_let_msg.contains("cannot move an `#[blaze::immovable]` value after initialization"),
            "unexpected error for `let y = x`: {err_let_msg}"
        );

        // 2b. Passing `#[blaze::immovable]` by value `consume(x)` MUST FAIL.
        let err_call = run_src("
#[blaze::immovable]
struct Doc { val: i32 }

fn consume(d: Doc) -> i32 { d.val }

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let x = Doc { val: 2 };
    consume(x)
}
");
        let err_call_msg = crate::must_err(err_call, "`consume(x)` on immovable must fail");
        let err_call_msg = err_call_msg.0.as_str();
        assert!(
            err_call_msg.contains("cannot move an `#[blaze::immovable]` value after initialization"),
            "unexpected error for `consume(x)`: {err_call_msg}"
        );

        // 2c. Returning an initialized `#[blaze::immovable]` local `return x;` MUST FAIL.
        let err_ret = run_src("
#[blaze::immovable]
struct Doc { val: i32 }

fn bad_make() -> Doc {
    let x = Doc { val: 3 };
    return x;
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let d = bad_make();
    d.val
}
");
        let err_ret_msg = crate::must_err(err_ret, "`return x` on immovable must fail");
        let err_ret_msg = err_ret_msg.0.as_str();
        assert!(
            err_ret_msg.contains("cannot move an `#[blaze::immovable]` value after initialization"),
            "unexpected error for `return x`: {err_ret_msg}"
        );

        // 3. Auto-propagation: wrapping `Doc` inside `Outer` makes `Outer` immovable too!
        let err_outer = run_src("
#[blaze::immovable]
struct Doc { val: i32 }

struct Outer { inner: Doc, tag: i32 }

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let o = Outer { inner: Doc { val: 4 }, tag: 9 };
    let o2 = o;
    o2.inner.val + o2.tag
}
");
        let err_outer_msg = crate::must_err(err_outer, "moving wrapper struct containing immovable field must fail");
        let err_outer_msg = err_outer_msg.0.as_str();
        assert!(
            err_outer_msg.contains("cannot move an `#[blaze::immovable]` value after initialization"),
            "unexpected error for moving `Outer`: {err_outer_msg}"
        );

        // 4. `#[blaze::immovable]` + `impl Copy` MUST be rejected!
        let err_copy = run_src("
#[blaze::immovable]
struct BadCopy { val: i32 }

impl Copy for BadCopy {}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let x = BadCopy { val: 1 };
    x.val
}
");
        let err_copy_msg = crate::must_err(err_copy, "`Copy` on `#[blaze::immovable]` must be rejected");
        let err_copy_msg = err_copy_msg.0.as_str();
        assert!(
            err_copy_msg.contains("immovable"),
            "unexpected error for `Copy` on immovable: {err_copy_msg}"
        );

        // 5. `mem::swap(&mut a, &mut b)` on `#[blaze::immovable]` MUST be rejected!
        let err_swap = run_src("
mod mem {
    pub fn swap<T>(_a: &mut T, _b: &mut T) {}
}

#[blaze::immovable]
struct Doc { val: i32 }

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut a = Doc { val: 1 };
    let mut b = Doc { val: 2 };
    mem::swap(&mut a, &mut b);
    a.val
}
");
        let err_swap_msg = crate::must_err(err_swap, "`mem::swap` on immovable `&mut` must fail");
        let err_swap_msg = err_swap_msg.0.as_str();
        assert!(
            err_swap_msg.contains("cannot move an `#[blaze::immovable]` value after initialization"),
            "unexpected error for `mem::swap`: {err_swap_msg}"
        );
    }

    /// Rule 54 + Rule 23 proof: `store.trait_defs` is an encapsulated [`PartialTraitDefCache`]
    /// whose [`PartialTraitDefCache::probe`] returns [`CacheHit::Unknown`] when a trait's
    /// `Want::Members` has not been loaded yet, while the single canonical total helper
    /// [`super::is_trait_container`] (and [`crate::front2::own_trait::of_member`]) consults
    /// `NamesSource` so unloaded traits are recognized cleanly and non-trait containers return
    /// `false`.
    #[test]
    fn partial_trait_def_cache_and_is_trait_container_handle_unloaded_traits() {
        const SRC: &str = "
pub trait UnloadedTrait {
    const N: u32 = 1;
    fn m(&self) -> u32 { Self::N }
}
pub struct Holder;
impl UnloadedTrait for Holder {}
impl Holder {
    pub fn inherent(&self) -> u32 { 0 }
}
";
        let (names, sized, frame) = world_of(SRC);
        let trait_lib = item(names, "UnloadedTrait");
        let struct_lib = item(names, "Holder");
        let trait_ck = checker_of(trait_lib);
        let struct_ck = checker_of(struct_lib);
        let mut impl_ck = None;
        NamesSource::each_item(names, 0, &mut |key, _| {
            if NamesSource::kind_of_item(names, key) == Some(blaze_surface::ItemKind::Impl) {
                impl_ck = Some(checker_of(key));
            }
        });
        let impl_ck = crate::must_some(impl_ck, "impl item in fixture");

        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());

        // 1. Before any `Want::Members` loads `trait_defs`, probing returns `CacheHit::Unknown`
        //    (NOT a misleading `bool`!) — yet canonical `is_trait_container` and
        //    `own_trait::of_member` both recognize the unloaded trait cleanly via `NamesSource`.
        assert!(matches!(store.trait_defs.probe(trait_ck), super::CacheHit::Unknown));
        assert!(
            super::is_trait_container(names, &keys, &store, trait_ck),
            "canonical is_trait_container MUST recognize an unloaded trait via NamesSource"
        );
        assert_eq!(
            crate::front2::own_trait::of_member(names, &keys, &store, Some(trait_ck)),
            Ok(Some(trait_ck)),
            "own_trait::of_member MUST recognize an unloaded trait container cleanly"
        );
        assert!(
            !super::is_trait_container(names, &keys, &store, struct_ck),
            "struct must not be classified as a trait container"
        );
        assert!(
            !super::is_trait_container(names, &keys, &store, impl_ck),
            "impl block must not be classified as a trait container"
        );

        // 2. After loading `Want::Members`, `probe` transitions to `CacheHit::Loaded(_)` and
        //    `is_trait_container` remains `true`.
        crate::must_ok(store.ensure(names, &mut keys, Want::Members(trait_lib)), "ensure trait members");
        assert!(matches!(store.trait_defs.probe(trait_ck), super::CacheHit::Loaded(_)));
        assert!(super::is_trait_container(names, &keys, &store, trait_ck));
    }
}
