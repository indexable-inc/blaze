//! The bucket index of the items record (end-state.md D157; the bullet
//! "An impl bucket is a fact, not a task"): the crate's impls
//! filed by RESOLVED (trait or "inherent", the self type's head), so "which impls of this crate
//! can answer `T: Trait`" is one binary search over the record's bytes, and a reader that asks
//! one bucket reads no other impl's row and opens no text.
//!
//! Before this section a reader filed EVERY impl of a crate it asked anything (each impl row's
//! trait path resolved in the reader, and the header's text read where the row could not say):
//! one question cost in proportion to the crate. Here the resolving is done ONCE, when the
//! record is written, by the names the writer is given ([`HeadNames`]).
//!
//! WHAT IS FILED. An impl whose header the writer resolves is one row of the bucket table
//! under its [`BucketKey`]: the kind (inherent, trait impl, negative trait impl), the trait's
//! key, and the self type's [`Head`] (a nominal or builtin type by its key; a reference, a
//! pointer, a slice, an array, a tuple of n, `!`; or [`Head::Any`] for a self type with no
//! constructor read here: a parameter of the impl, `impl<T> Tr for T`, and a path that names
//! no type). An impl the writer does NOT resolve is never dropped: it is a row of the crate's
//! UNFILED list with why ([`NotFiled`]), and a reader takes the whole list as candidates of
//! every question it asks the crate.
//!
//! WHAT RESOLVES AN IMPL. The trait's path and the self type's head path, each read by tokens
//! ([`crate::task::parse_path`]) and walked through the names the writer holds
//! ([`crate::names::path`], the walk every later stage uses). [`super::encode`] holds only the
//! crate's own names ([`OwnNames`]): a path that leaves the crate (a prelude name, `fmt::Debug`
//! of another crate) is [`NotFiled::TraitNotRead`] or [`NotFiled::SelfNotRead`], never guessed
//! (the walk stops with `Why::NotRead` at the first scope not held, so it answers as the whole
//! graph's names would or not at all). One case is decided without the prelude: a one-segment
//! self path naming a builtin type, where the walk's only layer not held is the standard
//! prelude ([`crate::names::Unheld::Prelude`]), is that builtin, since the prelude binds no type
//! of such a name; so `impl Rem<BigUint> for u64` outside core is filed under `u64` as core's
//! own `impl Rem for u64` is. [`super::encode_with`] takes the names of the whole
//! graph (`Names`), where every path is walked to its end.
//!
//! THE FORM. Additive: after everything the record held before (no existing field or row
//! changes; [`append`] writes after the last byte, 16-aligned). Header fields
//! [`F_BUCKETS_COUNT`]/[`F_BUCKETS_AT`]: the bucket table, 80-byte rows sorted by their first
//! 72 bytes: the bucket key 68 (kind u8; trait key 32, zero for inherent; head code u8; arity
//! u16 big-endian; head key 32, zero unless the head is a named type), then the impl's row in
//! the impl table u32; 8 zero bytes. Header fields [`F_UNFILED_COUNT`]/[`F_UNFILED_AT`]: the
//! unfiled list, 8-byte rows sorted by impl row: impl row u32, why u8, 3 zero bytes. Both are
//! a function of the impl table and the names: any worker writes equal bytes.

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::blaze_int::idx;
use blaze_own::Alloc;
use blaze_own::cap::{Soa, Vec};
use crate::guarded::{GuardedVec, guard};
use blaze_surface::{CrateRootBuilder, DefKind, ItemKind, Namespace, PathKind, RecordBytes, ScopeBuilder};

use super::cols::{BucketCol, OptId, OptInt, encode_opt_id, encode_opt_u64, id_col_bound, int_col_bound, patch_dir, read_dir};
use super::{ALIGN, BARE, HAS_TRAIT, ItemsRecord, ItemsRecordError, SelfHead, T_IMPLS, le32, pad, path_and_bare, put32, u32_of};
use crate::builtin::is_builtin_type;
use crate::names::{self, PathError, Resolved, Unheld, VariantHit, Why, World, Written, variant_in};
use crate::resolve::{CrateNames, Names};
use crate::task::parse_path;

/// The header field holding how many rows the bucket table has.
pub(crate) const F_BUCKETS_COUNT: usize = 31;
/// The header field holding the bucket table's offset.
pub(crate) const F_BUCKETS_AT: usize = 32;
/// The header field holding how many rows the unfiled list has.
pub(crate) const F_UNFILED_COUNT: usize = 33;
/// The header field holding the unfiled list's offset.
pub(crate) const F_UNFILED_AT: usize = 34;
/// An unfiled row: impl row u32, why u8, 3 zero bytes.
pub(crate) const UNFILED_ROW: usize = 8;
const KEY_LEN: u8 = 68;
/// A whole bucket key: kind 1, trait key 32, head code 1, arity 2, head key 32.
pub const KEY: usize = blaze_own::blaze_int::Cast::<u8, usize>::widen(KEY_LEN);
/// A key's prefix naming every head of one trait: kind and trait key.
const TRAIT_PREFIX: u8 = 33;

const KIND_INHERENT: u8 = 0;
const KIND_TRAIT: u8 = 1;
const KIND_NEGATIVE: u8 = 2;

/// The domain of a bucket's digest ([`ItemsRecord::bucket_digest`]).
const BUCKET_DOMAIN: &str = "blaze-scope items bucket 1";
/// The domain of the unfiled list's digest ([`ItemsRecord::unfiled_digest`]).
const UNFILED_DOMAIN: &str = "blaze-scope items unfiled 1";

/// The head a bucket is filed under: the outermost constructor of the impl's self type,
/// resolved.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Head {
    /// A struct, enum, union or builtin type, by its key (a builtin's key is
    /// [`crate::builtin_type`]'s, the same in every crate).
    Named(ItemKey),
    /// No constructor: a parameter of the impl (a blanket impl), or a path that names no type.
    /// Such an impl is a candidate at every head of its trait.
    Any,
    Ref,
    RefMut,
    PtrConst,
    PtrMut,
    Slice,
    Array,
    Never,
    /// A tuple of this many elements (`()` is 0).
    Tuple(u16),
}

impl Head {
    /// The code (as [`SelfHead`]'s byte for the same form), the arity and the key.
    fn parts(self) -> (u8, u16, [u8; 32]) {
        match self {
            Head::Named(k) => (0, 0, k.0.0),
            Head::Any => (1, 0, [0; 32]),
            Head::Ref => (2, 0, [0; 32]),
            Head::RefMut => (3, 0, [0; 32]),
            Head::PtrConst => (4, 0, [0; 32]),
            Head::PtrMut => (5, 0, [0; 32]),
            Head::Slice => (6, 0, [0; 32]),
            Head::Array => (7, 0, [0; 32]),
            Head::Never => (8, 0, [0; 32]),
            Head::Tuple(n) => (9, n, [0; 32]),
        }
    }
}

/// Which impls a question asks a crate for: a whole key (one trait or "inherent", one head)
/// or a prefix (every negative impl of one trait). Its bytes are the sort key of the rows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BucketKey {
    bytes: [u8; KEY],
    len: u8,
}

impl BucketKey {
    fn whole(kind: u8, trait_: Option<ItemKey>, head: Head) -> BucketKey {
        let mut bytes = [0u8; KEY];
        bytes[0] = kind;
        if let Some(t) = trait_ {
            bytes[1..33].copy_from_slice(&t.0.0);
        }
        let (code, arity, key) = head.parts();
        bytes[33] = code;
        bytes[34..36].copy_from_slice(&arity.to_be_bytes());
        bytes[36..68].copy_from_slice(&key);
        BucketKey { bytes, len: KEY_LEN }
    }

    /// The inherent impls whose self type has `head`.
    pub fn inherent(head: Head) -> BucketKey {
        BucketKey::whole(KIND_INHERENT, None, head)
    }

    /// The (positive) impls of `trait_` whose self type has `head`.
    pub fn of_trait(trait_: ItemKey, head: Head) -> BucketKey {
        BucketKey::whole(KIND_TRAIT, Some(trait_), head)
    }

    /// Every negative impl of `trait_` (`impl !Tr for X`), whatever its self type.
    pub fn negatives(trait_: ItemKey) -> BucketKey {
        let mut key = BucketKey::whole(KIND_NEGATIVE, Some(trait_), Head::Any);
        key.bytes[usize::from(TRAIT_PREFIX)..].fill(0);
        key.len = TRAIT_PREFIX;
        key
    }

    /// The one negative impl bucket an impl is written to (a reader asks [`Self::negatives`]).
    fn negative(trait_: ItemKey, head: Head) -> BucketKey {
        BucketKey::whole(KIND_NEGATIVE, Some(trait_), head)
    }

    /// The bytes rows are compared by: a whole key, or the prefix asked.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }
}

/// Why the writer did not file an impl under a bucket: the impl is then in the crate's unfiled
/// list, a candidate of every question the crate is asked, and the reader files it itself (by
/// its impl row, or by its header's text). Each class is a cost to remove at its home; a byte
/// is never renumbered.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum NotFiled {
    /// The header's tokens did not read.
    HeaderUnread = 0,
    /// The trait as written is no simple path by its tokens.
    TraitNotPath = 1,
    /// The trait's path walks into names the writer did not hold (another crate's).
    TraitNotRead = 2,
    /// The trait's path names nothing (not found, private, ambiguous) in the impl's module.
    TraitNotFound = 3,
    /// The trait's path names something that is no trait, or only a prefix of it does.
    TraitNotTrait = 4,
    /// A self type with no head read from its tokens ([`SelfHead::Other`]: `dyn Tr`, a fn
    /// pointer, `<T as Tr>::Out`, `(T)`, a macro call).
    SelfOther = 5,
    /// The self type's head is no simple path by its tokens.
    SelfNotPath = 6,
    /// The self type's path walks into names the writer did not hold.
    SelfNotRead = 7,
    /// The self type's path names a type alias: its head is the aliased type's, which the
    /// writer does not read.
    SelfAlias = 8,
    /// The self type's path names an item whose kind the writer did not hold (another crate's
    /// items).
    SelfKindNotHeld = 9,
    /// The row of a refused derive's gap ([`crate::items_record::ImplRow::refused_call`]):
    /// no impl item, so no bucket; every reader files it by its row (D193 point 5).
    RefusedCall = 10,
}

/// The classes of [`NotFiled`], by byte: for a count per class.
pub const NOT_FILED: [&str; 11] = [
    "header unread",
    "trait not a path",
    "trait's names not held",
    "trait not found",
    "trait path names no trait",
    "self type other",
    "self type not a path",
    "self type's names not held",
    "self type an alias",
    "self type's kind not held",
    "a refused derive's gap",
];

impl NotFiled {
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::HeaderUnread => 0,
            Self::TraitNotPath => 1,
            Self::TraitNotRead => 2,
            Self::TraitNotFound => 3,
            Self::TraitNotTrait => 4,
            Self::SelfOther => 5,
            Self::SelfNotPath => 6,
            Self::SelfNotRead => 7,
            Self::SelfAlias => 8,
            Self::SelfKindNotHeld => 9,
            Self::RefusedCall => 10,
        }
    }

    fn from_byte(byte: u8) -> Option<NotFiled> {
        Some(match byte {
            0 => NotFiled::HeaderUnread,
            1 => NotFiled::TraitNotPath,
            2 => NotFiled::TraitNotRead,
            3 => NotFiled::TraitNotFound,
            4 => NotFiled::TraitNotTrait,
            5 => NotFiled::SelfOther,
            6 => NotFiled::SelfNotPath,
            7 => NotFiled::SelfNotRead,
            8 => NotFiled::SelfAlias,
            9 => NotFiled::SelfKindNotHeld,
            10 => NotFiled::RefusedCall,
            _ => return None,
        })
    }
}

/// Where the writer files one impl.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Filing {
    At(BucketKey),
    Not(NotFiled),
}

/// The names the writer resolves impl headers by. A walk that needs names not held answers
/// `Why::NotRead` (never another layer's answer), and an item of a crate not held has no kind.
pub trait HeadNames {
    /// `written` in `module`, its last segment in the type namespace: [`crate::names::path`].
    fn type_path(&self, module: ItemKey, written: Written<'_, &str>, alloc: Alloc<'_>) -> Result<Resolved, PathError>;
    /// The kind of the item `key`, or `None` when its crate's items are not held.
    /// A corrupt record aborts filing instead of reporting an unheld item.
    fn item_kind(&self, key: ItemKey) -> Result<Option<ItemKind>, ItemsRecordError>;
}

/// The kind of `key`, an item with text of `c`.
fn kind_in(c: &CrateNames<'_>, key: ItemKey) -> Option<ItemKind> {
    let (it, at) = c.tables.texts.get(&key)?;
    let (_, outline) = c.outline_at(*at)?;
    Some(outline.items().get(it.item.at())?.detail.kind())
}

/// The names of every crate of the graph: every path is walked to its end.
impl HeadNames for Names<'_> {
    fn type_path(&self, module: ItemKey, written: Written<'_, &str>, alloc: Alloc<'_>) -> Result<Resolved, PathError> {
        self.path(module, Namespace::Types, written, alloc)
    }

    fn item_kind(&self, key: ItemKey) -> Result<Option<ItemKind>, ItemsRecordError> {
        Ok(self.crate_of(key).and_then(|i| self.crates().get(i)).and_then(|c| kind_in(c, key)))
    }
}

/// One crate's names alone: what [`super::encode`] holds. A scope, chain, root or variant list
/// of any other crate is not held, so a walk through one stops with `Why::NotRead`.
#[derive(Clone, Copy)]
pub struct OwnNames<'n, 'a>(pub &'n CrateNames<'a>);

impl<'n, 'a> OwnNames<'n, 'a> {
    fn own(&self, key: ItemKey) -> bool {
        key.crate_prefix() == self.0.key.prefix()
    }
}

impl<'n, 'a> World<&'a str> for OwnNames<'n, 'a> {
    type Scope<'w>
        = &'w ScopeBuilder<&'a str>
    where
        Self: 'w;
    type Root<'w>
        = &'w CrateRootBuilder<&'a str>
    where
        Self: 'w;

    fn scope(&self, module: ItemKey) -> Option<&ScopeBuilder<&'a str>> {
        self.0.done.get(&module).map(|r| &r.scope.0)
    }

    fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        self.0.chains.get(&module).map(|c| c.as_slice())
    }

    fn root_of(&self, key: ItemKey) -> Option<&CrateRootBuilder<&'a str>> {
        self.own(key).then_some(&self.0.crate_root.0)
    }

    fn root(&self, krate: CrateItemKey) -> Option<&CrateRootBuilder<&'a str>> {
        (krate == self.0.key).then_some(&self.0.crate_root.0)
    }

    fn variant(&self, owner: ItemKey, name: &'a str) -> Option<Option<VariantHit>> {
        Some(variant_in(self.0.tables.enums.get(&owner)?.as_slice(), name))
    }

    fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        let Some(chain) = self.0.chains.get(&module) else { return false };
        chain.iter().any(|m| self.0.info(*m).map_or(false, |info| info.no_implicit_prelude))
    }

    fn anonymous(&self, module: ItemKey) -> bool {
        self.0.anonymous(module)
    }
}

impl HeadNames for OwnNames<'_, '_> {
    fn type_path(&self, module: ItemKey, written: Written<'_, &str>, alloc: Alloc<'_>) -> Result<Resolved, PathError> {
        // The records are read as of the segments' shorter borrow (as `Names::path` reads its).
        fn walk<'s>(own: &'s CrateNames<'s>, module: ItemKey, written: Written<'_, &'s str>, alloc: Alloc<'_>) -> Result<Resolved, PathError> {
            names::path(&OwnNames(own), module, Namespace::Types, written, alloc)
        }
        walk(self.0, module, written, alloc)
    }

    fn item_kind(&self, key: ItemKey) -> Result<Option<ItemKind>, ItemsRecordError> {
        if !self.own(key) {
            return Ok(None);
        }
        Ok(kind_in(self.0, key))
    }
}

/// `text` (a path as a header writes it, without arguments) walked in `module` of crate
/// `krate`: `None` when its tokens are no simple path. `root`: the crate its first segment names
/// when an expansion wrote `crate` for another crate's `$crate` (the impl row's root,
/// token-mark-2 R2), never read as `krate`'s.
fn walked<H: HeadNames>(heads: &H, krate: CrateItemKey, module: ItemKey, text: &str, root: Option<CrateItemKey>, alloc: Alloc<'_>) -> Option<(Result<Resolved, PathError>, usize)> {
    let mut parsed = guard(parse_path(text, krate, alloc)?, alloc);
    let path = &mut parsed.0;
    // A root is kept only for a first segment `crate`/`$crate` (items_record.rs `root_of_path`,
    // by `root_by_mark`), which `parse_path` reads as one of these two kinds.
    if let (Some(k), PathKind::Crate | PathKind::DollarCrate(_)) = (root, path.kind) {
        path.kind = PathKind::DollarCrate(k);
    }
    let written = Written { kind: path.kind, segments: &path.segments };
    Some((heads.type_path(module, written, alloc), path.segments.len()))
}

/// Where the impl written in `module` of crate `krate` is filed: its trait as written
/// (`trait_`, with its arguments; `None` for an inherent impl), whether it is a negative impl,
/// and its self type's head as written (`head`, with its path for [`SelfHead::Path`]).
///
/// It files as the front end's reader files an impl from its row (blaze-ladder front2
/// buckets.rs `file_row`), so an index answer and a row answer agree: a self path that names
/// no struct, enum, union or builtin (an error of the walk but names not held, a prefix only,
/// a trait, a module) has no constructor ([`Head::Any`]); a trait path must name a trait with
/// its whole path.
pub(super) fn filing<H: HeadNames>(
    heads: &H,
    krate: CrateItemKey,
    module: ItemKey,
    trait_: Option<&str>,
    negative: bool,
    head: SelfHead,
    self_path: Option<&str>,
    trait_root: Option<CrateItemKey>,
    self_root: Option<CrateItemKey>,
    alloc: Alloc<'_>,
) -> Result<Filing, ItemsRecordError> {
    let head = match head {
        SelfHead::Other => return Ok(Filing::Not(NotFiled::SelfOther)),
        SelfHead::Param => Head::Any,
        SelfHead::Ref => Head::Ref,
        SelfHead::RefMut => Head::RefMut,
        SelfHead::PtrConst => Head::PtrConst,
        SelfHead::PtrMut => Head::PtrMut,
        SelfHead::Slice => Head::Slice,
        SelfHead::Array => Head::Array,
        SelfHead::Never => Head::Never,
        SelfHead::Tuple(n) => Head::Tuple(n),
        SelfHead::Path => {
            let Some((found, len)) = self_path.and_then(|text| walked(heads, krate, module, text, self_root, alloc)) else {
                return Ok(Filing::Not(NotFiled::SelfNotPath));
            };
            match found {
                // `u64` where every nearer layer is read and binds no type of the name, and only
                // the standard prelude is not held: the builtin type. The prelude binds no type
                // named like a builtin, and its contents are the toolchain's, which every key
                // covers. A glob not held (`use dep::*;`) may bind the name, so stays not read.
                Err(PathError { at: 0, why: Why::NotRead { layer: Unheld::Prelude { builtin: Some(builtin) }, .. }, .. }) if len == 1 => Head::Named(builtin),
                Err(PathError { why: Why::NotRead { .. }, .. }) => return Ok(Filing::Not(NotFiled::SelfNotRead)),
                Err(_) => Head::Any,
                Ok(r) if r.consumed != len => Head::Any,
                Ok(r) => match r.def.kind {
                    DefKind::Enum => Head::Named(r.def.key),
                    DefKind::Other if is_builtin_type(r.def.key) => Head::Named(r.def.key),
                    DefKind::Other => match heads.item_kind(r.def.key)? {
                        None => return Ok(Filing::Not(NotFiled::SelfKindNotHeld)),
                        Some(ItemKind::Struct | ItemKind::Enum | ItemKind::Union) => Head::Named(r.def.key),
                        Some(ItemKind::TypeAlias) => return Ok(Filing::Not(NotFiled::SelfAlias)),
                        Some(ItemKind::Function | ItemKind::Trait | ItemKind::Impl | ItemKind::Const
                            | ItemKind::Static | ItemKind::Module | ItemKind::MacroRules | ItemKind::Use
                            | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field | ItemKind::Macro2
                            | ItemKind::TraitAlias | ItemKind::ExternBlock | ItemKind::MacroCall
                            | ItemKind::Error | ItemKind::Unhandled) => Head::Any,
                    },
                    DefKind::Module | DefKind::Trait | DefKind::Macro(_) => Head::Any,
                },
            }
        }
    };
    let Some(trait_) = trait_ else { return Ok(Filing::At(BucketKey::inherent(head))) };
    let (text, _) = path_and_bare(trait_);
    let Some((found, len)) = walked(heads, krate, module, text, trait_root, alloc) else { return Ok(Filing::Not(NotFiled::TraitNotPath)) };
    Ok(match found {
        Ok(r) if r.def.kind == DefKind::Trait && r.consumed == len => {
            Filing::At(if negative { BucketKey::negative(r.def.key, head) } else { BucketKey::of_trait(r.def.key, head) })
        }
        Ok(_) => Filing::Not(NotFiled::TraitNotTrait),
        Err(PathError { why: Why::NotRead { .. }, .. }) => Filing::Not(NotFiled::TraitNotRead),
        Err(_) => Filing::Not(NotFiled::TraitNotFound),
    })
}

/// Columnar bucket table opened once in [`ItemsRecord::open`]: packed `(kind, head_code, arity)`,
/// deduplicated `trait_keys` and `head_keys` (`IdView<32>`), and bit-packed `impl_rows`.
#[derive(Clone, Copy, Debug)]
pub(super) struct BucketsCols<'a> {
    count: usize,
    meta: OptInt<'a>,
    trait_keys: OptId<'a>,
    head_keys: OptId<'a>,
    impl_rows: OptInt<'a>,
}

impl<'a> BucketsCols<'a> {
    pub(super) const fn empty() -> Self {
        BucketsCols {
            count: 0,
            meta: OptInt::empty(0),
            trait_keys: OptId::empty(),
            head_keys: OptId::empty(),
            impl_rows: OptInt::empty(0),
        }
    }

    pub(super) fn open(bytes: &'a [u8], base: usize, count: usize) -> Result<Self, ItemsRecordError> {
        if count == 0 {
            return Ok(Self::empty());
        }
        let (_, [meta_b, trait_b, head_b, impl_b]) = read_dir::<4>(bytes, base, 0, "the bucket table")?;
        let meta = OptInt::open(meta_b, count, 0, "the bucket table's meta", base)?;
        let trait_keys = OptId::open(trait_b, count, "the bucket table's trait keys", base)?;
        let head_keys = OptId::open(head_b, count, "the bucket table's head keys", base)?;
        let impl_rows = OptInt::open(impl_b, count, 0, "the bucket table's impl rows", base)?;
        Ok(BucketsCols { count, meta, trait_keys, head_keys, impl_rows })
    }

    #[inline]
    fn row_bytes(&self, at: usize) -> [u8; KEY] {
        let m = self.meta.get(at);
        let kind = u8::try_from(m & 0xff).unwrap_or(0);
        let head_code = u8::try_from((m >> 8) & 0xff).unwrap_or(0);
        let arity = u16::try_from((m >> 16) & 0xffff).unwrap_or(0);
        let mut out = [0u8; KEY];
        out[0] = kind;
        out[1..33].copy_from_slice(self.trait_keys.get(at));
        out[33] = head_code;
        out[34..36].copy_from_slice(&arity.to_be_bytes());
        out[36..68].copy_from_slice(self.head_keys.get(at));
        out
    }

    #[inline]
    fn cmp_want(&self, at: usize, want: &[u8]) -> core::cmp::Ordering {
        use core::cmp::Ordering;
        let m = self.meta.get(at);
        let kind = u8::try_from(m & 0xff).unwrap_or(0);
        if let Some(&want_kind) = want.first() {
            let ord = kind.cmp(&want_kind);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        if let Some(want_trait) = want.get(1..33) {
            let ord = self.trait_keys.get(at).as_slice().cmp(want_trait);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        if want.len() <= usize::from(TRAIT_PREFIX) {
            return Ordering::Equal;
        }
        let head_code = u8::try_from((m >> 8) & 0xff).unwrap_or(0);
        if let Some(&want_head) = want.get(33) {
            let ord = head_code.cmp(&want_head);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        let arity = u16::try_from((m >> 16) & 0xffff).unwrap_or(0);
        if let Some(want_arity) = want.get(34..36) {
            let ord = arity.to_be_bytes().as_slice().cmp(want_arity);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        if let Some(want_head_key) = want.get(36..68) {
            return self.head_keys.get(at).as_slice().cmp(want_head_key);
        }
        Ordering::Equal
    }
}

/// Proven worst-case bytes (including 16-byte alignment padding) that [`append`] pushes onto `out`
/// for `filed` bucket rows and `unfiled` rows.
pub(super) fn encoded_len_bound(filed: usize, unfiled: usize) -> usize {
    let filed_bytes = if filed == 0 {
        0
    } else {
        16usize
            .saturating_add(int_col_bound(filed).saturating_mul(2))
            .saturating_add(id_col_bound(filed).saturating_mul(2))
    };
    ALIGN
        .saturating_add(filed_bytes)
        .saturating_add(ALIGN)
        .saturating_add(unfiled.saturating_mul(UNFILED_ROW))
}

/// Appends the two tables for `filings` (impl row `i`'s filing at index `i`, the impl table's
/// order) to `out`, a record whose header is written, and sets their counts and offsets.
pub(super) fn append(out: &mut RecordBytes<'_>, filings: &[Filing]) -> Result<(), ItemsRecordError> using alloc: Alloc<'_> {
    let filed_count = filings.iter().filter(|f| matches!(f, Filing::At(_))).count();
    let unfiled_count = filings.len().saturating_sub(filed_count);
    let mut filed = guard(Vec::with_capacity(filed_count), alloc);
    let mut not = guard(Vec::with_capacity(unfiled_count), alloc);
    for (row, filing) in filings.iter().enumerate() {
        let row = u32_of(row, "a crate's impls")?;
        match *filing {
            Filing::At(key) => filed.0.push((key, row)),
            Filing::Not(why) => not.0.push((row, why)),
        }
    }
    let filed = filed.0.as_mut_slice();
    let not = not.0.as_slice();
    // By key, then by impl row: the impl table is sorted, so the order is the record's own.
    filed.sort_unstable_by(|a, b| (a.0.bytes, a.1).cmp(&(b.0.bytes, b.1)));
    pad(out)?;
    let at = u32_of(out.len(), "the bucket table")?;
    if !filed.is_empty() {
        let dir_at = out.len();
        for _ in 0..4 {
            put32(out, 0);
        }
        let mut buf = guard(Soa::<BucketCol>::with_capacity(filed.len()), alloc);
        for (key, row) in filed.iter() {
            let kind = u64::from(key.bytes[0]);
            let head_code = u64::from(key.bytes[33]);
            let arity = u64::from(u16::from_be_bytes([key.bytes[34], key.bytes[35]]));
            let mut trait_key = [0u8; 32];
            trait_key.copy_from_slice(&key.bytes[1..33]);
            let mut head_key = [0u8; 32];
            head_key.copy_from_slice(&key.bytes[36..68]);
            buf.0.push((kind | (head_code << 8) | (arity << 16), trait_key, head_key, u64::from(*row)));
        }
        let (metas, trait_keys, head_keys, impl_rows) = buf.0.columns();
        let mut scratch = guard(Vec::with_capacity(id_col_bound(filed.len())), alloc);
        let l0 = encode_opt_u64(metas, 0, "the bucket table's meta", &mut scratch.0, out)?;
        let l1 = encode_opt_id(trait_keys, "the bucket table's trait keys", &mut scratch.0, out)?;
        let l2 = encode_opt_id(head_keys, "the bucket table's head keys", &mut scratch.0, out)?;
        let l3 = encode_opt_u64(impl_rows, 0, "the bucket table's impl rows", &mut scratch.0, out)?;
        patch_dir(out, dir_at, [l0, l1, l2, l3])?;
    }
    patch_dir(out, 8 + 4 * F_BUCKETS_COUNT, [u32_of(filed.len(), "the bucket table's rows")?, at])?;
    pad(out)?;
    let at = u32_of(out.len(), "the unfiled list")?;
    for (row, why) in not.iter() {
        put32(out, *row);
        out.extend_from_slice(&[why.byte(), 0, 0, 0]);
    }
    patch_dir(out, 8 + 4 * F_UNFILED_COUNT, [u32_of(not.len(), "the unfiled list's rows")?, at])?;
    Ok(())
}

/// One impl a bucket holds, read from its impl row in place (no string of the row is read).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BucketImpl {
    pub key: ItemKey,
    /// Its row in the impl table ([`ItemsRecord::impl_at`]).
    pub row: usize,
    /// A trait impl whose trait is written with no generic arguments.
    pub bare: bool,
    /// A trait impl whose self type is one of its own parameters (`impl<T> Tr for T`).
    pub blanket: bool,
    /// Its self type is written as a path ([`SelfHead::Path`]): under [`Head::Any`], a path the
    /// writer resolved to no constructor (not found, a prefix only, a trait, a module), which
    /// the coherence rules still bound to the impl's crate's local types (the reader's
    /// `Buckets` files it so).
    pub self_path: bool,
}

impl<'a> ItemsRecord<'a> {
    /// A fixed-width table of this section: its offset and row count, checked to lie in the record.
    fn bucket_table(&self, what: &'static str, at: usize, count: usize, width: usize) -> Result<(usize, usize), ItemsRecordError> {
        let (base, count) = (idx(self.field(at)), idx(self.field(count)));
        if count.checked_mul(width).and_then(|len| base.checked_add(len)).map_or(true, |end| end > self.bytes.len()) {
            return Err(ItemsRecordError::Short { what, at: base });
        }
        Ok((base, count))
    }

    /// How many impls the writer filed under a bucket.
    pub fn bucket_rows(&self) -> usize {
        self.buckets.count
    }

    /// The rows of the bucket table `key` names (a whole key: one bucket; a prefix: every
    /// bucket under it), as a range of [`ItemsRecord::bucket_impl`]'s indices: two binary
    /// searches over the columnar views; no row outside the range is read.
    pub fn bucket(&self, key: &BucketKey) -> Result<core::ops::Range<usize>, ItemsRecordError> {
        use core::cmp::Ordering;
        let count = self.buckets.count;
        let want = key.bytes();
        // The first row at or after `want` (`after`: the first row after every row under it).
        let bound = |after: bool| {
            let (mut lo, mut hi) = (0usize, count);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                match self.buckets.cmp_want(mid, want) {
                    Ordering::Less => lo = mid + 1,
                    Ordering::Equal if after => lo = mid + 1,
                    Ordering::Equal | Ordering::Greater => hi = mid,
                }
            }
            lo
        };
        Ok(bound(false)..bound(true))
    }

    /// Row `at` of the bucket table: the impl it files, read from the impl's row in place.
    pub fn bucket_impl(&self, at: usize) -> Result<BucketImpl, ItemsRecordError> {
        if at >= self.buckets.count {
            return Err(ItemsRecordError::Short { what: "a bucket row", at });
        }
        let Ok(row) = usize::try_from(self.buckets.impl_rows.get(at)) else {
            return Err(ItemsRecordError::Short { what: "a bucket row's impl row", at });
        };
        self.filed_impl("a bucket row's impl row", row)
    }

    fn filed_impl(&self, what: &'static str, row: usize) -> Result<BucketImpl, ItemsRecordError> {
        if row >= self.counts[T_IMPLS] {
            return Err(ItemsRecordError::Short { what, at: row });
        }
        let (key, head, marks) = self.impl_bucket_fields(row);
        // The head byte is `SelfHead`'s (items_record.rs `SelfHead::byte`): 0 a path, 1 a parameter.
        Ok(BucketImpl { key, row, bare: marks & BARE != 0, blanket: marks & HAS_TRAIT != 0 && head == 1, self_path: head == 0 })
    }

    /// The digest of what `key` answers: the key asked, and each row under it (the rest of its
    /// key and its impl's KEY, never its row number). An impl added to or taken from another
    /// bucket of the crate leaves it equal: what a body's read list holds for (crate, bucket).
    pub fn bucket_digest(&self, key: &BucketKey, alloc: Alloc<'_>) -> Result<ContentId, ItemsRecordError> {
        let want = key.bytes();
        let mut bytes: GuardedVec<'_, u8> = GuardedVec::new_in(alloc);
        bytes.extend_from_slice(want);
        for at in self.bucket(key)? {
            let row = self.buckets.row_bytes(at);
            bytes.extend_from_slice(&row[want.len()..KEY]);
            bytes.extend_from_slice(&self.bucket_impl(at)?.key.0.0);
        }
        Ok(ContentId::of(BUCKET_DOMAIN, &bytes))
    }

    /// How many impls the writer filed under no bucket.
    pub fn unfiled(&self) -> usize {
        idx(self.field(F_UNFILED_COUNT))
    }

    /// Row `i` of the unfiled list: the impl and why the writer did not file it.
    pub fn unfiled_at(&self, i: usize) -> Result<Option<(BucketImpl, NotFiled)>, ItemsRecordError> {
        let (base, count) = self.bucket_table("the unfiled list", F_UNFILED_AT, F_UNFILED_COUNT, UNFILED_ROW)?;
        if i >= count {
            return Ok(None);
        }
        let r = base + i * UNFILED_ROW;
        let why = NotFiled::from_byte(self.bytes[r + 4]).ok_or(ItemsRecordError::Byte { what: "why an impl is unfiled", byte: self.bytes[r + 4] })?;
        Ok(Some((self.filed_impl("an unfiled row's impl row", idx(le32(self.bytes, r)))?, why)))
    }

    /// The digest of the unfiled list (each impl's key and why): part of every question the
    /// crate is asked, so a body's read list holds it beside each bucket of the crate.
    pub fn unfiled_digest(&self, alloc: Alloc<'_>) -> Result<ContentId, ItemsRecordError> {
        let mut bytes: GuardedVec<'_, u8> = GuardedVec::new_in(alloc);
        let mut i = 0;
        while let Some((it, why)) = self.unfiled_at(i)? {
            bytes.extend_from_slice(&it.key.0.0);
            bytes.push(why.byte());
            i += 1;
        }
        Ok(ContentId::of(UNFILED_DOMAIN, &bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Many distinct `(trait_key, head_key)` bucket rows represent the worst case for `buckets::append`'s
    /// two `encode_opt_id` columns. Verify `out` pre-sized with `encoded_len_bound` never reallocates.
    #[test]
    fn distinct_filed_impls_do_not_reallocate_output() {
        const FILED: usize = 1_500;
        const UNFILED: usize = 50;
        let frame = blaze_mem::Frame::with_reserve(16 << 20, blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.bump().alloc();

        let mut filings: GuardedVec<'_, Filing> = GuardedVec::with_capacity_in(FILED + UNFILED, alloc);
        for i in 0..FILED {
            let tr = ItemKey(ContentId::of("distinct bucket trait", &i.to_le_bytes()));
            let ty = ItemKey(ContentId::of("distinct bucket head", &i.to_le_bytes()));
            filings.push(Filing::At(BucketKey::of_trait(tr, Head::Named(ty))));
        }
        for _ in 0..UNFILED {
            filings.push(Filing::Not(NotFiled::SelfOther));
        }

        let base_len = 8 + 4 * (F_UNFILED_AT + 1) + 7; // unaligned tail to exercise pad()
        let bound = encoded_len_bound(FILED, UNFILED);
        let mut out: RecordBytes<'_> = RecordBytes::with_capacity_in(base_len + bound, alloc);
        out.resize(base_len, 0);
        let out_ptr = out.as_ptr();
        let out_cap = out.capacity();
        with alloc = alloc { append(&mut out, &filings) }.expect("append buckets");
        assert_eq!(out.as_ptr(), out_ptr, "out must not reallocate for distinct bucket keys");
        assert_eq!(out.capacity(), out_cap, "out capacity must stay unchanged");
        assert!(out.len() <= base_len + bound, "encoded bytes must fit within encoded_len_bound");
    }
}
