//! A head record (end-state.md D157): ONE
//! lowered head of the store ([`super::heads::Store`]) as bytes, written once and read back
//! into a caller's type table, so a head can be a record keyed by its item and compared by its
//! out digest ([`digest`]) instead of being rebuilt in memory on every command.
//!
//! The form, by the tree's record conventions (blaze-scope items_record.rs, names_record.rs):
//! a magic and a version first, every variable part after its length, every field fixed-width
//! little-endian, a reader that checks each length and refuses by [`HeadRecordError`] naming
//! what was short or unknown, never a panic on bad bytes.
//!
//! ```text
//! "BZHD" | version u32 | kind u8 | term count u32 | fn prefix (fn only) | nodes | kind's fields
//! ```
//!
//! Canonical (rule 25): the same head gives the same bytes on any machine and in any order of
//! interning. A term is written by its STRUCTURE through a table local to the record, filled in
//! first-use order: the head's fields are walked in their fixed order and each type root is
//! walked depth first, children before the node (an explicit stack with a cap; nothing
//! recurses), so a node's children always have smaller local indices and the store's own
//! interner indices never reach the bytes. An item is named by its key (the checker's
//! `ItemKey`, 16 bytes, or the library's, 32 bytes), never by a path or a file place. Lists keep
//! the order the lowering gives them: every list of a head is in written order (parameters,
//! fields, variants, members), which is meaningful and machine-free; no map order reaches here.
//!
//! A fn record checks the length and digest of the text its head depends on. For a
//! body-independent head this is the prefix before the body's opening brace. The reader
//! supplies the current item's complete text for body lowering.
//!
//! Refused by name ([`HeadRecordError::Unencoded`]), never skipped: an inference hole, a
//! closure type and an async block's future in a head's terms (body types, never a head's); an
//! alias whose head was refused (its why is a `Why`, not a record). Every lifetime part is in
//! the form (10): a fn's, an ADT's, a trait's and an impl's, made or refused, so an edit of a
//! lifetime bound alone moves the head's reader digest. A refused alias and a member refused
//! alone are records of their why's text (forms 12 and 13: `alias_gaps`, `fn_gaps`). An impl's const parameters are its frame's
//! (form 9), filed under the impl's library key by whoever holds it (the want).
//!
//! A head's REGIONS (form 22, D148: blaze-typeck region_facts.rs `HeadRegions`) are one
//! section after the kind's fields, the same for every kind: the lifetime parameters, each
//! column (a slot per region position of a declared type, in its pre-order) and the counts the
//! one counter (`regions::region_arity`) needed for the nominal nodes under them, so a record
//! is opened with no world: every column is laid again at open (`RegionCol::lay`), a column
//! one slot short or long is refused there, once (rule 76). Two digests read it: the reader
//! digest ([`reader_digest`]) leaves the section out, so a lifetime-only edit of a signature
//! moves no type check; the regions digest ([`regions_digest`]) holds it, and the borrow
//! verdict reads that. The reader of opened records is [`RegionTable`] / [`RegionReader`]
//! (`RegionFacts`).

use blaze_build::layout::{IntRepr, ReprAttrs};
use blaze_hash::cap::Map;
use blaze_id::{ContentId, ItemKey as LibKey};
use blaze_zir::body::form as lf;
use crate::guarded::OwnedVec;
use blaze_own::{Alloc, cap::{Box as CapBox, Vec as CapVec}};
use blaze_surface::RecordBytes;
use blaze_ty::effect_ty::{CallableCapture, EffectRowSet, EffectVar, MAX_ROW_VARS};
use blaze_typeck as tc;
use blaze_zir::{UnsafeHazardSet, UnsafeHazards};
use blaze_typeck::dyn_compat::{FnFacts, MemberFacts, MemberShape, Receiver, Unread};
use blaze_typeck::region_facts::{
    ClauseRegions, ClauseView, ColView, HeadRegions, Outlives as ROutlives, ParamsView, RegionFacts, RegionsUnread, SigRegions, UnreadWhy,
};
use blaze_typeck::regions::{Arity, Count, LifetimeParams, Region as RRegion, RegionCol, RegionError, each_slot_node};
use blaze_typeck::{FloatTy, FnPtrHeader, IntTy, ItemKey, List, Mutbl, Name, PClause, PNode, PTy, PTys, PortableTys, UintTy};

use crate::guarded::{Covariant, Guarded, dedup_sorted, guard};

use super::gat::{AssocWhere, Outlived, Outlives};
use blaze_driver::world_hooks::{FnAuthority, UsingParams};
use super::heads::{AdtRow, CoherenceMarks, CtorSig, FnHead, ImplHead, MemberFrame, MemberVis, Store, TraitExtra, TraitHead, Want};
use super::keys::{checker_of, opaque_key};
use super::lifetimes::{AdtLife, ContainerLife, LifeOf, LifeRefusal, LifeVariance, Region, Variance};
use super::preds::Preds;
use super::rows::Rows;
use super::type_miss::{HeadMiss, MissOf};
use super::types::{AliasRegions, AliasSlot, NotLaidWhy, ParamBound, SelfTy, SigPart, SuperLifetime, SuperLifetimes, TraitAliasHead};

/// The allocator a decoded head's own lists and lifetime parts are kept in: the store's.
type Mem = Alloc<'static>;

const MAGIC: [u8; 4] = *b"BZHD";
/// Raised on any change of the form: an old record is then [`HeadRecordError::Version`].
/// 2: an impl's record holds one `self` flag per fn (`ImplHead::fn_self`, brief 14).
/// 3: a fn's record holds its C-variadic flag after its body flag (`FnHead::c_variadic`).
/// 4: a trait's flags carry `COINDUCTIVE` from `#[rustc_coinductive]` (census 14, brief A).
/// 5: a trait member's predicates hold `Self: MetaSized` unless the trait states a sizedness
/// (self_size.rs).
/// 6: a fn's record holds its `#[rustc_legacy_const_generics]` positions after its C-variadic
/// flag (`FnHead::legacy_const_generics`).
/// 7: an ADT's record holds its `#[blaze::args]` mark after its valid range
/// (`AdtRow::args`, rule 83).
/// 8: an ADT's record holds its field defaults (RFC 3681) after that mark: one optional key
/// per field (`Store::field_defaults`), each the key of an anonymous constant's fn head.
/// 9: the store's side tables a body or a later head reads (engine E2a, front2/tables/head.rs):
/// an ADT's record holds its fieldless-enum variant count (`Maps::fieldless_enums`); a trait's,
/// per associated type in `TraitHead::assoc` order, its own parameter count, outlives clauses
/// and own const parameters (`Maps::assoc_generics`, `assoc_where`, `assoc_consts`); an impl's,
/// its members' frame (`Store::member_frame`), whose const parameters are the impl's own.
/// 10: every lifetime part (engine E2a step 4): a fn's (`FnLife`), an ADT's (`AdtLife`), a
/// trait's and an impl's (`ContainerLife`, after the trait's associated type rows and after the
/// impl's frame), each a slot of 0 not made, 1 made, 2 refused with its typed reason
/// (`LifeRefusal`: its rule's tag and two u32s, a range zeroed in the reader digest).
/// 11: a trait's record holds, per associated type after its own const parameters, its item
/// bounds (`Store::preds` under the type's key, filed with the members); a trait one of whose
/// associated types had its bounds refused is refused by name (`Unencoded`).
/// 12: a type alias whose head was refused is a record too (`K_ALIAS_REFUSED`: its key and its
/// why as the store keeps it, `Maps::alias_gaps`' text), filed back as refused.
/// 13: a member fn or constant whose signature was refused alone is a record too
/// (`K_FN_REFUSED`: its key and its why's text, `Store::fn_gaps`), filed back as that member's
/// gap: a trait whose one member's type holds a constant that does not evaluate is frozen with
/// its other members, and a body that calls that one is refused for its reason.
/// 14: an ADT's record holds its valid range's two optional bounds where the narrowed-range
/// flag was (`AdtRow::valid`: layout takes its niches outside them, as rustc does).
/// 15: a trait's `supertraits` holds every clause its header implies (heads.rs `trait_members`,
/// preds.rs `predicates_implying`): the bounds on its associated types too (`Curve<A: B>`),
/// where before only clauses on `Self` were kept.
/// 16: an ADT's lifetime variances read its fn-pointer fields (lifetimes.rs `variances`, lane
/// B15): a lifetime in a fn pointer's input is `Contra`, where it was `In` (not computed).
/// 17: a fn text slot distinguishes a signature prefix from a whole item (lane CX17: a head
/// record checks its signature's text alone unless the fn's key holds its body).
/// 18: an opaque type term carries the defining head and its tagged owner/ordinal.
/// 19: nominal heads carry their coherence marks, traits say whether all parameters default
/// to `Self`, and ADTs carry their lifetime arity and the borrow checker's region positions
/// for each field, including substituted type arguments.
/// Function heads carry their cfg-expanded typing attributes, const qualifier and std-internal binding.
/// 21 (two lanes' changes, merged 2026-11-18; each had called its own form 20): an impl's
/// record holds one visibility per fn after its `self` flags (`ImplHead::fn_vis`, as written:
/// what method lookup's `World::member_visible` reads); and a trait's flags retain the presence
/// of lifetime parameters for impl selection at calls.
/// 22 (D148, piece L2): every record ends with its head's regions section (`HeadRegions`, the
/// module docs say how); a fn's form-10 lifetime part (`FnLife`) is gone from it, its regions
/// are that section's. An ADT's, a trait's and an impl's form-10 parts stay until piece L6.
/// The section holds, after an impl's header columns, its `type Name = U;` values' columns in
/// strict name order (`HeadRegions::impl_assoc`; added before form 22 shipped, so still 22).
/// A trait's record holds no lifetime count: a declared count is a fact of the item's text,
/// whose one home is its crate's items record (D155; the region walk reads it through the
/// names, types.rs `declared_lifetimes`); the counts form 22 carried here before it shipped
/// are gone (still 22: no record of the form with them shipped). A fn's record ends (after its static mutability) with its signature's E0412s
/// and E0405s (`HeadRef::Fn::misses`: each an item-relative range, its words and whether a
/// type or a bound's trait named nothing), which the fn's own body
/// check says from a store filed from the record (also before form 22 shipped). A type
/// alias's record ends with its type laid over its own lifetimes (`HeadRef::Alias::slots`,
/// `Maps::alias_slots`), what a path naming it lays its expansion by (also before 22 shipped).
/// 23: an impl fn's visibility byte tells `pub(in crate::a::b)` and `pub(in super::super)` by
/// depth (`MemberVis::InCrate`, `MemberVis::Up`, bytes 5 and up); 22 wrote 4 for both.
/// 24: a trait's or a trait impl's `-> impl Trait` captures every lifetime in scope in every
/// edition (heads.rs `fn_head`, `in_trait`): a 23 record of such a fn before 2024 left the
/// opaque's captures undecided and its regions refused (tempo's `fn sleep(&self, ..) -> impl
/// Future` rows, read from 23 records made before the fix).
/// 25: an opaque with a written `use<..>`, or a pre-2024 RPIT naming fewer than every lifetime
/// in scope, captures the listed lifetimes and its regions are laid (types.rs `Captures`); a 24
/// record of such a fn left them refused (commonware-runtime's `Clock::sleep(&self, ..) -> impl
/// Future + Send + 'static + use<Self>`: tempo's 485 "a region position the signature's walk
/// does not lay"). The format is unchanged; the content for the same key is not (rule 21).
/// 26: a qualified path `<T as Tr>::Name` whose arguments hold a lifetime is laid as the
/// projection (its own lifetimes, then its arguments' slots: types.rs `qualified_slots`), never
/// normalized; a 25 record of such a signature left its regions refused ("a projection whose
/// arguments or trait hold a lifetime"). Same format, new content for the same key (rule 21).
/// 27: an `async fn`'s future (opaque 0) files its regions (captures every in-scope lifetime,
/// heads.rs `async_future_filed`); a 26 record refused them ("an `async fn`'s future"), so its
/// `opaque_captures` was not known. Same format, new content for the same key (rule 21).
/// 28: a projection `T::Name` or `Self::Name` whose trait declares no lifetime is laid with
/// no bound looked up (types.rs `projection_slots`: no bound gives such a trait a slot), so
/// alloy-sol-types' `T::Token<'_>` under the container's `T: SolType` is laid; a 27 record of
/// such a signature left its regions refused ("a projection whose trait no bound on its
/// parameter in this item names"). A refusal of the regions is filed by its typed cause and
/// the signature part it was met in (`Unlaid::NotLaid { why, part }`). Same format, new
/// content for the same key (rule 21).
/// 29: `Self::Name` in a trait impl whose trait declares lifetimes is laid, the trait's
/// lifetimes read from the header's trait column (types.rs `projection_slots`,
/// `Through::SelfImpl`): serde's derived `impl<'de> Visitor<'de> for __Visitor<'de> { fn
/// visit_seq<A>(..) -> Result<Self::Value, A::Error> }`; a 28 record of such a member left its
/// regions refused (`NotLaid/ImplTraitLifetimes/Output`, tempo's 167). Same format, new content
/// for the same key (rule 21).
/// 30: a qualified path `<T as Tr<'a>>::Name` whose trait declares lifetimes is laid, the
/// trait's lifetimes those written on its last segment (none written: one elided each) ahead
/// of the alias's own and its arguments' (types.rs `qualified_slots`); a 29 record of such a
/// signature left its regions refused (`NotLaid/EarlySegmentLifetime/..`). Same format, new
/// content for the same key (rule 21).
/// 31: `Self::Name` in a trait impl whose trait declares lifetimes is laid in a member fn's
/// where clauses and its `impl Trait`'s bounds and in a member constant's type too (heads.rs
/// `SelfGiven`: every member walk is given the impl's trait column, not the signature's alone);
/// a 30 record of such a member left its regions refused (`NotLaid/ImplTraitLifetimes/..`).
/// Same format, new content for the same key (rule 21).
/// 32: the same in a trait impl's own `type X = ..;` values and its header's where clauses
/// (heads.rs `impl_`: the header's columns are laid first, heads_regions.rs
/// `impl_header_regions`, and those walks are given its trait column); a 31 record of such an
/// impl left its regions refused (`NotLaid/ImplTraitLifetimes/..`). Same format, new content
/// for the same key (rule 21).
/// 33: the term tag 26 (`T_FOREIGN`, an extern type `extern { type T; }` by its item) is new:
/// heads.rs `alias` files a type with no `= ..` as one (core's `Code`, the type of
/// `FnPtr::as_ptr`'s `NonNull<Code>`), where a 32 record refused it.
/// 34: an impl's record holds its unstable members after its fn visibilities
/// (`ImplHead::unstable`: each a name, its feature's text and an optional `implied_by` text;
/// what method and path lookup's `World::member_unstable` reads).
/// 35: `T_RECORD` terms carry their canonical sorted field names so cross-item signatures keep
/// `RecordSchema -> &[Name]` mappings.
/// 36: `PClause::ForFields` (tag 5) for field-quantified bounds `for<F in fields(T)> F: Trait<args...>`.
/// 37: a trait's record holds each associated type's regions state (laid, softly refused, or
/// head refused, filed under the associated type's key by `Store::trait_members`) in
/// `Parts::WithRegions`, left out of the erased digest.
/// 38: a fn's text slot starts with a mode byte (`0` external whole text, `1` external signature
/// prefix, `2` inline synthetic text for synthesized fn heads such as RFC 3681 field defaults).
/// 39: `MemberFrame` carries `is_const` (`const impl` / `const trait` propagates `CONST` to member
/// fns) and `#[rustc_comptime]` sets `FnQualifiers::CONST`.
/// 40: ADT `field_regions` lay `PNode::Alias` fields in pre-order again; normalized alias fields
/// are guarded per body in `borrows.rs` (`suppressed_alias_fields`). Same format, new content for
/// the same key (rule 21).
/// 41: ADTs carry per-field visibility bytes (`AdtRow::field_vis`) so `World::member_visible`
/// checks struct/union field visibility during field-access autoderef.
/// 42: `FnHead::cost` carries opt-in `#[blaze::cost(..)]` complexity contracts.
/// 43: `AdtRow` carries `capability` (`#[blaze::capability]`) and `sans_io` (`#![blaze::sans_io]`
/// scope) flags after `args`.
/// 44: `FnQualifiers` bit 7 carries `#[rustc_deprecated_safe_2024]` (`TypeAttrs::DEPRECATED_SAFE_2024`).
/// 45: `TraitHead::self_outlives_params` and `HeadRef::Trait::super_lifetimes` carry parameterized
/// `Self: 'a` and supertrait lifetime edges for RFC 1156 default trait object lifetimes.
/// 46: an ADT's field default keys are named by heads.rs `field_default_name` (its variant and
/// field index and its `const _: T = v;` text, all in the record), so a store filed from the
/// record files each default's `Anon` origin (tables/head.rs `file_field_defaults`); a record
/// of form 45 holds keys of the old name. Same layout, new keys (rule 21).
/// 47: `FnHead::authority`, the declared effect row (`#[blaze::pure]`, `#[blaze::expect(..)]`,
/// `noalloc`, `nopanic`, `nonblocking`; blaze-effects marks.rs `ItemRow`), two bytes after the
/// cost contract (docs/plan/design/effect-check.md).
/// 48: a fn's qualifiers are two bytes (`FnQualifiers` bit 8 carries `#[blaze::consumes]`), and
/// `AdtRow::linear` (`#[blaze::linear]`, `#[blaze::must_handle]`, `#[blaze::holds]`) is one
/// byte after `sans_io` (docs/plan/design/linear.md).
/// 49: `AdtRow` carries `handle` (`#[blaze::handle]`, two-tier sans-IO firewall) after
/// `capability` (main's form 46, renumbered past the branch's 47 and 48 in the merge).
/// 50: `FnHead` carries `linear_type_params` (`u64`), `consumes_params` (`u64`), and
/// `effect_type_params` (`Vec<(u32, ItemRow)>`) after `effects`; `FnQualifiers` bits 9–10 carry
/// `#[blaze::item_query]` and `#[blaze::pure]`; `AdtRow` carries `coarse_key` (`#[blaze::coarse_key]`)
/// after `sans_io`; `TraitHead` and `MemberFrame` carry `linear_type_params` and `effect_type_params`.
/// 52: `TraitFlags::DROP_WITH` (bit 8) records `#[blaze::drop_with]` on trait heads.
/// 53: `FnHead` carries `using_params`, `explicit_empty_using`, `return_region`, and `param_regions`.
/// 54: `FnHead` carries `param_views` (`Vec<(u16, FieldView)>`) and `MissOf::ViewField`.
/// 55: `AdtRow` carries `always_sized` (syntactic `Sized` tail guarantee) after `marks`.
/// 56: `FnHead` carries `return_regions` (`Vec<Name>`) and multi-region `param_regions`; `LinearMarks`
/// bit 3 carries `#[blaze::bump_alloc]`.
/// 57: `AdtRow` carries `pod` (`#[blaze::pod]`), `zeroable` (`#[blaze::zeroable]`), and
/// `immovable` (`#[blaze::immovable]`) flags after `coarse_key`.
/// 58: `FnQualifiers` bits 11–13 carry `CONST_STABLE`, `DO_NOT_CONST_CHECK`, and `STATIC_ITEM`;
/// `FnHead` carries `const_unstable` (`#[rustc_const_unstable]`) and `allow_const_fn_unstable`
/// (`#[rustc_allow_const_fn_unstable]`); `MemberFrame` carries `const_unstable`.
/// 59: `AdtRow` carries `reflect` (`#[blaze::reflect]`) and `soa` (`#[blaze::soa]`) flags after
/// `immovable`, and `PClause::RowLacks` is encoded with tag 6.
/// 60: `ItemRow` widens to 5 bytes for 10-bit `EffectSet` (`fs`, `net`), and `ReprAttrs` carries
/// `soa` (`#[repr(soa)]`) and `wire_version: Option<u16>` (`#[repr(wire(vN))]`).
/// 61: each ADT variant carries its explicit `#[cold]` marker after the constructor kind.
/// 62: `AdtRow` carries the declaration's `#[non_exhaustive]` flag after `soa`.
/// 63: function qualifiers encode the declaration mode in bits 14–15.
/// 64: each variant carries its own `#[non_exhaustive]` flag after the cold marker.
/// 65: each function input carries its optional canonical parameter name.
/// 66: function-pointer parameters retain their explicit effect bounds by input slot.
/// 67: a type alias retains the explicit effect bound of its resolved function pointer.
/// 68: a parameter alias retains its default pointer bound for omitted arguments.
/// 69: qualifier bit 13 identifies every constant initializer, including associated
/// constants and statics. Ghost declarations use the erased Spec mode. The existing
/// using parameter names supply the CTFE capability summary after decoding.
/// 70: a function's key and using parameters precede the type nodes so BZHV can
/// verify capabilities without interning types. Open rows retain their fixed effects.
/// 71: the function prefix also carries the declared effect row, so BZHV can
/// verify legacy packed capabilities alongside explicit using parameters.
/// 72: preserve positional opt-outs alongside input names for named argument checks.
/// 73: preserve unsafe hazards, parameter defaults and callable capture/effect contracts.
/// 74: scalar signature defaults, callable contracts, unsafe hazards, trait capabilities and explicit variance.
pub const VERSION: u32 = 74;
/// The digest domains: the record's out digest, a fn text's check, the regions digest.
const DIGEST_DOMAIN: &str = "blaze.head-record.v1";
const TEXT_DOMAIN: &str = "blaze.head-record.text.v1";
const REGIONS_DOMAIN: &str = "blaze.head-record.regions.v1";
/// The most terms one head holds, and the deepest one term's walk goes: past either, refused.
const MOST_TERMS: u32 = 1 << 20;
const MOST_STACK: usize = 1 << 16;
// Bound speculative allocation until the decoder has actually read the entries.
const INITIAL_ROWS: usize = 1024;

const K_FN: u8 = 1;
const K_ADT: u8 = 2;
const K_CTOR: u8 = 3;
const K_TRAIT: u8 = 4;
const K_IMPL: u8 = 5;
const K_ALIAS: u8 = 6;
const K_TRAIT_ALIAS: u8 = 7;
const K_OPAQUE: u8 = 8;
const K_ALIAS_REFUSED: u8 = 9;
const K_FN_REFUSED: u8 = 10;

// Term tags, one per `PNode` form written.
const T_BOOL: u8 = 0;
const T_CHAR: u8 = 1;
const T_INT: u8 = 2;
const T_UINT: u8 = 3;
const T_FLOAT: u8 = 4;
const T_STR: u8 = 5;
const T_NEVER: u8 = 6;
const T_TUPLE: u8 = 7;
const T_REF: u8 = 8;
const T_PTR: u8 = 9;
const T_ARRAY: u8 = 10;
const T_SLICE: u8 = 11;
const T_PAT: u8 = 12;
const T_ADT: u8 = 13;
const T_FNDEF: u8 = 14;
const T_FNPTR: u8 = 15;
const T_PARAM: u8 = 16;
const T_ALIAS: u8 = 17;
const T_OPAQUE: u8 = 18;
const T_ERROR: u8 = 19;
const T_CONST_VALUE: u8 = 20;
const NODE_ITEM_TERM: &str = "a term";
const T_CONST_PARAM: u8 = 21;
const T_DYNAMIC: u8 = 22;
const T_EX_TRAIT: u8 = 23;
const T_EX_PROJ: u8 = 24;
const T_EX_AUTO: u8 = 25;
const T_FOREIGN: u8 = 26;
const T_RECORD: u8 = 27;
const T_UNION: u8 = 28;
const T_RECORD_DEFAULTS: u8 = 29;
const T_OUT_REF: u8 = 30;

/// Where to read an opaque's bounds even when an unrelated head first exposes its type.
/// A trait method's checker key is `owner`; its bounds are in its trait's `Members` cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpaqueOrigin {
    pub want: Want,
    pub owner: ItemKey,
    pub index: u32,
}

impl OpaqueOrigin {
    /// The ordinal in the owner's syntax (the alias bit belongs only to the owner row).
    pub fn ordinal(self) -> u32 {
        self.index & !super::tait::ALIAS_OPAQUE
    }

    pub(crate) fn check(self, key: ItemKey) -> Result<(), HeadRecordError> {
        self.wire_tag(key).map(|_| ())
    }

    fn wire_tag(self, key: ItemKey) -> Result<u8, HeadRecordError> {
        let alias = super::tait::of_alias(self.index);
        let container = checker_of(self.want.key());
        if self.owner.0 >> 64 != container.0 >> 64 || opaque_key(self.owner, self.ordinal()) != key {
            return Err(E::InvalidOpaqueOrigin { key, origin: Box::new(self) });
        }
        match self.want {
            Want::Head(_) if alias && self.owner == container => Ok(1),
            Want::Fn(_) if !alias && self.owner == container => Ok(4),
            Want::Members(_) if !alias => Ok(5),
            Want::MemberFn(_, member) if !alias && self.owner == member => Ok(6),
            Want::Head(_) | Want::Fn(_) | Want::Members(_) | Want::MemberFn(..) | Want::Adt(_) | Want::Impl(_) => Err(E::InvalidOpaqueOrigin { key, origin: Box::new(self) }),
        }
    }
}

/// Why a head record was not written or not read.
#[derive(Debug)]
pub enum HeadRecordError {
    /// Not `BZHD`.
    NotThisRecord,
    /// A head record of another version: rebuilt, never migrated.
    Version { format: &'static str, expected: u32, found: u32 },
    /// The bytes end inside `what`, which starts at `at`.
    Short { what: &'static str, at: usize },
    /// A byte that is no value of its kind (`what`: a term's tag, a region's, a flag).
    Byte { what: &'static str, byte: u8 },
    /// A term refers to one not before it in the record's table (`child` is not below `node`).
    Order { what: &'static str, node: u32, child: u32 },
    /// Bytes after the head's last field.
    Trailing { at: usize },
    /// A count does not fit its field, or a head passes the cap on terms or a walk's depth.
    TooBig { what: &'static str },
    /// A form this record does not hold, by name: refused, never skipped.
    Unencoded { what: &'static str },
    /// A term or list of the head is not in the table it was handed with.
    Outside { what: &'static str },
    /// Well-formed bytes that are no head (`what`: an inherent impl with trait arguments, a
    /// variant's fields past the row's).
    Shape { what: &'static str },
    /// A fn head is read without its text.
    NoText,
    /// The current item does not match the fn's recorded text extent and digest.
    Text { key: ItemKey, want_len: u32, got_len: usize },
    /// The store has no such head made.
    NotMade { at: Box<HeadAt> },
    /// The caller supplied a term without the route to its defining row.
    MissingOpaqueOrigin { key: ItemKey },
    /// The stored owner has no defining cell in this snapshot.
    OpaqueOwner { key: ItemKey, cause: Box<(ItemKey, super::fill::FillError)> },
    /// The term's key, checker owner, tagged ordinal or defining want disagree.
    InvalidOpaqueOrigin { key: ItemKey, origin: Box<OpaqueOrigin> },
    /// A definition row does not have the key derived from its owner and ordinal.
    InvalidOpaqueRow { key: ItemKey, row: Box<(ItemKey, u32)> },
    /// Two references name different definitions for the same opaque key.
    ConflictingOpaqueOrigin { key: ItemKey, origins: Box<(OpaqueOrigin, OpaqueOrigin)> },
    /// The defining head lacks the row or its predicates.
    MissingOpaqueRow { key: ItemKey, origin: Box<OpaqueOrigin> },
    /// The type table refused a lookup or insertion.
    Table(Box<tc::CheckError>),
    /// A column of the head's regions does not lie over its type (a slot short or long, a
    /// nominal node whose count the record does not hold), or its parameters refused an index:
    /// `what` the part, `error` the one home's reason (blaze-typeck regions.rs).
    Regions { what: &'static str, error: Box<RegionError> },
}

impl core::fmt::Display for HeadRecordError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            HeadRecordError::NotThisRecord => write!(f, "head record: not a head record (no `BZHD`)"),
            HeadRecordError::Version { format, expected, found } => write!(f, "{format} head record: version {found}, this reader is {expected}: rebuild it"),
            HeadRecordError::Short { what, at } => write!(f, "head record: the bytes end inside {what} (at byte {at})"),
            HeadRecordError::Byte { what, byte } => write!(f, "head record: {byte:#04x} is no value of {what}"),
            HeadRecordError::Order { what, node, child } => write!(f, "head record: {what}: term {node} names term {child}, not before it"),
            HeadRecordError::Trailing { at } => write!(f, "head record: bytes after the head's last field (at byte {at})"),
            HeadRecordError::TooBig { what } => write!(f, "head record: {what} past its cap"),
            HeadRecordError::Unencoded { what } => write!(f, "head record: {what} is not in the head record's form"),
            HeadRecordError::Outside { what } => write!(f, "head record: {what} is not in the type table handed in"),
            HeadRecordError::Shape { what } => write!(f, "head record: {what}"),
            HeadRecordError::NoText => write!(f, "head record: a fn head is read without its item's text"),
            HeadRecordError::Text { key, want_len, got_len } => {
                write!(f, "head record: fn {key:?}'s text differs from its recorded {want_len}-byte extent or digest (current item {got_len} bytes)")
            }
            HeadRecordError::NotMade { at } => write!(f, "head record: the store has no head made for {at:?}"),
            HeadRecordError::MissingOpaqueOrigin { key } => write!(f, "head record: no defining head for opaque type {:#034x}", key.0),
            HeadRecordError::OpaqueOwner { key, cause } => {
                let (owner, error) = cause.as_ref();
                write!(f, "head record: opaque type {:#034x} has owner {owner:?}: {error}", key.0)
            }
            HeadRecordError::InvalidOpaqueOrigin { key, origin } => write!(f, "head record: opaque type {:#034x} disagrees with {origin:?}", key.0),
            HeadRecordError::InvalidOpaqueRow { key, row } => {
                let (owner, index) = row.as_ref();
                write!(f, "head record: opaque row {:#034x} disagrees with owner {owner:?} and tagged ordinal {index}", key.0)
            }
            HeadRecordError::ConflictingOpaqueOrigin { key, origins } => {
                let (first, second) = origins.as_ref();
                write!(f, "head record: opaque type {:#034x} has conflicting origins {first:?} and {second:?}", key.0)
            }
            HeadRecordError::MissingOpaqueRow { key, origin } => write!(f, "head record: {:?} lacks the promised row for opaque type #{} ({:#034x}) of {:?}", origin.want, origin.ordinal(), key.0, origin.owner),
            HeadRecordError::Table(e) => write!(f, "head record: type table error: {e:?}"),
            HeadRecordError::Regions { what, error } => write!(f, "head record: {what}: {error} (D148)"),
        }
    }
}

type E = HeadRecordError;

const _: () = assert!(core::mem::size_of::<HeadRecordError>() <= 48);
const _: () = assert!(core::mem::size_of::<Result<DecodedHead<'static>, HeadRecordError>>() <= 64);

impl HeadRecordError {
    #[cold]
    #[inline(never)]
    fn table(error: tc::CheckError) -> Self {
        Self::Table(Box::new(error))
    }

    #[cold]
    #[inline(never)]
    fn regions(what: &'static str, error: RegionError) -> Self {
        Self::Regions { what, error: Box::new(error) }
    }
}

fn check_opaque_row(key: ItemKey, owner: ItemKey, index: u32) -> Result<(), E> {
    if opaque_key(owner, index & !super::tait::ALIAS_OPAQUE) != key {
        return Err(E::InvalidOpaqueRow { key, row: Box::new((owner, index)) });
    }
    Ok(())
}

/// The out digest of a head record: what a reader compares to know a head did not move.
pub fn digest(bytes: &[u8]) -> ContentId {
    ContentId::of(DIGEST_DOMAIN, bytes)
}

/// Where a head is in the store, by the key it is filed under there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HeadAt {
    Fn(ItemKey),
    Adt(LibKey),
    Ctor(ItemKey),
    Trait(LibKey),
    Impl(ItemKey),
    Alias(LibKey),
    TraitAlias(LibKey),
    Opaque(ItemKey),
}

/// One head, borrowed from where it is kept, as the encoder reads it.
#[derive(Clone, Copy)]
pub enum HeadRef<'h, 'n> {
    /// A fn, a const (a fn of no inputs) or a static (`static_` its mutability), with its
    /// where-clauses and its regions (form 22; `None` when the store filed none), and its
    /// signature's written types that name nothing (`misses`, each the error type in `head`:
    /// the fn's own body check says them as E0412, front2 type_miss.rs [`HeadMiss`]).
    Fn { key: ItemKey, head: &'h FnHead<'n>, preds: Option<&'h Preds>, static_: Option<tc::Mutbl>, regions: Option<&'h FiledRegions>, misses: &'h [HeadMiss] },
    /// A member fn or constant whose signature was refused when its container was made
    /// (`Store::fn_gaps`, form 13): its why, so a body that uses it is refused for that reason
    /// and the container's other members stand.
    FnRefused { key: ItemKey, why: GapWhy<'h> },
    /// A struct, enum or union: its row, its parameters' defaults and const parameters, its
    /// where-clauses and lifetime part.
    Adt {
        key: LibKey,
        row: &'h AdtRow,
        defaults: &'h [Option<PTy>],
        const_params: &'h [(u32, PTy)],
        /// Its field defaults (`Store::field_defaults`): one per field, or empty when no
        /// field has one. Each default's own head is the fn record of its key.
        field_defaults: &'h [Option<ItemKey>],
        preds: Option<&'h Preds>,
        life: Option<Result<&'h AdtLife, LifeRefusal>>,
        /// Its variant count when it is a fieldless enum (`Maps::fieldless_enums`, form 9).
        fieldless: Option<u32>,
        /// Its regions (form 22): its fields' columns among them.
        regions: Option<&'h FiledRegions>,
    },
    /// A tuple struct's or variant's constructor fn, and its regions (form 22).
    Ctor { key: ItemKey, sig: &'h CtorSig, regions: Option<&'h FiledRegions> },
    /// A trait: its head, its members' part once made, its supertraits on `Self`, its const
    /// parameters and where-clauses.
    Trait {
        key: LibKey,
        head: &'h TraitHead,
        extra: Option<&'h TraitExtra>,
        supers: &'h [(LibKey, List)],
        super_lifetimes: Option<&'h SuperLifetimes>,
        const_params: &'h [(u32, PTy)],
        preds: Option<&'h Preds>,
        /// Its associated types' side rows (form 9), one per `head.assoc` name.
        assoc_side: AssocSides<'h, 'n>,
        /// Its lifetime part (form 10).
        life: Option<Result<&'h ContainerLife, LifeRefusal>>,
        /// Its regions (form 22).
        regions: Option<&'h FiledRegions>,
    },
    /// An impl: its header, its where-clauses, its members' frame (form 9), its lifetime
    /// part (form 10) and its regions (form 22).
    Impl {
        key: ItemKey,
        head: &'h ImplHead,
        preds: Option<&'h Preds>,
        frame: Option<&'h MemberFrame>,
        life: Option<Result<&'h ContainerLife, LifeRefusal>>,
        regions: Option<&'h FiledRegions>,
    },
    /// A type alias whose head was made; `slots` its type laid over its own lifetimes
    /// (`Maps::alias_slots`), `None` where its head laid none.
    Alias { key: LibKey, generics: u32, ty: PTy, defaults: &'h [Option<PTy>], const_params: &'h [(u32, PTy)], slots: Option<&'h AliasRegions>, bound: Option<blaze_effects::EffectSet> },
    /// A type alias whose head was refused: its why's text as the store keeps it
    /// (`Maps::alias_gaps`), as bytes (UTF-8, checked where it is filed: heads.rs `file_heads`).
    AliasRefused { key: LibKey, why: &'h [u8] },
    TraitAlias { key: LibKey, head: &'h TraitAliasHead },
    /// An `impl Trait` a fn's head made: its fn and index, its bounds (`Self` the opaque), its
    /// regions (form 22: its captured-lifetime count among them).
    Opaque { key: ItemKey, fn_: ItemKey, index: u32, preds: Option<&'h Preds>, regions: Option<&'h FiledRegions> },
}

/// One associated type's regions state in a trait record (form 37): absent until the trait's
/// members are made, else laid, softly refused, or its item head refused.
pub enum AssocRegions {
    None,
    Laid(FiledRegions),
    Unlaid(Unlaid),
    HeadRefused,
}

impl AssocRegions {
    pub fn as_ref(&self) -> AssocRegionsRef<'_> {
        match self {
            AssocRegions::None => AssocRegionsRef::None,
            AssocRegions::Laid(r) => AssocRegionsRef::Laid(r),
            AssocRegions::Unlaid(u) => AssocRegionsRef::Unlaid(*u),
            AssocRegions::HeadRefused => AssocRegionsRef::HeadRefused,
        }
    }
}

/// Borrowed form of [`AssocRegions`].
#[derive(Clone, Copy)]
pub enum AssocRegionsRef<'h> {
    None,
    Laid(&'h FiledRegions),
    Unlaid(Unlaid),
    HeadRefused,
}

/// One associated type's side rows of a trait (form 9): what the store files beside the trait's
/// members, by the trait and the name.
pub struct AssocSide {
    pub name: Name,
    /// Its own type and const parameter count (`Maps::assoc_generics`).
    pub generics: Option<u32>,
    /// Its outlives where clauses (`Maps::assoc_where`).
    pub where_: Option<AssocWhere>,
    /// Its own const parameters (`Maps::assoc_consts`).
    pub consts: Option<OwnedVec<'static, (u32, PTy)>>,
    /// Its item bounds (form 11: `type A: B;` and the implied `Sized`, `Self` the alias), filed
    /// by the trait's members under the associated type's own key (`Store::preds`); none until
    /// the members are made.
    pub bounds: Option<HeadPreds>,
    /// Its item-bound regions state (form 37), filed under the associated type's own key
    /// (`Store::regions`); `AssocRegions::None` until the members are made.
    pub regions: AssocRegions,
}

/// Where a trait's [`AssocSide`] rows are read from: the store's maps, or a decoded head's own.
#[derive(Clone, Copy)]
pub enum AssocSides<'h, 'n> {
    Store { store: &'h Store<'n>, trait_: LibKey },
    Rows(&'h [AssocSide]),
}

impl AssocSides<'_, '_> {
    /// `name`'s rows: its parameter count, outlives clauses and own const parameters.
    pub fn of(&self, name: Name) -> (Option<u32>, Option<AssocWhere>, Option<&[(u32, PTy)]>) {
        match *self {
            AssocSides::Store { store, trait_ } => (
                store.maps.assoc_generics.get(&(trait_, name)).copied(),
                store.maps.assoc_where.get(&(trait_, name)).copied(),
                store.maps.assoc_consts.get(&(trait_, name)).map(|c| &c[..]),
            ),
            AssocSides::Rows(rows) => match rows.iter().find(|r| r.name == name) {
                Some(r) => (r.generics, r.where_, r.consts.as_deref().map(CapVec::as_slice)),
                None => (None, None, None),
            },
        }
    }

    /// `name`'s item bounds (form 11), filed under its key (`item`, from the trait's members
    /// part) by the members' making.
    pub fn bounds(&self, name: Name, item: Option<ItemKey>) -> Option<&Preds> {
        match *self {
            AssocSides::Store { store, .. } => item.and_then(|k| store.preds.get(&k)),
            AssocSides::Rows(rows) => rows.iter().find(|r| r.name == name).and_then(|r| r.bounds.as_deref()),
        }
    }

    /// `name`'s item-bound regions state (form 37), filed under its key (`item`).
    pub fn regions(&self, name: Name, item: Option<ItemKey>) -> AssocRegionsRef<'_> {
        match *self {
            AssocSides::Store { store, .. } => match item {
                None => AssocRegionsRef::None,
                Some(k) => {
                    if let Some(r) = store.regions.made(k) {
                        AssocRegionsRef::Laid(r)
                    } else if let Some(u) = store.regions.unlaid_of(k) {
                        AssocRegionsRef::Unlaid(u)
                    } else if store.regions.is_refused(k) {
                        AssocRegionsRef::HeadRefused
                    } else {
                        AssocRegionsRef::None
                    }
                }
            },
            AssocSides::Rows(rows) => match rows.iter().find(|r| r.name == name) {
                Some(r) => r.regions.as_ref(),
                None => AssocRegionsRef::None,
            },
        }
    }
}

impl<'n> HeadRef<'_, 'n> {
    /// A fn head's text: what [`decode`] is handed back.
    pub fn text(&self) -> Option<&'n str> {
        match self {
            HeadRef::Fn { head, .. } => Some(head.text),
            HeadRef::FnRefused { .. } | HeadRef::Adt { .. } | HeadRef::Ctor { .. } | HeadRef::Trait { .. }
            | HeadRef::Impl { .. } | HeadRef::Alias { .. } | HeadRef::AliasRefused { .. } | HeadRef::TraitAlias { .. }
            | HeadRef::Opaque { .. } => None,
        }
    }
}

impl<'h> HeadRef<'h, '_> {
    /// The head's regions (form 22), when it has them; a kind that holds none has `None`.
    pub fn regions(&self) -> Option<&'h FiledRegions> {
        match *self {
            HeadRef::Fn { regions, .. }
            | HeadRef::Adt { regions, .. }
            | HeadRef::Ctor { regions, .. }
            | HeadRef::Trait { regions, .. }
            | HeadRef::Impl { regions, .. }
            | HeadRef::Opaque { regions, .. } => regions,
            HeadRef::FnRefused { .. } | HeadRef::Alias { .. } | HeadRef::AliasRefused { .. } | HeadRef::TraitAlias { .. } => None,
        }
    }

    /// Whether its kind holds regions (D148): such a head is recorded with them laid or
    /// refused by name, never with neither (front2 tables/head.rs form 11).
    pub fn holds_regions(&self) -> bool {
        match *self {
            HeadRef::Fn { .. } | HeadRef::Adt { .. } | HeadRef::Ctor { .. } | HeadRef::Trait { .. } | HeadRef::Impl { .. } | HeadRef::Opaque { .. } => true,
            HeadRef::FnRefused { .. } | HeadRef::Alias { .. } | HeadRef::AliasRefused { .. } | HeadRef::TraitAlias { .. } => false,
        }
    }
}

/// A decoded head's clauses, in its allocator: kept out of the frames that decode, match and
/// file heads, as [`FiledRegions`] is (a `Preds` is ~250 bytes, in five variants).
pub type HeadPreds = blaze_own::Box<Preds, Mem>;

/// Maximum stack footprint of a [`Head`] between `decode_retaining` and `file_frozen`.
/// Function metadata, clauses and regions grow independently behind allocator-owned boxes.
pub const HEAD_MOST: usize = 768;
const _: () = assert!(size_of::<Head<'static>>() <= HEAD_MOST);
const _: () = assert!(size_of::<blaze_own::Box<FnHead<'static>, Mem>>() <= 16);
const _: () = assert!(size_of::<Option<HeadPreds>>() <= 16);

/// One head, decoded: the store's own head types, so it is usable where a lowered one is.
pub enum Head<'n> {
    Fn { key: ItemKey, head: blaze_own::Box<FnHead<'n>, Mem>, preds: Option<HeadPreds>, static_: Option<tc::Mutbl>, regions: Option<FiledRegions>, misses: OwnedVec<'static, HeadMiss> },
    Adt {
        key: LibKey,
        row: AdtRow,
        defaults: OwnedVec<'static, Option<PTy>>,
        const_params: OwnedVec<'static, (u32, PTy)>,
        field_defaults: OwnedVec<'static, Option<ItemKey>>,
        preds: Option<HeadPreds>,
        life: Option<Result<AdtLife, LifeRefusal>>,
        fieldless: Option<u32>,
        regions: Option<FiledRegions>,
    },
    Ctor { key: ItemKey, sig: CtorSig, regions: Option<FiledRegions> },
    Trait {
        key: LibKey,
        head: TraitHead,
        extra: Option<TraitExtra>,
        supers: OwnedVec<'static, (LibKey, List)>,
        super_lifetimes: Option<SuperLifetimes>,
        const_params: OwnedVec<'static, (u32, PTy)>,
        preds: Option<HeadPreds>,
        assoc_side: OwnedVec<'static, AssocSide>,
        life: Option<Result<ContainerLife, LifeRefusal>>,
        regions: Option<FiledRegions>,
    },
    Impl {
        key: ItemKey,
        head: ImplHead,
        preds: Option<HeadPreds>,
        frame: Option<MemberFrame>,
        life: Option<Result<ContainerLife, LifeRefusal>>,
        regions: Option<FiledRegions>,
    },
    Alias { key: LibKey, generics: u32, ty: PTy, defaults: OwnedVec<'static, Option<PTy>>, const_params: OwnedVec<'static, (u32, PTy)>, slots: Option<AliasRegions>, bound: Option<blaze_effects::EffectSet> },
    /// Its why's text ([`HeadRef::AliasRefused`]).
    AliasRefused { key: LibKey, why: OwnedVec<'static, u8> },
    /// Its why's text ([`HeadRef::FnRefused`]).
    FnRefused { key: ItemKey, why: OwnedVec<'static, u8> },
    TraitAlias { key: LibKey, head: TraitAliasHead },
    Opaque { key: ItemKey, fn_: ItemKey, index: u32, preds: Option<HeadPreds>, regions: Option<FiledRegions> },
}

impl<'n> Head<'n> {
    /// The decoded head, borrowed as the encoder and [`same`] read one.
    pub fn as_ref(&self) -> HeadRef<'_, 'n> {
        match self {
            Head::Fn { key, head, preds, static_, regions, misses } => {
                HeadRef::Fn { key: *key, head, preds: preds.as_deref(), static_: *static_, regions: regions.as_ref(), misses: &misses[..] }
            }
            Head::Adt { key, row, defaults, const_params, field_defaults, preds, life, fieldless, regions } => HeadRef::Adt {
                key: *key,
                row,
                defaults: &defaults[..],
                const_params: &const_params[..],
                field_defaults: &field_defaults[..],
                preds: preds.as_deref(),
                life: life_ref(life),
                fieldless: *fieldless,
                regions: regions.as_ref(),
            },
            Head::Ctor { key, sig, regions } => HeadRef::Ctor { key: *key, sig, regions: regions.as_ref() },
            Head::Trait { key, head, extra, supers, super_lifetimes, const_params, preds, assoc_side, life, regions } => HeadRef::Trait {
                key: *key,
                head,
                extra: extra.as_ref(),
                supers: &supers[..],
                super_lifetimes: super_lifetimes.as_ref(),
                const_params: &const_params[..],
                preds: preds.as_deref(),
                assoc_side: AssocSides::Rows(&assoc_side[..]),
                life: life_ref(life),
                regions: regions.as_ref(),
            },
            Head::Impl { key, head, preds, frame, life, regions } => {
                HeadRef::Impl { key: *key, head, preds: preds.as_deref(), frame: frame.as_ref(), life: life_ref(life), regions: regions.as_ref() }
            }
            Head::Alias { key, generics, ty, defaults, const_params, slots, bound } => HeadRef::Alias {
                key: *key,
                generics: *generics,
                ty: *ty,
                defaults: &defaults[..],
                const_params: &const_params[..],
                slots: slots.as_ref(),
                bound: *bound,
            },
            Head::AliasRefused { key, why } => HeadRef::AliasRefused { key: *key, why: &why[..] },
            Head::FnRefused { key, why } => HeadRef::FnRefused { key: *key, why: GapWhy::Text(&why[..]) },
            Head::TraitAlias { key, head } => HeadRef::TraitAlias { key: *key, head },
            Head::Opaque { key, fn_, index, preds, regions } => {
                HeadRef::Opaque { key: *key, fn_: *fn_, index: *index, preds: preds.as_deref(), regions: regions.as_ref() }
            }
        }
    }

    /// Puts the regions read from the record's section on the head; a kind that holds none
    /// refuses them by name.
    fn set_regions(&mut self, filed: FiledRegions) -> Result<(), HeadRecordError> {
        match self {
            Head::Fn { regions, .. }
            | Head::Adt { regions, .. }
            | Head::Ctor { regions, .. }
            | Head::Trait { regions, .. }
            | Head::Impl { regions, .. }
            | Head::Opaque { regions, .. } => {
                *regions = Some(filed);
                Ok(())
            }
            Head::Alias { .. } | Head::AliasRefused { .. } | Head::FnRefused { .. } | Head::TraitAlias { .. } => {
                Err(E::Shape { what: "a regions section on a head kind that holds none (an alias, a trait alias or a refused head)" })
            }
        }
    }
}

/// Why a member's signature was refused ([`HeadRef::FnRefused`]): the store's own `Why` as it
/// filed it (`Store::fn_gaps`), or the text a record held. The record holds the text (the
/// `Why`'s `Debug`, as `Maps::alias_gaps` keeps an alias's), so two builders write equal bytes.
#[derive(Clone, Copy)]
pub enum GapWhy<'h> {
    Made(&'h super::types::Why),
    Text(&'h [u8]),
}

impl GapWhy<'_> {
    /// Its text, written directly into `out` with zero `Global` allocation (a `Why` by its
    /// `Debug`, a record's as held).
    fn write_into(self, out: &mut RecordBytes<'_>) -> core::fmt::Result {
        struct BytesWrite<'a, 'b>(&'a mut RecordBytes<'b>);
        impl core::fmt::Write for BytesWrite<'_, '_> {
            fn write_str(&mut self, s: &str) -> core::fmt::Result {
                self.0.extend_from_slice(s.as_bytes());
                Ok(())
            }
        }
        match self {
            GapWhy::Text(text) => {
                out.extend_from_slice(text);
                Ok(())
            }
            GapWhy::Made(why) => core::fmt::Write::write_fmt(&mut BytesWrite(out), format_args!("{why:?}")),
        }
    }

    /// Whether two say the same text, without allocating on `Global`.
    fn same(self, other: GapWhy<'_>) -> bool {
        struct TextMatch<'a> {
            rest: &'a [u8],
            matched: bool,
        }
        impl core::fmt::Write for TextMatch<'_> {
            fn write_str(&mut self, s: &str) -> core::fmt::Result {
                if !self.matched {
                    return Ok(());
                }
                match self.rest.strip_prefix(s.as_bytes()) {
                    Some(tail) => self.rest = tail,
                    None => self.matched = false,
                }
                Ok(())
            }
        }
        let matches_text = |why: &super::types::Why, text: &[u8]| -> bool {
            let mut m = TextMatch { rest: text, matched: true };
            core::fmt::Write::write_fmt(&mut m, format_args!("{why:?}")).is_ok()
                && m.matched && m.rest.is_empty()
        };
        match (self, other) {
            (GapWhy::Text(a), GapWhy::Text(b)) => a == b,
            (GapWhy::Made(a), GapWhy::Made(b)) => blaze_mem::frame::task(blaze_mem::Tag::Parse, |frame| {
                let mut buf = blaze_own::String::new_in(frame);
                core::fmt::Write::write_fmt(&mut buf, format_args!("{a:?}")).is_ok()
                    && matches_text(b, buf.as_bytes())
            }),
            (GapWhy::Made(why), GapWhy::Text(text)) | (GapWhy::Text(text), GapWhy::Made(why)) => matches_text(why, text),
        }
    }
}

/// A kept lifetime part, borrowed.
fn life_ref<T>(l: &Option<Result<T, LifeRefusal>>) -> Option<Result<&T, LifeRefusal>> {
    l.as_ref().map(|r| r.as_ref().map_err(|w| *w))
}

/// Every head the store has made, by where it is filed, sorted (no map order leaves here).
pub fn heads_in<'a>(store: &Store<'_>, alloc: Alloc<'a>) -> OwnedVec<'a, HeadAt> {
    let mut out = OwnedVec::new_in(alloc);
    for &k in store.fns.keys() {
        out.push_in(HeadAt::Fn(k));
    }
    for &k in store.maps.generics.keys() {
        if store.adts.contains_key(&checker_of(k)) {
            out.push_in(HeadAt::Adt(k));
        }
    }
    for &k in store.ctors.keys() {
        out.push_in(HeadAt::Ctor(k));
    }
    for &k in store.maps.traits.keys() {
        out.push_in(HeadAt::Trait(k));
    }
    for &k in store.impls.keys() {
        out.push_in(HeadAt::Impl(k));
    }
    for &k in store.maps.aliases.keys() {
        out.push_in(HeadAt::Alias(k));
    }
    for &k in store.maps.trait_aliases.keys() {
        out.push_in(HeadAt::TraitAlias(k));
    }
    for &k in store.opaques.keys() {
        out.push_in(HeadAt::Opaque(k));
    }
    out.sort_unstable();
    out
}

/// The head filed at `at`, borrowed from the store, with the lifetime part the store made or
/// filed for it (lifetimes.rs `Store::make_lives`; `None` when never made) and the regions its
/// lowering filed (`Store::regions`, form 22; `None` when none were filed).
pub fn from_store<'h, 'n>(store: &'h Store<'n>, at: HeadAt) -> Result<HeadRef<'h, 'n>, HeadRecordError> {
    let none = || E::NotMade { at: Box::new(at) };
    let regions = store.regions.made(regions_key(at));
    let lives = store.lives_of(at);
    let adt_life = match lives {
        Some(LifeOf::Adt(l)) => Some(l),
        None | Some(LifeOf::Container(_) | LifeOf::Fn(_)) => None,
    };
    let container_life = match lives {
        Some(LifeOf::Container(l)) => Some(l),
        None | Some(LifeOf::Adt(_) | LifeOf::Fn(_)) => None,
    };
    Ok(match at {
        HeadAt::Fn(k) => {
            // A member refused alone (`Store::member_fn_head`): its why (form 13).
            if let (None, Some(why)) = (store.fns.get(&k), store.fn_gaps.get(&k)) {
                return Ok(HeadRef::FnRefused { key: k, why: GapWhy::Made(why) });
            }
            let head = store.fns.get(&k).ok_or_else(none)?;
            let misses = store.type_misses.get(&k).map_or(&[][..], |m| &m[..]);
            HeadRef::Fn { key: k, head, preds: store.preds.get(&k), static_: store.statics.get(&k).copied(), regions, misses }
        }
        HeadAt::Adt(lib) => {
            let ck = checker_of(lib);
            let row = store.adts.get(&ck).ok_or_else(none)?;
            let defaults = store.maps.generics.get(&lib).map_or(&[][..], |(_, d)| &d[..]);
            let const_params = store.maps.const_params.get(&lib).map_or(&[][..], |c| &c[..]);
            // Made with the row (`Store::adt`): a row without it is not this store's own.
            let field_defaults = store.field_defaults.get(&ck).ok_or_else(none)?;
            let fieldless = store.maps.fieldless_enums.get(&ck).copied();
            HeadRef::Adt {
                key: lib,
                row,
                defaults,
                const_params,
                field_defaults: &field_defaults[..],
                preds: store.preds.get(&ck),
                life: adt_life,
                fieldless,
                regions,
            }
        }
        HeadAt::Ctor(k) => HeadRef::Ctor { key: k, sig: store.ctors.get(&k).ok_or_else(none)?, regions },
        HeadAt::Trait(lib) => {
            let ck = checker_of(lib);
            let head = store.maps.traits.get(&lib).ok_or_else(none)?;
            let supers = store.maps.supers.get(&lib).map_or(&[][..], |s| &s[..]);
            let const_params = store.maps.const_params.get(&lib).map_or(&[][..], |c| &c[..]);
            let assoc_side = AssocSides::Store { store, trait_: lib };
            let extra = store.trait_defs.probe(ck).loaded();
            // An associated type whose bounds were refused (`Store::trait_members` files the
            // why in `fn_gaps` under its key): its why is a `Why`, not a record.
            if extra.is_some_and(|x| x.assoc.iter().any(|a| store.fn_gaps.contains_key(&a.item))) {
                return Err(E::Unencoded { what: "an associated type whose bounds were refused (its why is a `Why`, not a record)" });
            }
            HeadRef::Trait {
                key: lib,
                head,
                extra,
                supers,
                super_lifetimes: store.maps.super_lifetimes.get(&lib),
                const_params,
                preds: store.preds.get(&ck),
                assoc_side,
                life: container_life,
                regions,
            }
        }
        HeadAt::Impl(k) => HeadRef::Impl {
            key: k,
            head: store.impls.get(&k).ok_or_else(none)?,
            preds: store.preds.get(&k),
            frame: store.member_frame(k),
            life: container_life,
            regions,
        },
        HeadAt::Alias(lib) => {
            let Some((generics, ty)) = *store.maps.aliases.get(&lib).ok_or_else(none)? else {
                // Refused: the store keeps its why's text beside it (`Store::step`, `AliasGap`).
                let gap = store.maps.alias_gaps.get(&lib).ok_or_else(none)?;
                return Ok(HeadRef::AliasRefused { key: lib, why: gap.text.as_bytes() });
            };
            let defaults = store.maps.alias_defaults.get(&lib).map_or(&[][..], |d| &d[..]);
            let const_params = store.maps.const_params.get(&lib).map_or(&[][..], |c| &c[..]);
            HeadRef::Alias {
                key: lib, generics, ty, defaults, const_params,
                slots: store.maps.alias_slots.get(&lib),
                bound: store.maps.alias_effects.get(&lib).copied(),
            }
        }
        HeadAt::TraitAlias(lib) => HeadRef::TraitAlias { key: lib, head: store.maps.trait_aliases.get(&lib).ok_or_else(none)? },
        HeadAt::Opaque(k) => {
            let &(fn_, index) = store.opaques.get(&k).ok_or_else(none)?;
            HeadRef::Opaque { key: k, fn_, index, preds: store.preds.get(&k), regions }
        }
    })
}

/// An ADT's lifetime part, copied into `alloc`.
pub fn copy_adt_life(l: &AdtLife, alloc: Mem) -> AdtLife {
    AdtLife {
        lifetimes: l.lifetimes,
        variances: OwnedVec::from_slice_in(&l.variances, alloc),
        bounds: OwnedVec::from_slice_in(&l.bounds, alloc),
        fields: OwnedVec::from_slice_in(&l.fields, alloc),
        field_ends: OwnedVec::from_slice_in(&l.field_ends, alloc),
    }
}

// ---------------------------------------------------------------------------------------------
// Writing.

/// Whether two `Self`s are one, their lists compared by `l` ([`same`]).
fn self_same(a: SelfTy, b: SelfTy, l: &impl Fn(List, List) -> bool) -> bool {
    match (a, b) {
        (SelfTy::None, SelfTy::None) => true,
        (SelfTy::Trait(x), SelfTy::Trait(y)) => x == y,
        (SelfTy::Ty(x, None), SelfTy::Ty(y, None)) => x == y,
        (SelfTy::Ty(x, Some((t1, a1))), SelfTy::Ty(y, Some((t2, a2)))) => x == y && t1 == t2 && l(a1, a2),
        (SelfTy::None, SelfTy::Trait(_) | SelfTy::Ty(..))
        | (SelfTy::Trait(_), SelfTy::None | SelfTy::Ty(..))
        | (SelfTy::Ty(..), SelfTy::None | SelfTy::Trait(_))
        | (SelfTy::Ty(_, None), SelfTy::Ty(_, Some(_)))
        | (SelfTy::Ty(_, Some(_)), SelfTy::Ty(_, None)) => false,
    }
}

/// A head with no opaque references as a record. To encode the terms of a stored head
/// together with their defining cells, use [`encode_with_origins`].
pub fn encode<'b>(head: HeadRef<'_, '_>, tys: PTys<'_>, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, HeadRecordError> {
    encode_with_origins(head, tys, alloc, &missing_origin)
}

fn missing_origin(key: ItemKey) -> Result<OpaqueOrigin, E> {
    Err(E::MissingOpaqueOrigin { key })
}

/// Encode a stored head, resolving only opaque terms reached by its type walk.
pub fn encode_with_origins<'b>(
    head: HeadRef<'_, '_>, tys: PTys<'_>, alloc: Alloc<'b>,
    origin: &dyn Fn(ItemKey) -> Result<OpaqueOrigin, HeadRecordError>,
) -> Result<RecordBytes<'b>, HeadRecordError> {
    encode_with(head, tys, alloc, Text::Kept, Parts::WithRegions, origin)
}

/// What a head's READERS compare (the drive's `Signature` out, head_digest.rs `want_digest`):
/// [`digest`] of `head`'s record with a fn's text slot (its length and digest) zeroed, so the
/// out holds what the head MEANS (its terms, keys, names, counts and flags) and nothing of how
/// it is spelled. A fn's text is its whole item, spacing, comments and body included: it is in
/// the record only so [`decode`] can check the text it is handed (the body is lowered from
/// it). Callers depend on the parameter names, encoded separately without source offsets.
/// The function's own body record is keyed by the complete text.
/// (Before: a reformat of `fn f( _x : u8 )` moved every reader of `f`, blaze-cli test
/// `a_signature_edit_makes_its_head_and_its_readers_only`, 2026-11-17.) Never decoded.
///
/// The ERASED digest (form 22): the regions section is left out too, so a lifetime-only edit of
/// a signature (`-> &'a u8` to `-> &'b u8`) moves no reader that checks types; the borrow
/// verdict reads [`regions_digest`] beside it.
pub fn reader_digest(head: HeadRef<'_, '_>, tys: PTys<'_>, alloc: Alloc<'_>) -> Result<ContentId, HeadRecordError> {
    reader_digest_with_origins(head, tys, alloc, &missing_origin)
}

/// The semantic digest over the same types and defining cells as the record writer.
pub fn reader_digest_with_origins(
    head: HeadRef<'_, '_>, tys: PTys<'_>, alloc: Alloc<'_>,
    origin: &dyn Fn(ItemKey) -> Result<OpaqueOrigin, HeadRecordError>,
) -> Result<ContentId, HeadRecordError> {
    let bytes = encode_with(head, tys, alloc, Text::Zeroed, Parts::Erased, origin)?;
    Ok(digest(&bytes))
}

/// The REGIONS digest (form 22, D148): [`reader_digest`]'s bytes with the head's regions
/// section kept, under its own domain. A lifetime-only edit moves it and not the erased digest;
/// any edit that moves the erased digest moves it too (it holds every byte that one does), so
/// a reader keyed by it alone never misses a type change. Read by the borrow verdict; type
/// checks read the erased digest. Never decoded.
pub fn regions_digest(head: HeadRef<'_, '_>, tys: PTys<'_>, alloc: Alloc<'_>) -> Result<ContentId, HeadRecordError> {
    regions_digest_with_origins(head, tys, alloc, &missing_origin)
}

/// [`regions_digest`] over the same types and defining cells as the record writer.
pub fn regions_digest_with_origins(
    head: HeadRef<'_, '_>, tys: PTys<'_>, alloc: Alloc<'_>,
    origin: &dyn Fn(ItemKey) -> Result<OpaqueOrigin, HeadRecordError>,
) -> Result<ContentId, HeadRecordError> {
    let bytes = encode_with(head, tys, alloc, Text::Zeroed, Parts::WithRegions, origin)?;
    Ok(ContentId::of(REGIONS_DOMAIN, &bytes))
}

/// Whether a record holds the head's regions section (the record itself, the regions digest)
/// or leaves it out (the erased digest).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Parts {
    WithRegions,
    Erased,
}

/// Whether a fn's text slot holds its text's length and digest, or zeros of the same width.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Text {
    Kept,
    Zeroed,
    /// In-process store-to-store transfer: preserves `text_prefix` mode and length without
    /// hashing fn text with BLAKE3 (never persisted).
    InProcess,
}

/// Read a record prefix and the remaining bytes only when the prefix is complete.
fn split_bytes(bytes: &[u8], len: usize) -> Option<(&[u8], &[u8])> {
    (len <= bytes.len()).then(|| bytes.split_at(len))
}

/// A prefix ends immediately before the body delimiter recorded by the parser. A static's
/// text digest includes the equals sign to distinguish it from a function prefix.
fn fn_record_text(text: &str, prefix: Option<u32>) -> Option<&[u8]> {
    let bytes = text.as_bytes();
    match prefix {
        None => Some(bytes),
        Some(end) => {
            let (signature, body) = split_bytes(bytes, usize::try_from(end).ok()?)?;
            match body.first() {
                Some(b'{') => Some(signature),
                Some(b'=') => bytes.get(..signature.len() + 1),
                None | Some(_) => None,
            }
        }
    }
}

/// Reusable scratch buffers for encoding one or more heads with [`encode_with_digests_into`].
pub struct EncodeScratch<'b> {
    terms: RecordBytes<'b>,
    body: RecordBytes<'b>,
    seen: Guarded<'b, Map<PTy, u32>>,
    stack: Guarded<'b, CapVec<(PTy, bool)>>,
    kids: Guarded<'b, CapVec<PTy>>,
    zero_ranges: Guarded<'b, CapVec<(usize, usize)>>,
    erased_skip_ranges: Guarded<'b, CapVec<(usize, usize)>>,
}

impl<'b> EncodeScratch<'b> {
    pub fn new_in(alloc: Alloc<'b>) -> EncodeScratch<'b> {
        EncodeScratch {
            terms: RecordBytes::new_in(alloc),
            body: RecordBytes::new_in(alloc),
            seen: guard(Map::new(), alloc),
            stack: guard(CapVec::new(), alloc),
            kids: guard(CapVec::new(), alloc),
            zero_ranges: guard(CapVec::new(), alloc),
            erased_skip_ranges: guard(CapVec::new(), alloc),
        }
    }

    fn clear(&mut self) {
        self.terms.clear();
        self.body.clear();
        self.seen.0.clear();
        self.stack.0.clear();
        self.kids.0.clear();
        self.zero_ranges.0.clear();
        self.erased_skip_ranges.0.clear();
    }
}

/// Hash `body` while replacing byte intervals in `zeros` with `0u8` and omitting byte intervals
/// in `skips`. Both slices must be sorted, non-overlapping, and contained within `0..body.len()`.
fn hash_body_with_edits(h: &mut blaze_ids::Hasher, body: &[u8], zeros: &[(usize, usize)], skips: &[(usize, usize)]) {
    const ZEROS: [u8; 64] = [0u8; 64];
    let mut pos = 0usize;
    let mut zi = 0usize;
    let mut si = 0usize;
    loop {
        let next = match (zeros.get(zi).copied(), skips.get(si).copied()) {
            (Some(z), Some(sk)) if z.0 <= sk.0 => {
                zi += 1;
                (true, z)
            }
            (Some(z), None) => {
                zi += 1;
                (true, z)
            }
            (_, Some(sk)) => {
                si += 1;
                (false, sk)
            }
            (None, None) => break,
        };
        let (is_zero, (s, e)) = next;
        if s > pos {
            if let Some(slice) = body.get(pos..s) {
                h.update(slice);
            }
        }
        if is_zero {
            let mut rem = e.saturating_sub(s);
            while rem > 0 {
                let n = rem.min(ZEROS.len());
                if let Some(zslice) = ZEROS.get(..n) {
                    h.update(zslice);
                }
                rem -= n;
            }
        }
        pos = e;
    }
    if let Some(tail) = body.get(pos..) {
        if !tail.is_empty() {
            h.update(tail);
        }
    }
}

/// Single-pass equivalent of [`encode_with_origins`], [`reader_digest_with_origins`], and
/// [`regions_digest_with_origins`]: appends the encoded record bytes directly into `out`, reuses
/// `scratch` across heads, and returns `(reader_digest, regions_digest)`.
pub fn encode_with_digests_into<'b>(
    head: HeadRef<'_, '_>,
    tys: PTys<'_>,
    origin: &dyn Fn(ItemKey) -> Result<OpaqueOrigin, HeadRecordError>,
    scratch: &mut EncodeScratch<'b>,
    out: &mut RecordBytes<'_>,
) -> Result<(ContentId, ContentId), HeadRecordError> {
    if let Some(r) = head.regions() {
        regions_fit_head(head, r.regions(), tys)?;
    }
    let meta = encode_into_scratch(head, tys, Text::Kept, Parts::WithRegions, origin, scratch)?;
    let [m0, m1, m2, m3] = MAGIC;
    let [v0, v1, v2, v3] = VERSION.to_le_bytes();
    let header_end = [m0, m1, m2, m3, v0, v1, v2, v3, meta.kind];
    let count_le = meta.count.to_le_bytes();
    out.reserve(header_end.len() + count_le.len() + scratch.terms.len() + scratch.body.len());
    out.extend_from_slice(&header_end);
    out.extend_from_slice(&count_le);
    out.extend_from_slice(&scratch.terms);
    out.extend_from_slice(&scratch.body);

    let mut rh = blaze_ids::Hasher::new(REGIONS_DOMAIN);
    rh.update(&header_end);
    rh.update(&count_le);
    rh.update(&scratch.terms);
    hash_body_with_edits(&mut rh, &scratch.body, scratch.zero_ranges.0.as_slice(), &[]);
    let regions = rh.finish();

    let meaning = if !meta.trait_had_laid_assoc {
        let mut mh = blaze_ids::Hasher::new(DIGEST_DOMAIN);
        mh.update(&header_end);
        mh.update(&meta.erased_count.to_le_bytes());
        if let Some(terms_slice) = scratch.terms.get(..meta.erased_terms_len) {
            mh.update(terms_slice);
        }
        if let Some(body_slice) = scratch.body.get(..meta.erased_body_len) {
            hash_body_with_edits(&mut mh, body_slice, scratch.zero_ranges.0.as_slice(), scratch.erased_skip_ranges.0.as_slice());
        }
        mh.finish()
    } else {
        let erased = encode_into_scratch(head, tys, Text::Zeroed, Parts::Erased, origin, scratch)?;
        let mut mh = blaze_ids::Hasher::new(DIGEST_DOMAIN);
        mh.update(&header_end);
        mh.update(&erased.count.to_le_bytes());
        mh.update(&scratch.terms);
        mh.update(&scratch.body);
        mh.finish()
    };

    Ok((meaning, regions))
}

/// Fast in-process head transfer encoding: writes a complete `BZHD` record into `out` reusing
/// `scratch` with `Text::InProcess` and zero BLAKE3 digest computations (`TEXT_DOMAIN`,
/// `REGIONS_DOMAIN`, `DIGEST_DOMAIN`). Never persisted to CAS; paired with
/// [`decode_with_origins_boxed_inline_verified`] in the same process over the same `NamesSource`.
pub(crate) fn encode_in_process_into<'b>(
    head: HeadRef<'_, '_>,
    tys: PTys<'_>,
    origin: &dyn Fn(ItemKey) -> Result<OpaqueOrigin, HeadRecordError>,
    scratch: &mut EncodeScratch<'b>,
    out: &mut RecordBytes<'_>,
) -> Result<(), HeadRecordError> {
    let meta = encode_into_scratch(head, tys, Text::InProcess, Parts::WithRegions, origin, scratch)?;
    let [m0, m1, m2, m3] = MAGIC;
    let [v0, v1, v2, v3] = VERSION.to_le_bytes();
    let header_end = [m0, m1, m2, m3, v0, v1, v2, v3, meta.kind];
    let count_le = meta.count.to_le_bytes();
    out.clear();
    out.reserve(header_end.len() + count_le.len() + scratch.terms.len() + scratch.body.len());
    out.extend_from_slice(&header_end);
    out.extend_from_slice(&count_le);
    out.extend_from_slice(&scratch.terms);
    out.extend_from_slice(&scratch.body);
    Ok(())
}

struct EncodedMeta {
    kind: u8,
    count: u32,
    erased_count: u32,
    erased_terms_len: usize,
    erased_body_len: usize,
    trait_had_laid_assoc: bool,
}

fn encode_with<'b>(
    head: HeadRef<'_, '_>, tys: PTys<'_>, alloc: Alloc<'b>, slot: Text, parts: Parts, origin: &dyn Fn(ItemKey) -> Result<OpaqueOrigin, E>,
) -> Result<RecordBytes<'b>, HeadRecordError> {
    // A section that does not lie over its head is the producer's bug, refused before any
    // byte is written (the reader checks the same at open).
    if let Some(r) = head.regions() {
        regions_fit_head(head, r.regions(), tys)?;
    }
    let mut scratch = EncodeScratch::new_in(alloc);
    let meta = encode_into_scratch(head, tys, slot, parts, origin, &mut scratch)?;
    let mut out = RecordBytes::with_capacity_in(13 + scratch.terms.len() + scratch.body.len(), alloc);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.push(meta.kind);
    out.extend_from_slice(&meta.count.to_le_bytes());
    out.extend_from_slice(&scratch.terms);
    out.extend_from_slice(&scratch.body);
    Ok(out)
}

fn encode_into_scratch<'b>(
    head: HeadRef<'_, '_>,
    tys: PTys<'_>,
    slot: Text,
    parts: Parts,
    origin: &dyn Fn(ItemKey) -> Result<OpaqueOrigin, E>,
    scratch: &mut EncodeScratch<'b>,
) -> Result<EncodedMeta, HeadRecordError> {
    scratch.clear();
    let alloc = *scratch.body.allocator();
    let mut o = Out {
        tys,
        parts,
        origin,
        terms: &mut scratch.terms,
        body: &mut scratch.body,
        alloc,
        seen: &mut scratch.seen.0,
        count: 0,
        stack: &mut scratch.stack.0,
        kids: &mut scratch.kids.0,
        zero_ranges: &mut scratch.zero_ranges.0,
        erased_skip_ranges: &mut scratch.erased_skip_ranges.0,
    };
    let mut trait_had_laid_assoc = false;
    let kind = match head {
        HeadRef::Fn { key, head, preds, static_, regions: _, misses } => {
            validate_signature_columns(head, tys)?;
            o.tkey(key);
            o.terms.extend_from_slice(&head.authority.effects().to_bytes());
            let using_params = head.authority.using_params();
            let count = blaze_own::blaze_int::len32(using_params.len())
                .map_err(|cause| E::table(tc::CheckError::Limit(tc::Limit::Narrowed(cause))))?;
            o.t32(count);
            for up in using_params {
                o.terms.extend_from_slice(&up.name.0.to_le_bytes());
                o.t8(mutbl_tag(up.mutbl));
                o.t32(up.param_index);
            }
            if head.text_inline {
                let text = head.text.as_bytes();
                let len = u32::try_from(text.len()).map_err(|_| E::TooBig { what: "a synthetic fn's text" })?;
                o.byte(2);
                o.u32(len);
                o.body.extend_from_slice(text);
            } else {
                match slot {
                    Text::Kept => {
                        let text = fn_record_text(head.text, head.text_prefix).ok_or(E::Shape { what: "a text prefix must end at the function body or static initializer" })?;
                        let len = match head.text_prefix {
                            Some(end) => end,
                            None => u32::try_from(text.len()).map_err(|_| E::TooBig { what: "a fn's text" })?,
                        };
                        let z_start = o.body.len();
                        o.byte(u8::from(head.text_prefix.is_some()));
                        o.u32(len);
                        o.body.extend_from_slice(&ContentId::of(TEXT_DOMAIN, text).0);
                        o.zero_range(z_start);
                    }
                    Text::Zeroed => {
                        o.byte(0);
                        o.u32(0);
                        o.body.extend_from_slice(&[0; 32]);
                    }
                    Text::InProcess => {
                        o.byte(u8::from(head.text_prefix.is_some()));
                        let len = match head.text_prefix {
                            Some(end) => end,
                            None => u32::try_from(head.text.len()).map_err(|_| E::TooBig { what: "a fn's text" })?,
                        };
                        o.u32(len);
                        o.body.extend_from_slice(&[0; 32]);
                    }
                }
            }
            o.lib(head.lib);
            o.opt(head.container, |o, k| {
                o.key(k);
                Ok(())
            })?;
            o.u32(head.parent);
            o.u32(head.own);
            o.u32(head.declared);
            o.flag(head.self_param);
            o.byte(head.header.bits());
            o.tys_of(&head.inputs, "a fn's inputs")?;
            for &name in &head.input_names {
                o.opt(name, |o, name| {
                    o.name(name);
                    Ok(())
                })?;
            }
            for &flag in &head.positional_opt_out {
                o.flag(flag);
            }
            o.fn_contracts(head)?;
            o.ty(head.output)?;
            o.flag(head.has_body);
            o.flag(head.c_variadic);
            o.body.extend_from_slice(&head.qualifiers.bits().to_le_bytes());
            o.opt(head.const_unstable.as_ref(), |o, u| {
                o.text(&u.feature, "a fn's `rustc_const_unstable` feature")?;
                o.opt(u.implied_by.as_deref(), |o, by| o.text(by, "a fn's `rustc_const_unstable` `implied_by`"))
            })?;
            o.count(head.allow_const_fn_unstable.len(), "a fn's `rustc_allow_const_fn_unstable` features")?;
            for &feat in &head.allow_const_fn_unstable {
                o.name(feat);
            }
            o.body.extend_from_slice(&head.cost.bits().to_le_bytes());
            o.opt(head.authority.open_effect_base(), |o, base| {
                o.body.extend_from_slice(&base.bits().to_le_bytes());
                Ok(())
            })?;
            o.body.extend_from_slice(&head.linear_type_params.to_le_bytes());
            o.body.extend_from_slice(&head.consumes_params.to_le_bytes());
            o.count(head.param_views.len(), "a fn's parameter views")?;
            for &(idx, view) in &head.param_views {
                o.body.extend_from_slice(&idx.to_le_bytes());
                o.body.extend_from_slice(&view.to_bytes());
            }
            o.count(head.fn_ptr_effects.len(), "a fn's pointer effect bounds")?;
            for &(idx, bound) in &head.fn_ptr_effects {
                o.u32(idx);
                o.body.extend_from_slice(&bound.bits().to_le_bytes());
            }
            o.count(head.effect_type_params.len(), "a fn's type-parameter effect bounds")?;
            for &(idx, row) in &head.effect_type_params {
                o.u32(idx);
                o.body.extend_from_slice(&row.to_bytes());
            }
            o.count(head.legacy_const_generics.len(), "a fn's legacy const generic positions")?;
            for &k in &head.legacy_const_generics {
                o.u32(k);
            }
            o.flag(head.authority.explicit_empty_using());
            o.count(head.return_regions.len(), "a fn's return region annotations")?;
            for &reg in &head.return_regions {
                o.name(reg);
            }
            o.count(head.param_regions.len(), "a fn's parameter region annotations")?;
            for &(idx, reg) in &head.param_regions {
                o.u32(idx);
                o.name(reg);
            }
            o.lib(head.module);
            o.scope(&head.params, &head.consts, &head.bounds, head.self_)?;
            o.named_tys(&head.self_assoc, "a fn's `Self` associated types")?;
            o.opt(preds, |o, p| o.preds(p))?;
            o.opt(static_, |o, m| {
                o.byte(mutbl_tag(m));
                Ok(())
            })?;
            // The signature's E0412s and E0405s, in text order: item-relative
            // ranges and the words (type_miss.rs, from the names alone: deterministic).
            o.count(misses.len(), "a fn's signature misses")?;
            for m in misses {
                o.u32(m.at.start);
                o.u32(m.at.end);
                o.count(m.words.len(), "a signature miss's words")?;
                o.body.extend_from_slice(m.words.as_bytes());
                // What it failed to name: 0 a type (E0412), 1 a bound's trait (E0405).
                o.byte(match m.of {
                    MissOf::Type => 0,
                    MissOf::Trait => 1,
                    MissOf::ViewField => 2,
                });
            }
            K_FN
        }
        HeadRef::Adt { key, row, defaults, const_params, field_defaults, preds, life, fieldless, regions: _ } => {
            row.validate_variant_keys(checker_of(key), alloc).map_err(|what| E::Shape { what })?;
            o.lib(key);
            o.byte(match row.kind {
                tc::AdtKind::Struct => 0,
                tc::AdtKind::Enum => 1,
                tc::AdtKind::Union => 2,
            });
            o.u32(row.generics);
            o.count(row.declared_variance.len(), "an ADT's declared variances")?;
            for variance in row.declared_variance.iter() {
                use blaze_zir::TypeParamVariance;
                o.byte(match variance {
                    TypeParamVariance::Inferred => 0,
                    TypeParamVariance::Covariant => 1,
                    TypeParamVariance::Contravariant => 2,
                    TypeParamVariance::Invariant => 3,
                });
            }
            o.count(row.variants.len(), "an ADT's variants")?;
            for (v, &marked) in row.variants.iter().zip(row.variant_non_exhaustive.iter()) {
                o.key(v.key);
                o.name(v.name);
                o.byte(match v.ctor {
                    tc::CtorKind::Braces => 0,
                    tc::CtorKind::Tuple => 1,
                    tc::CtorKind::Unit => 2,
                });
                o.flag(v.is_cold);
                o.flag(marked);
                o.u32(v.fields.start);
                o.u32(v.fields.len);
            }
            o.count(row.fields.len(), "an ADT's fields")?;
            for f in &row.fields {
                o.name(f.name);
                o.ty(f.ty)?;
            }
            o.count(row.field_vis.len(), "an ADT's field visibilities")?;
            for &vis in &row.field_vis {
                o.byte(vis.byte());
            }
            o.repr(crate::front_words::check_repr(row.repr).map_err(|what| E::Shape { what })?);
            o.opt(row.valid.start, |o, s| {
                o.body.extend_from_slice(&s.to_le_bytes());
                Ok(())
            })?;
            o.opt(row.valid.end, |o, s| {
                o.body.extend_from_slice(&s.to_le_bytes());
                Ok(())
            })?;
            o.flag(row.args);
            o.flag(row.capability);
            o.flag(row.handle);
            o.flag(row.sans_io);
            o.flag(row.coarse_key);
            o.flag(row.pod);
            o.flag(row.zeroable);
            o.flag(row.immovable);
            o.flag(row.reflect);
            o.flag(row.soa);
            o.flag(row.non_exhaustive);
            o.byte(row.linear.byte());
            o.coherence_marks(row.marks);
            o.flag(row.always_sized);
            o.u32(row.lifetimes);
            o.field_regions(row)?;
            o.count(row.discrs.len(), "an enum's discriminants")?;
            for &d in &row.discrs {
                o.body.extend_from_slice(&d.to_le_bytes());
            }
            o.defaults(defaults)?;
            o.const_params(const_params)?;
            // Its field defaults (form 8): one optional key per field, or none at all.
            o.count(field_defaults.len(), "an ADT's field defaults")?;
            for &d in field_defaults {
                o.opt(d, |o, k| {
                    o.key(k);
                    Ok(())
                })?;
            }
            o.opt(preds, |o, p| o.preds(p))?;
            o.life(life, slot, |o, l| {
                if l.lifetimes != row.lifetimes {
                    return Err(E::Shape { what: "an ADT's lifetime analysis disagrees with its declared arity" });
                }
                o.count(l.variances.len(), "an ADT's variances")?;
                for v in l.variances.iter() {
                    o.byte(match v.variance {
                        Variance::Co => 0,
                        Variance::Contra => 1,
                        Variance::In => 2,
                    });
                    o.flag(v.computed);
                }
                o.region_pairs(&l.bounds, "an ADT's lifetime bounds")?;
                o.regions(&l.fields, "an ADT's field regions")?;
                o.u32s(&l.field_ends, "an ADT's field region ends")
            })?;
            o.opt(fieldless, |o, n| {
                o.u32(n);
                Ok(())
            })?;
            K_ADT
        }
        HeadRef::Ctor { key, sig, regions: _ } => {
            o.key(key);
            o.key(sig.adt);
            o.u32(sig.generics);
            o.tys_of(&sig.inputs, "a constructor's inputs")?;
            o.ty(sig.output)?;
            K_CTOR
        }
        HeadRef::Trait { key, head, extra, supers, super_lifetimes, const_params, preds, assoc_side, life, regions: _ } => {
            o.lib(key);
            o.u32(head.generics);
            o.defaults(&head.defaults)?;
            o.count(head.assoc.len(), "a trait's associated types")?;
            for &n in &head.assoc {
                o.name(n);
            }
            o.named_keys(&head.fns, "a trait's fns")?;
            o.u32(head.flags.0);
            o.body.extend_from_slice(&head.linear_type_params.to_le_bytes());
            o.count(head.effect_type_params.len(), "a trait's type-parameter effect bounds")?;
            for &(idx, row) in &head.effect_type_params {
                o.u32(idx);
                o.body.extend_from_slice(&row.to_bytes());
            }
            o.coherence_marks(head.marks);
            o.flag(head.all_self_defaults);
            o.flag(head.capability);
            o.count(head.members.len(), "a trait's member facts")?;
            for m in &head.members {
                o.member(*m);
            }
            if o.parts == Parts::WithRegions {
                let s = o.body.len();
                o.u32s(&head.self_outlives_params, "a trait's `Self` outlives lifetime parameters")?;
                o.erased_skip_range(s);
            }
            o.opt(extra, |o, x| {
                o.clauses(&x.supertraits, "a trait's supertrait clauses")?;
                o.count(x.assoc.len(), "a trait's associated type rows")?;
                for a in &x.assoc {
                    o.name(a.name);
                    o.key(a.item);
                    o.opt(a.default, |o, t| o.ty(t))?;
                }
                o.named_keys(&x.consts, "a trait's associated constants")
            })?;
            o.lib_lists(supers, "a trait's supertraits")?;
            if o.parts == Parts::WithRegions {
                let s = o.body.len();
                o.opt(super_lifetimes, |o, sl| o.super_lifetimes(sl))?;
                o.erased_skip_range(s);
            }
            o.const_params(const_params)?;
            o.opt(preds, |o, p| o.preds(p))?;
            // Form 9: each associated type's side rows, in `head.assoc` order (written order).
            for &n in &head.assoc {
                let (generics, where_, consts) = assoc_side.of(n);
                o.opt(generics, |o, g| {
                    o.u32(g);
                    Ok(())
                })?;
                o.opt(where_, |o, w| {
                    o.count(w.outlives().len(), "an associated type's outlives clauses")?;
                    for c in w.outlives() {
                        match c.subject {
                            Outlived::SelfTy => o.byte(0),
                            Outlived::Type(t) => {
                                o.byte(1);
                                o.name(t);
                            }
                            Outlived::Lifetime(l) => {
                                o.byte(2);
                                o.name(l);
                            }
                        }
                        o.name(c.lifetime);
                    }
                    Ok(())
                })?;
                o.opt(consts, |o, c| o.const_params(c))?;
                // Form 11: its item bounds, by its key in the members part.
                let item = extra.and_then(|x| x.assoc.iter().find(|a| a.name == n)).map(|a| a.item);
                o.opt(assoc_side.bounds(n, item), |o, p| o.preds(p))?;
                // Form 37: its item-bound regions state (left out of the erased digest).
                if o.parts == Parts::WithRegions {
                    let s = o.body.len();
                    match assoc_side.regions(n, item) {
                        AssocRegionsRef::None => {
                            o.byte(0);
                            o.erased_skip_range(s);
                        }
                        AssocRegionsRef::Laid(r) => {
                            trait_had_laid_assoc = true;
                            o.byte(1);
                            o.regions_section(r)?;
                        }
                        AssocRegionsRef::Unlaid(u) => {
                            o.byte(2);
                            o.byte(u.byte());
                            o.body.extend_from_slice(&u.detail());
                            o.erased_skip_range(s);
                        }
                        AssocRegionsRef::HeadRefused => {
                            o.byte(3);
                            o.erased_skip_range(s);
                        }
                    }
                }
            }
            o.container_life(life, slot)?;
            K_TRAIT
        }
        HeadRef::Impl { key, head, preds, frame, life, regions: _ } => {
            o.key(key);
            o.u32(head.generics);
            o.ty(head.self_ty)?;
            o.opt(head.trait_, |o, k| {
                o.key(k);
                Ok(())
            })?;
            o.list(head.trait_args.list(), "an impl's trait arguments")?;
            o.named_tys(&head.assoc, "an impl's associated types")?;
            o.named_keys(&head.fns, "an impl's fns")?;
            o.count(head.fn_self.len(), "an impl's fn `self` flags")?;
            for &s in head.fn_self.iter() {
                o.byte(u8::from(s));
            }
            // Form 20: one visibility per fn, as written.
            o.count(head.fn_vis.len(), "an impl's fn visibilities")?;
            for &vis in head.fn_vis.iter() {
                o.byte(vis.byte());
            }
            // Form 34: an inherent impl's unstable members (`ImplHead::unstable`).
            o.count(head.unstable.len(), "an impl's unstable members")?;
            for (name, u) in head.unstable.iter() {
                o.name(*name);
                o.text(&u.feature, "an unstable member's feature")?;
                o.opt(u.implied_by.as_deref(), |o, by| o.text(by, "an unstable member's `implied_by`"))?;
            }
            o.named_keys(&head.consts, "an impl's constants")?;
            o.byte(match head.polarity {
                tc::ImplPolarity::Positive => 0,
                tc::ImplPolarity::Negative => 1,
                tc::ImplPolarity::Reservation => 2,
            });
            o.opt(preds, |o, p| o.preds(p))?;
            // Form 9: the frame its fns' signatures are made in.
            o.opt(frame, |o, f| {
                o.lib(f.module);
                o.u32(f.generics);
                o.flag(f.is_const);
                o.opt(f.const_unstable.as_ref(), |o, u| {
                    o.text(&u.feature, "a frame's `rustc_const_unstable` feature")?;
                    o.opt(u.implied_by.as_deref(), |o, by| o.text(by, "a frame's `rustc_const_unstable` `implied_by`"))
                })?;
                o.body.extend_from_slice(&f.linear_type_params.to_le_bytes());
                o.count(f.effect_type_params.len(), "a frame's type-parameter effect bounds")?;
                for &(idx, row) in &f.effect_type_params {
                    o.u32(idx);
                    o.body.extend_from_slice(&row.to_bytes());
                }
                o.scope(&f.params, &f.consts, &f.bounds, f.self_)
            })?;
            o.container_life(life, slot)?;
            K_IMPL
        }
        HeadRef::Alias { key, generics, ty, defaults, const_params, slots, bound } => {
            o.lib(key);
            o.u32(generics);
            o.ty(ty)?;
            o.defaults(defaults)?;
            o.const_params(const_params)?;
            // Its laid regions: the lifetime count, then each slot (0 a lifetime and its
            // index, 1 `'static`, 2 a bound one and its binder and variable).
            o.opt(slots, |o, l| {
                o.u32(l.lifetimes);
                o.count(l.slots.len(), "an alias's region slots")?;
                for &s in l.slots.iter() {
                    match s {
                        AliasSlot::Lifetime(i) => {
                            o.byte(0);
                            o.u32(i);
                        }
                        AliasSlot::Static => o.byte(1),
                        AliasSlot::Late { binder, var } => {
                            o.byte(2);
                            o.u32(binder);
                            o.u32(var);
                        }
                        AliasSlot::ObjectDefault => o.byte(3),
                    }
                }
                Ok(())
            })?;
            o.opt(bound, |o, set| {
                o.body.extend_from_slice(&set.bits().to_le_bytes());
                Ok(())
            })?;
            K_ALIAS
        }
        HeadRef::AliasRefused { key, why } => {
            o.lib(key);
            o.count(why.len(), "an alias's refusal")?;
            o.body.extend_from_slice(why);
            K_ALIAS_REFUSED
        }
        HeadRef::FnRefused { key, why } => {
            o.key(key);
            let mut text = RecordBytes::new_in(alloc);
            why.write_into(&mut text).map_err(|_| E::Shape { what: "formatting a refused fn's why" })?;
            o.count(text.len(), "a refused fn's why")?;
            o.body.extend_from_slice(&text);
            K_FN_REFUSED
        }
        HeadRef::TraitAlias { key, head } => {
            o.lib(key);
            o.u32(head.generics);
            o.clauses(&head.clauses, "a trait alias's clauses")?;
            o.lib_lists(&head.traits, "a trait alias's traits")?;
            if o.parts == Parts::WithRegions {
                let s = o.body.len();
                o.super_lifetimes(&head.super_lifetimes)?;
                o.erased_skip_range(s);
            }
            K_TRAIT_ALIAS
        }
        HeadRef::Opaque { key, fn_, index, preds, regions: _ } => {
            check_opaque_row(key, fn_, index)?;
            o.key(key);
            o.key(fn_);
            o.u32(index);
            o.opt(preds, |o, p| o.preds(p))?;
            K_OPAQUE
        }
    };
    let erased_count = o.count;
    let erased_terms_len = o.terms.len();
    let erased_body_len = o.body.len();
    // Form 22: the regions section, after every kind's fields; left out of the erased digest.
    if parts == Parts::WithRegions {
        o.opt(head.regions(), |o, r| o.regions_section(r))?;
    }
    Ok(EncodedMeta { kind, count: o.count, erased_count, erased_terms_len, erased_body_len, trait_had_laid_assoc })
}

/// Evaluate in the base type, retaining the declared constraint for validation.
#[derive(Clone, Copy)]
pub(super) struct DefaultScalarType<'t> {
    pub(super) node: PNode,
    ranges: Option<(PTys<'t>, PTy, &'t [[PTy; 2]])>,
}

impl<'t> DefaultScalarType<'t> {
    pub(super) fn new(tys: PTys<'t>, input: PTy) -> Result<Self, &'static str> {
        let node = *tys.get(input).ok_or("invalid scalar default parameter type")?;
        let PNode::Pat(base, ranges) = node else {
            return Ok(Self { node, ranges: None });
        };
        let node = *tys.get(base).ok_or("invalid scalar default base type")?;
        if !matches!(node, PNode::Int(_) | PNode::Uint(_) | PNode::Char) {
            return Err("unsupported scalar parameter default refinement");
        }
        let bounds = tys.list(ranges).map_err(|_| "invalid scalar parameter default bounds")?;
        let (pairs, rest) = bounds.as_chunks::<2>();
        if pairs.is_empty() || !rest.is_empty() {
            return Err("unverifiable scalar parameter default refinement");
        }
        Ok(Self { node, ranges: Some((tys, base, pairs)) })
    }

    /// Reject excess bits before WrappingRange masks two's-complement values.
    fn fits(self, bits: u128, target: blaze_ty::TargetLayout) -> bool {
        use blaze_consteval::arith::{int_info_for_layout, mask, sext};

        if self.node == PNode::Bool {
            return bits <= 1;
        }
        if let PNode::Float(float) = self.node {
            let width = match float {
                FloatTy::F16 => 16,
                FloatTy::F32 => 32,
                FloatTy::F64 => 64,
                FloatTy::F128 => 128,
            };
            return mask(bits, width) == bits;
        }
        let valid_char = |b: u128| u32::try_from(b).is_ok_and(|value| char::from_u32(value).is_some());
        if self.node == PNode::Char && !valid_char(bits) {
            return false;
        }
        let Some((width, signed)) = int_info_for_layout(self.node, target) else { return false };
        if mask(bits, width) != bits { return false; }
        let Some((tys, base, pairs)) = self.ranges else { return true };
        let bound = |id| {
            let &PNode::ConstValue { ty, bits } = tys.get(id)? else { return None };
            if ty != base { return None; }
            // Portable negative bounds may be sign-extended to the full 128-bit slot.
            let low = mask(bits, width);
            (bits == low || (signed && sext(low, width).to_ne_bytes() == bits.to_ne_bytes())).then_some(low)
        };
        let mut member = false;
        for &[lo, hi] in pairs {
            let (Some(start), Some(end)) = (bound(lo), bound(hi)) else { return false };
            if self.node == PNode::Char && (start > end || !valid_char(start) || !valid_char(end)) {
                return false;
            }
            // A matching pair cannot excuse a malformed later bound.
            member |= blaze_build::layout::WrappingRange { start, end }.contains(bits, width);
        }
        member
    }
}

/// Fresh and imported defaults must fit the defining module before publication.
/// Fixed-width scalars need no cfg reads, including in target-independent fixtures.
pub(super) fn validate_default_for_module<'n>(
    names: impl super::source::NamesSource<'n>, module: LibKey, scalar: DefaultScalarType<'_>, bits: u128,
) -> Result<(), &'static str> {
    let (layout, error) = if super::consts::is_pointer_int(scalar.node) {
        let error = "a scalar default outside its defining target's pointer width";
        let layout = match super::optional_target_layout(names, module)? {
            Some(layout) => layout,
            None => {
                // A set B4 sign bit would denote a positive value on B8.
                if (matches!(scalar.node, PNode::Int(IntTy::Isize)) && bits > u128::from(0x7fff_ffffu32))
                    || !scalar.fits(bits, blaze_ty::TargetLayout::new(blaze_ty::PtrBytes::B8))
                {
                    return Err(error);
                }
                blaze_ty::TargetLayout::new(blaze_ty::PtrBytes::B4)
            }
        };
        (layout, error)
    } else {
        (blaze_ty::TargetLayout::new(blaze_ty::PtrBytes::B8), "a scalar default outside its parameter type")
    };
    if !scalar.fits(bits, layout) {
        return Err(error);
    }
    Ok(())
}

/// The in-memory invariants are identical in both directions. Wire-only checks
/// (unknown tags, bits or duplicate row variables) precede lossy conversions.
fn validate_signature_columns(head: &FnHead<'_>, tys: PTys<'_>) -> Result<(), E> {
    if head.unsafe_hazards.is_some() && head.header.safety != tc::Safety::Unsafe {
        return Err(E::Shape { what: "unsafe hazards on a safe fn" });
    }
    let n = head.inputs.len();
    if head.input_names.len() != n {
        return Err(E::Shape { what: "a fn's input name count" });
    }
    if head.positional_opt_out.len() != n {
        return Err(E::Shape { what: "a fn's positional opt-out count" });
    }
    for len in [head.param_defaults.len(), head.default_scalars.len(), head.param_callables.len()] {
        if len != 0 && len != n {
            return Err(E::Shape { what: "signature contract column length" });
        }
    }
    if !head.param_defaults.is_empty() && !head.param_defaults.contains(&true) {
        return Err(E::Shape { what: "an empty parameter default column" });
    }
    let using = head.authority.using_params();
    let explicit = n.checked_sub(using.len()).ok_or(E::Shape { what: "a fn's capability count" })?;
    for (slot, param) in (explicit..n).zip(using) {
        if usize::try_from(param.param_index) != Ok(slot) {
            return Err(E::Shape { what: "a capability's input slot" });
        }
    }
    for (slot, &present) in head.param_defaults.iter().enumerate() {
        if present && ((slot == 0 && head.self_param) || slot >= explicit) {
            return Err(E::Shape { what: "a receiver or capability default" });
        }
    }
    if head.param_defaults.len() != head.default_scalars.len() {
        return Err(E::Shape { what: "inconsistent parameter default columns" });
    }
    for ((&input, &present), &scalar) in head.inputs.iter().zip(&head.param_defaults).zip(&head.default_scalars) {
        if present != scalar.is_some()
            && !(present && (!head.has_body || matches!(tys.get(input), Some(PNode::Adt(..)))))
        {
            return Err(E::Shape { what: "inconsistent parameter default columns" });
        }
        if let Some(bits) = scalar {
            use blaze_ty::{PtrBytes, TargetLayout};

            let scalar = DefaultScalarType::new(tys, input).map_err(|what| E::Shape { what })?;
            // The wire has no target. A negative B4 isize can be positive on B8.
            if !scalar.fits(bits, TargetLayout::new(PtrBytes::B8))
                && !scalar.fits(bits, TargetLayout::new(PtrBytes::B4))
            {
                return Err(E::Shape { what: "a scalar default outside its parameter type" });
            }
        }
    }
    if !head.param_callables.is_empty() && !head.param_callables.iter().any(Option::is_some) {
        return Err(E::Shape { what: "an empty callable column" });
    }
    for (_, effects) in head.param_callables.iter().flatten() {
        let base = effects.base();
        if base != base.intrinsic_only() || !base.device_violations().is_pure() {
            return Err(E::Shape { what: "callable effect row" });
        }
    }
    let mut previous_view = None;
    for &(idx, view) in &head.param_views {
        if usize::from(idx) >= n || previous_view.is_some_and(|prev| prev >= idx) {
            return Err(E::Shape { what: "a parameter view's input slot" });
        }
        previous_view = Some(idx);
        if tc::FieldView::from_bytes(view.to_bytes()) != view {
            return Err(E::Shape { what: "a parameter view's field masks" });
        }
    }
    let mut previous_ptr = None;
    for &(idx, bound) in &head.fn_ptr_effects {
        let slot = usize::try_from(idx).map_err(|_| E::TooBig { what: "a function-pointer input slot" })?;
        if previous_ptr.is_some_and(|prev| prev >= idx)
            || !head.inputs.as_slice().get(slot).is_some_and(|&ty| matches!(tys.node(ty), Ok(PNode::FnPtr(..))))
        {
            return Err(E::Shape { what: "a function-pointer input slot" });
        }
        previous_ptr = Some(idx);
        if !bound.device_violations().is_pure() {
            return Err(E::Shape { what: "a function-pointer effect bound" });
        }
    }
    Ok(())
}

/// The writer: the record's term table (first-use order) and the head's fields after it.
struct Out<'s, 'b, 't, 'o> {
    tys: PTys<'t>,
    /// Whether region bytes are written (the record, the regions digest) or left out (the
    /// erased digest): the regions section and an outlives clause's regions alike.
    parts: Parts,
    origin: &'o dyn Fn(ItemKey) -> Result<OpaqueOrigin, E>,
    terms: &'s mut RecordBytes<'b>,
    body: &'s mut RecordBytes<'b>,
    /// Each term written, by its index in `tys`, to its index in the record's table.
    alloc: Alloc<'b>,
    seen: &'s mut Map<PTy, u32>,
    count: u32,
    /// The walk's work list: a term, and whether its children are already pushed.
    stack: &'s mut CapVec<(PTy, bool)>,
    kids: &'s mut CapVec<PTy>,
    zero_ranges: &'s mut CapVec<(usize, usize)>,
    erased_skip_ranges: &'s mut CapVec<(usize, usize)>,
}

impl Out<'_, '_, '_, '_> {
    fn zero_range(&mut self, start: usize) {
        with alloc = self.alloc {
            self.zero_ranges.push((start, self.body.len()));
        }
    }

    fn erased_skip_range(&mut self, start: usize) {
        with alloc = self.alloc {
            self.erased_skip_ranges.push((start, self.body.len()));
        }
    }

    fn byte(&mut self, b: u8) {
        self.body.push(b);
    }
    /// A text: its length, then its bytes ([`In::text`]).
    fn text(&mut self, s: &str, what: &'static str) -> Result<(), E> {
        self.count(s.len(), what)?;
        self.body.extend_from_slice(s.as_bytes());
        Ok(())
    }
    fn flag(&mut self, b: bool) {
        self.body.push(u8::from(b));
    }
    fn coherence_marks(&mut self, marks: CoherenceMarks) {
        self.byte(u8::from(marks.fundamental) | (u8::from(marks.incoherent) << 1));
    }
    fn fn_contracts(&mut self, head: &FnHead<'_>) -> Result<(), E> {
        self.flag(!head.default_scalars.is_empty());
        for (&present, &scalar) in head.param_defaults.iter().zip(&head.default_scalars) {
            match scalar {
                None if present => self.byte(3), // checked at the declaration, no scalar lowering
                None => self.byte(0),
                Some(bits) => {
                    self.byte(2);
                    self.body.extend_from_slice(&bits.to_le_bytes());
                }
            }
        }
        self.flag(!head.param_callables.is_empty());
        for &contract in &head.param_callables {
            self.opt(contract, |o, (capture, effects)| {
                o.byte(match capture {
                    CallableCapture::None => 0,
                    CallableCapture::Ref => 1,
                    CallableCapture::RefMut => 2,
                    CallableCapture::Move => 3,
                });
                o.body.extend_from_slice(&effects.base().bits().to_le_bytes());
                o.count(effects.vars().len(), "callable effect variables")?;
                for var in effects.vars() {
                    o.u32(var.0);
                }
                Ok(())
            })?;
        }
        match head.unsafe_hazards {
            None => self.byte(0),
            Some(UnsafeHazards::Unscoped) => self.byte(1),
            Some(UnsafeHazards::Invalid) => self.byte(2),
            Some(UnsafeHazards::Scoped(set)) => {
                if set.is_empty() {
                    return Err(E::Shape { what: "empty scoped unsafe declaration" });
                }
                self.byte(3);
                self.byte(set.bits());
            }
        }
        Ok(())
    }
    fn field_regions(&mut self, row: &AdtRow) -> Result<(), E> {
        use blaze_typeck::borrow_air::FieldRegion;

        let regions = &row.field_regions;
        if regions.at.len() != row.fields.len() {
            return Err(E::Shape { what: "an ADT needs one region row per field" });
        }
        // Store a count per field. The decoder constructs the offsets, so a record cannot
        // point a field into a sibling's regions. An absent row differs from a known empty one.
        let mut taken = 0usize;
        for &(start, len) in &regions.at {
            if (start, len) == super::borrows::NO_ROW {
                self.flag(false);
                continue;
            }
            let end = usize::try_from(len).ok().and_then(|n| taken.checked_add(n)).ok_or(E::TooBig { what: "an ADT's field regions" })?;
            if usize::try_from(start) != Ok(taken) {
                return Err(E::Shape { what: "an ADT's field region ranges are not contiguous" });
            }
            self.flag(true);
            self.u32(len);
            let slots = regions.list.as_slice().get(taken..end).ok_or(E::Shape { what: "an ADT's field regions run past the list" })?;
            for &region in slots {
                match region {
                    FieldRegion::Static => self.byte(0),
                    FieldRegion::Lifetime(i) => {
                        self.byte(1);
                        self.u32(i);
                    }
                    FieldRegion::Arg(i) => {
                        self.byte(2);
                        self.u32(i);
                    }
                    FieldRegion::Bound(i) => {
                        self.byte(3);
                        self.u32(i);
                    }
                }
            }
            taken = end;
        }
        if taken != regions.list.len() {
            return Err(E::Shape { what: "field regions left over after the ADT's last field" });
        }
        Ok(())
    }
    fn u32(&mut self, v: u32) {
        self.body.extend_from_slice(&v.to_le_bytes());
    }
    fn lib(&mut self, k: LibKey) {
        self.body.extend_from_slice(&k.0.0);
    }
    fn key(&mut self, k: ItemKey) {
        self.body.extend_from_slice(&k.0.to_le_bytes());
    }
    fn name(&mut self, n: Name) {
        self.body.extend_from_slice(&n.0.to_le_bytes());
    }
    fn count(&mut self, n: usize, what: &'static str) -> Result<(), E> {
        let n = u32::try_from(n).map_err(|_| E::TooBig { what })?;
        self.u32(n);
        Ok(())
    }
    fn opt<T>(&mut self, v: Option<T>, one: impl FnOnce(&mut Self, T) -> Result<(), E>) -> Result<(), E> {
        match v {
            None => {
                self.byte(0);
                Ok(())
            }
            Some(v) => {
                self.byte(1);
                one(self, v)
            }
        }
    }
    /// A lifetime part (form 10): 0 not made, 1 made (then `one`), 2 refused (then its reason,
    /// [`Out::refusal`]).
    fn life<T>(&mut self, v: Option<Result<&T, LifeRefusal>>, slot: Text, one: impl FnOnce(&mut Self, &T) -> Result<(), E>) -> Result<(), E> {
        match v {
            None => {
                self.byte(0);
                Ok(())
            }
            Some(Ok(l)) => {
                self.byte(1);
                one(self, l)
            }
            Some(Err(why)) => {
                self.byte(2);
                self.refusal(why, slot);
                Ok(())
            }
        }
    }
    /// A trait's or an impl's lifetime part (form 10).
    fn container_life(&mut self, life: Option<Result<&ContainerLife, LifeRefusal>>, slot: Text) -> Result<(), E> {
        self.life(life, slot, |o, l| {
            o.u32(l.lifetimes);
            o.u32(l.elided);
            o.regions(&l.self_regions, "a container's self regions")?;
            o.region_pairs(&l.bounds, "a container's lifetime bounds")?;
            o.count(l.names.len(), "a container's lifetime names")?;
            for &(name, index) in l.names.iter() {
                o.body.extend_from_slice(&name.to_le_bytes());
                o.u32(index);
            }
            Ok(())
        })
    }
    /// A lifetime refusal: its rule's tag, then its counts or its item-relative range. The
    /// range is where, not what: zeroed in the reader digest (`Text::Zeroed`), so a comment
    /// written before it moves no reader.
    fn refusal(&mut self, why: LifeRefusal, slot: Text) {
        use LifeRefusal as R;
        let (tag, a, b) = match why {
            R::NoHead => (0, 0, 0),
            R::Text => (1, 0, 0),
            R::Form => (2, 0, 0),
            R::TypeTable => (3, 0, 0),
            R::UnknownAdt => (4, 0, 0),
            R::ParamCount { text, head } => (5, text, head),
            R::FieldCount { text, head } => (6, text, head),
            R::TypeNode => (7, 0, 0),
            R::Bound => (8, 0, 0),
            R::Unaligned { at } => (9, at.start, at.end),
            R::Unresolved { at } => (10, at.start, at.end),
            R::Alias { at } => (11, at.start, at.end),
            R::DefaultWithPositions { at } => (12, at.start, at.end),
            R::LifetimeArgs { at } => (13, at.start, at.end),
            R::TwoLifetimesOneOrigin { at } => (14, at.start, at.end),
            R::UnknownLifetime { at } => (15, at.start, at.end),
            R::ElisionUndecided { at } => (16, at.start, at.end),
            R::ElidedInField { at } => (17, at.start, at.end),
            R::ObjectDefault { at } => (18, at.start, at.end),
            R::SelfRegions { at } => (19, at.start, at.end),
        };
        self.byte(tag);
        let ranged = tag >= 9;
        let (a, b) = if ranged && slot == Text::Zeroed { (0, 0) } else { (a, b) };
        let z_start = self.body.len();
        self.u32(a);
        self.u32(b);
        if ranged && slot == Text::Kept {
            self.zero_range(z_start);
        }
    }
    fn ty(&mut self, t: PTy) -> Result<(), E> {
        let at = self.term(t)?;
        self.u32(at);
        Ok(())
    }
    fn tys_of(&mut self, ts: &[PTy], what: &'static str) -> Result<(), E> {
        self.count(ts.len(), what)?;
        for &t in ts {
            self.ty(t)?;
        }
        Ok(())
    }
    /// A list of the table, by its elements (never its place in the table's list column).
    fn list(&mut self, l: List, what: &'static str) -> Result<(), E> {
        let ts = self.tys.list(l).map_err(E::table)?;
        self.tys_of(ts, what)
    }
    fn named_tys(&mut self, v: &[(Name, PTy)], what: &'static str) -> Result<(), E> {
        self.count(v.len(), what)?;
        for &(n, t) in v {
            self.name(n);
            self.ty(t)?;
        }
        Ok(())
    }
    fn named_keys(&mut self, v: &[(Name, ItemKey)], what: &'static str) -> Result<(), E> {
        self.count(v.len(), what)?;
        for &(n, k) in v {
            self.name(n);
            self.key(k);
        }
        Ok(())
    }
    fn lib_lists(&mut self, v: &[(LibKey, List)], what: &'static str) -> Result<(), E> {
        self.count(v.len(), what)?;
        for &(k, l) in v {
            self.lib(k);
            self.list(l, what)?;
        }
        Ok(())
    }
    fn defaults(&mut self, v: &[Option<PTy>]) -> Result<(), E> {
        self.count(v.len(), "parameter defaults")?;
        for &d in v {
            self.opt(d, |o, t| o.ty(t))?;
        }
        Ok(())
    }
    fn const_params(&mut self, v: &[(u32, PTy)]) -> Result<(), E> {
        self.count(v.len(), "const parameters")?;
        for &(i, t) in v {
            self.u32(i);
            self.ty(t)?;
        }
        Ok(())
    }
    /// The scope a fn's signature is read in (a fn's own, an impl's members' frame): the
    /// parameters by name, the const parameters, the bounds and `Self`.
    fn scope(&mut self, params: &[(Name, u32)], consts: &[(u32, PTy)], bounds: &[ParamBound], self_: SelfTy) -> Result<(), E> {
        self.count(params.len(), "a fn's parameters in scope")?;
        for &(n, i) in params {
            self.name(n);
            self.u32(i);
        }
        self.const_params(consts)?;
        self.count(bounds.len(), "a fn's parameter bounds")?;
        for b in bounds {
            self.u32(b.param);
            self.lib(b.trait_);
            self.list(b.args, "a parameter bound's arguments")?;
        }
        match self_ {
            SelfTy::None => self.byte(0),
            SelfTy::Trait(t) => {
                self.byte(1);
                self.lib(t);
            }
            SelfTy::Ty(t, tr) => {
                self.byte(2);
                self.ty(t)?;
                self.opt(tr, |o, (k, l)| {
                    o.lib(k);
                    o.list(l, "`Self`'s trait arguments")
                })?;
            }
        }
        Ok(())
    }
    fn clauses(&mut self, v: &[PClause], what: &'static str) -> Result<(), E> {
        self.count(v.len(), what)?;
        for &c in v {
            match c {
                PClause::Trait { trait_, args } => {
                    self.byte(0);
                    self.key(trait_);
                    self.list(args, "a trait clause's arguments")?;
                }
                PClause::Projection { trait_, args, name, term } => {
                    self.byte(1);
                    self.key(trait_);
                    self.list(args, "a projection clause's arguments")?;
                    self.name(name);
                    self.ty(term)?;
                }
                PClause::Const { cond, args } => {
                    self.byte(2);
                    self.key(cond);
                    self.list(args, "a const clause's arguments")?;
                }
                // The regions are written in the record and the regions digest only: the erased
                // digest leaves them out, as `ContentHash` does (a lifetime-only edit moves no
                // type check).
                PClause::TypeOutlives { ty, region } => {
                    self.byte(3);
                    self.ty(ty)?;
                    if self.parts == Parts::WithRegions {
                        let s = self.body.len();
                        self.rregion(region);
                        self.erased_skip_range(s);
                    }
                }
                PClause::RegionOutlives { long, short } => {
                    self.byte(4);
                    if self.parts == Parts::WithRegions {
                        let s = self.body.len();
                        self.rregion(long);
                        self.rregion(short);
                        self.erased_skip_range(s);
                    }
                }
                PClause::ForFields { container, trait_, args } => {
                    self.byte(5);
                    self.ty(container)?;
                    self.key(trait_);
                    self.list(args, "a for-fields clause's arguments")?;
                }
                PClause::RowLacks { row, field } => {
                    self.byte(6);
                    self.ty(row)?;
                    self.name(field);
                }
            }
        }
        Ok(())
    }
    fn preds(&mut self, p: &Preds) -> Result<(), E> {
        self.clauses(&p.clauses, "where-clauses")?;
        self.count(p.conds.len(), "`where const` conditions")?;
        for c in &p.conds {
            self.u32(c.0);
        }
        Ok(())
    }
    fn regions(&mut self, v: &[Region], what: &'static str) -> Result<(), E> {
        self.count(v.len(), what)?;
        for &r in v {
            self.region(r);
        }
        Ok(())
    }
    fn region(&mut self, r: Region) {
        let (tag, n) = match r {
            Region::Static => (0, 0),
            Region::Named(n) => (1, n),
            Region::Anon(n) => (2, n),
            Region::Hidden(n) => (3, n),
        };
        self.byte(tag);
        self.u32(n);
    }
    fn region_pairs(&mut self, v: &[(Region, Region)], what: &'static str) -> Result<(), E> {
        self.count(v.len(), what)?;
        for &(a, b) in v {
            self.region(a);
            self.region(b);
        }
        Ok(())
    }
    fn super_lifetime(&mut self, a: SuperLifetime) {
        match a {
            SuperLifetime::Static => self.byte(0),
            SuperLifetime::Param(i) => {
                self.byte(1);
                self.u32(i);
            }
            SuperLifetime::Other => self.byte(2),
        }
    }
    fn super_lifetimes(&mut self, sl: &SuperLifetimes) -> Result<(), E> {
        self.count(sl.edges.len(), "a trait's supertrait lifetime edges")?;
        for &(k, start, end) in sl.edges.iter() {
            self.lib(k);
            self.u32(start);
            self.u32(end);
        }
        self.count(sl.args.len(), "a trait's supertrait lifetime arguments")?;
        for &a in sl.args.iter() {
            self.super_lifetime(a);
        }
        self.count(sl.alias_outlives.len(), "a trait's alias outlives lifetimes")?;
        for &a in sl.alias_outlives.iter() {
            self.super_lifetime(a);
        }
        Ok(())
    }
    fn u32s(&mut self, v: &[u32], what: &'static str) -> Result<(), E> {
        self.count(v.len(), what)?;
        for &n in v {
            self.u32(n);
        }
        Ok(())
    }
    /// The regions section (form 22): the arity table, the parameters, then each part in
    /// `HeadRegions`' field order. Every list is in the order the head gives it (clauses by
    /// `nth`, fields by variant then field, the table by key: checked when filed), so equal
    /// heads write equal bytes.
    fn regions_section(&mut self, filed: &FiledRegions) -> Result<(), E> {
        let a = &filed.parts.arity;
        self.count(a.adts.len(), "a head's region arity: ADTs")?;
        for &(k, n) in a.adts.iter() {
            self.key(k);
            self.u32(n);
        }
        self.count(a.opaques.len(), "a head's region arity: opaque types")?;
        for &(k, n) in a.opaques.iter() {
            self.key(k);
            self.u32(n);
        }
        self.count(a.aliases.len(), "a head's region arity: projections")?;
        for &(k, name, n) in a.aliases.iter() {
            self.key(k);
            self.name(name);
            self.u32(n);
        }
        self.count(a.traits.len(), "a head's region arity: traits")?;
        for &(k, n) in a.traits.iter() {
            self.key(k);
            self.u32(n);
        }
        let r = filed.regions();
        self.rparams(ParamsView::of(&r.params))?;
        self.opt(r.sig.as_ref(), |o, c| o.rcol(ColView::of(c), "a head's signature column"))?;
        self.opt(r.written_output.as_ref(), |o, c| o.rcol(ColView::of(c), "a head's written output column"))?;
        self.count(r.clauses.len(), "a head's clause columns")?;
        for c in r.clauses.iter() {
            self.u32(c.nth);
            self.u32(c.binders);
            self.rcol(ColView::of(&c.col), "a clause's column")?;
        }
        self.count(r.outlives.len(), "a head's outlives clauses")?;
        for &c in r.outlives.iter() {
            match c {
                ROutlives::Type { clause, region } => {
                    self.byte(0);
                    self.u32(clause);
                    self.rregion(region);
                }
                ROutlives::Region { long, short } => {
                    self.byte(1);
                    self.rregion(long);
                    self.rregion(short);
                }
            }
        }
        self.count(r.fields.len(), "a head's field columns")?;
        for (variant, field, col) in r.fields.iter() {
            self.u32(*variant);
            self.u32(*field);
            self.rcol(ColView::of(col), "a field's column")?;
        }
        self.opt(r.impl_header.as_ref(), |o, (self_, trait_)| {
            o.rcol(ColView::of(self_), "an impl's self type column")?;
            o.opt(trait_.as_ref(), |o, t| o.rcol(ColView::of(t), "an impl's trait reference column"))
        })?;
        self.count(r.impl_assoc.len(), "an impl's associated type columns")?;
        for (name, col) in r.impl_assoc.iter() {
            self.name(*name);
            self.rcol(ColView::of(col), "an impl's associated type column")?;
        }
        self.opt(r.opaque_captures, |o, n| {
            o.u32(n);
            Ok(())
        })
    }
    /// A head's lifetime parameters: the count, the late-bound ones by index (ascending), the
    /// declared outlives pairs in the order declared.
    fn rparams(&mut self, p: ParamsView<'_>) -> Result<(), E> {
        let count = p.count();
        self.u32(count);
        let mut late = 0u32;
        for i in 0..count {
            if p.is_late(i).map_err(|error| E::regions("a head's lifetime parameters", error))? {
                late += 1;
            }
        }
        self.u32(late);
        for i in 0..count {
            if p.is_late(i).map_err(|error| E::regions("a head's lifetime parameters", error))? {
                self.u32(i);
            }
        }
        self.count(p.outlives().len(), "a head's lifetime outlives pairs")?;
        for &(long, short) in p.outlives() {
            self.rregion(long);
            self.rregion(short);
        }
        Ok(())
    }
    /// A column: its type (a term of the record), its slot count, each slot.
    fn rcol(&mut self, c: ColView<'_>, what: &'static str) -> Result<(), E> {
        self.ty(c.ty())?;
        self.count(c.as_slice().len(), what)?;
        for &r in c.as_slice() {
            self.rregion(r);
        }
        Ok(())
    }
    fn rregion(&mut self, r: RRegion) {
        match r {
            RRegion::Static => self.byte(0),
            RRegion::Param(i) => {
                self.byte(1);
                self.u32(i);
            }
            RRegion::Late { binder, var } => {
                self.byte(2);
                self.u32(binder);
                self.u32(var);
            }
        }
    }
    fn repr(&mut self, r: ReprAttrs) {
        let bits = u8::from(r.c)
            | (u8::from(r.transparent) << 1)
            | (u8::from(r.simd) << 2)
            | (u8::from(r.hide_niche) << 3)
            | (u8::from(r.soa) << 4);
        self.byte(bits);
        match r.int {
            None => self.byte(0),
            Some(IntRepr::Signed(i)) => {
                self.byte(1);
                self.byte(int_tag(i));
            }
            Some(IntRepr::Unsigned(u)) => {
                self.byte(2);
                self.byte(uint_tag(u));
            }
        }
        for v in [r.packed, r.align] {
            match v {
                None => self.byte(0),
                Some(n) => {
                    self.byte(1);
                    self.byte(n);
                }
            }
        }
        match r.wire_version {
            None => self.byte(0),
            Some(v) => {
                let [lo, hi] = v.to_le_bytes();
                self.byte(1);
                self.byte(lo);
                self.byte(hi);
            }
        }
    }
    fn member(&mut self, m: MemberFacts) {
        self.name(m.name);
        match m.shape {
            MemberShape::Const => self.byte(0),
            MemberShape::Type { generic } => {
                self.byte(1);
                self.flag(generic);
            }
            MemberShape::Fn(f) => {
                self.byte(2);
                self.byte(match f.receiver {
                    Receiver::Absent => 0,
                    Receiver::Value => 1,
                    Receiver::Ref => 2,
                    Receiver::RefMut => 3,
                    Receiver::Box => 4,
                    Receiver::Rc => 5,
                    Receiver::Arc => 6,
                    Receiver::PinOfPointer => 7,
                    Receiver::Other => 8,
                });
                self.u32(f.own_non_lifetime_params);
                let bits = u8::from(f.where_self_sized)
                    | u8::from(f.is_async) << 1
                    | u8::from(f.opaque_return) << 2
                    | u8::from(f.self_outside_receiver) << 3;
                self.byte(bits);
            }
            MemberShape::Unread(u) => {
                self.byte(3);
                self.byte(match u {
                    Unread::TypedReceiver => 0,
                    Unread::SignatureType => 1,
                });
            }
        }
    }

    /// The record's index of `root`, writing it and every term under it not yet written:
    /// depth first, children before the node, by a work list with a cap.
    fn term(&mut self, root: PTy) -> Result<u32, E> {
        if let Some(&at) = self.seen.get(&root) {
            return Ok(at);
        }
        self.stack.clear();
        with alloc = self.alloc {
            self.stack.push((root, false));
        }
        while let Some((t, open)) = self.stack.pop() {
            if self.seen.contains_key(&t) {
                continue;
            }
            let node = self.tys.node(t).map_err(E::table)?;
            if open {
                self.write_node(t, node)?;
                let at = self.count;
                self.count = at.checked_add(1).filter(|&c| c <= MOST_TERMS).ok_or(E::TooBig { what: "a head's terms" })?;
                with alloc = self.alloc {
                    self.seen.insert(t, at);
                }
            } else {
                with alloc = self.alloc {
                    self.stack.push((t, true));
                    self.push_children(node)?;
                }
            }
        }
        self.seen.get(&root).copied().ok_or(E::Outside { what: "a term of the head" })
    }

    /// Pushes `n`'s children not yet written, the first on top. Every form is named: one a
    /// head never holds is refused here.
    fn push_children(&mut self, n: PNode) -> Result<(), E> using alloc: Alloc<'_> {
        self.kids.clear();
        match n {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Param(_)
            | PNode::Error
            | PNode::ConstParam(_)
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => {}
            PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t) | PNode::ConstValue { ty: t, .. } => self.kids.push(t),
            PNode::Array(e, len) => {
                self.kids.push(e);
                self.kids.push(len);
            }
            PNode::Pat(base, ranges) => {
                self.kids.push(base);
                self.kid_list(ranges)?;
            }
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::Adt(_, l)
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Alias { args: l, .. }
            | PNode::Opaque(_, l)
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => self.kid_list(l)?,
            PNode::ExProj { args, term, .. } => {
                self.kid_list(args)?;
                self.kids.push(term);
            }
            PNode::Infer => return Err(E::Unencoded { what: "an inference hole `_` (a body's type, never a head's)" }),
            PNode::Closure { .. } => return Err(E::Unencoded { what: "a closure type (a body's, never a head's)" }),
            PNode::Future(..) => return Err(E::Unencoded { what: "an async block's future type (a body's, never a head's)" }),
            PNode::Coroutine { .. } => return Err(E::Unencoded { what: "an async block's future by identity (a body's hidden type, never a head's)" }),
        }
        if self.stack.len() + self.kids.len() > MOST_STACK {
            return Err(E::TooBig { what: "a term's walk" });
        }
        for &k in self.kids.iter().rev() {
            if !self.seen.contains_key(&k) {
                self.stack.push((k, false));
            }
        }
        Ok(())
    }

    fn kid_list(&mut self, l: List) -> Result<(), E> using alloc: Alloc<'_> {
        let ts = self.tys.list(l).map_err(E::table)?;
        self.kids.extend_from_slice(ts);
        Ok(())
    }

    /// The record's index of a child already written.
    fn local(&self, t: PTy) -> Result<u32, E> {
        self.seen.get(&t).copied().ok_or(E::Order { what: "a child not written before its term", node: self.count, child: t.0 })
    }
    fn t8(&mut self, b: u8) {
        self.terms.push(b);
    }
    fn t32(&mut self, v: u32) {
        self.terms.extend_from_slice(&v.to_le_bytes());
    }
    fn tkey(&mut self, k: ItemKey) {
        self.terms.extend_from_slice(&k.0.to_le_bytes());
    }
    fn tchild(&mut self, t: PTy) -> Result<(), E> {
        let at = self.local(t)?;
        self.t32(at);
        Ok(())
    }
    fn tlist(&mut self, l: List) -> Result<(), E> {
        let ts = self.tys.list(l).map_err(E::table)?;
        let n = u32::try_from(ts.len()).map_err(|_| E::TooBig { what: "a term's list" })?;
        self.t32(n);
        for &t in ts {
            self.tchild(t)?;
        }
        Ok(())
    }

    fn write_node(&mut self, cur: PTy, n: PNode) -> Result<(), E> {
        match n {
            PNode::Bool => self.t8(T_BOOL),
            PNode::Char => self.t8(T_CHAR),
            PNode::Int(i) => {
                self.t8(T_INT);
                self.t8(int_tag(i));
            }
            PNode::Uint(u) => {
                self.t8(T_UINT);
                self.t8(uint_tag(u));
            }
            PNode::Float(f) => {
                self.t8(T_FLOAT);
                self.t8(float_tag(f));
            }
            PNode::Str => self.t8(T_STR),
            PNode::Never => self.t8(T_NEVER),
            PNode::Tuple(l) => {
                self.t8(T_TUPLE);
                self.tlist(l)?;
            }
            PNode::Record(s, l) => {
                let dtag = self.tys.record_defaults_tag(cur);
                if dtag != 0 {
                    self.t8(T_RECORD_DEFAULTS);
                    self.terms.extend_from_slice(&s.0.to_le_bytes());
                    self.terms.extend_from_slice(&dtag.to_le_bytes());
                } else {
                    self.t8(T_RECORD);
                    self.terms.extend_from_slice(&s.0.to_le_bytes());
                }
                let names = self.tys.record_names(s).unwrap_or(&[]);
                let n = u32::try_from(names.len()).map_err(|_| E::TooBig { what: "a record's field names" })?;
                self.t32(n);
                for &nm in names {
                    self.terms.extend_from_slice(&nm.0.to_le_bytes());
                }
                self.tlist(l)?;
            }
            PNode::Union(l) => {
                self.t8(T_UNION);
                self.tlist(l)?;
            }
            PNode::Ref(m, t) => {
                self.t8(T_REF);
                self.t8(mutbl_tag(m));
                self.tchild(t)?;
            }
            PNode::OutRef(t) => {
                self.t8(T_OUT_REF);
                self.tchild(t)?;
            }
            PNode::Ptr(m, t) => {
                self.t8(T_PTR);
                self.t8(mutbl_tag(m));
                self.tchild(t)?;
            }
            PNode::Array(e, len) => {
                self.t8(T_ARRAY);
                self.tchild(e)?;
                self.tchild(len)?;
            }
            PNode::Slice(t) => {
                self.t8(T_SLICE);
                self.tchild(t)?;
            }
            PNode::Pat(base, ranges) => {
                self.t8(T_PAT);
                self.tchild(base)?;
                self.tlist(ranges)?;
            }
            PNode::Adt(k, l) => {
                self.t8(T_ADT);
                self.tkey(k);
                self.tlist(l)?;
            }
            PNode::FnDef(k, l) => {
                self.t8(T_FNDEF);
                self.tkey(k);
                self.tlist(l)?;
            }
            PNode::FnPtr(l, h) => {
                self.t8(T_FNPTR);
                self.t8(h.bits());
                self.tlist(l)?;
            }
            PNode::Param(i) => {
                self.t8(T_PARAM);
                self.t32(i);
            }
            PNode::Alias { trait_, name, args } => {
                self.t8(T_ALIAS);
                self.tkey(trait_);
                self.terms.extend_from_slice(&name.0.to_le_bytes());
                self.tlist(args)?;
            }
            PNode::Opaque(k, l) => {
                let origin = (self.origin)(k)?;
                let tag = origin.wire_tag(k)?;
                self.t8(T_OPAQUE);
                self.tkey(k);
                // The checker owner is also the member key of a MemberFn want.
                self.t8(tag);
                self.terms.extend_from_slice(&origin.want.key().0.0);
                self.tkey(origin.owner);
                self.t32(origin.index);
                self.tlist(l)?;
            }
            PNode::Error => self.t8(T_ERROR),
            PNode::ConstValue { ty, bits } => {
                self.t8(T_CONST_VALUE);
                self.tchild(ty)?;
                self.terms.extend_from_slice(&bits.to_le_bytes());
            }
            PNode::ConstParam(i) => {
                self.t8(T_CONST_PARAM);
                self.t32(i);
            }
            PNode::Dynamic(l) => {
                self.t8(T_DYNAMIC);
                self.tlist(l)?;
            }
            PNode::ExTrait(k, l) => {
                self.t8(T_EX_TRAIT);
                self.tkey(k);
                self.tlist(l)?;
            }
            PNode::ExProj { trait_, name, args, term } => {
                self.t8(T_EX_PROJ);
                self.tkey(trait_);
                self.terms.extend_from_slice(&name.0.to_le_bytes());
                self.tlist(args)?;
                self.tchild(term)?;
            }
            PNode::ExAuto(k) => {
                self.t8(T_EX_AUTO);
                self.tkey(k);
            }
            PNode::Foreign(k) => {
                self.t8(T_FOREIGN);
                self.tkey(k);
            }
            PNode::Infer => return Err(E::Unencoded { what: "an inference hole `_` (a body's type, never a head's)" }),
            PNode::Closure { .. } => return Err(E::Unencoded { what: "a closure type (a body's, never a head's)" }),
            PNode::Future(..) => return Err(E::Unencoded { what: "an async block's future type (a body's, never a head's)" }),
            PNode::Coroutine { .. } => return Err(E::Unencoded { what: "an async block's future by identity (a body's hidden type, never a head's)" }),
        }
        Ok(())
    }
}

fn int_tag(i: IntTy) -> u8 {
    i.code_u8()
}

fn uint_tag(u: UintTy) -> u8 {
    u.code_u8()
}

pub(crate) const fn fn_mode_byte(mode: tc::FnMode) -> u8 {
    match mode {
        tc::FnMode::Exec => 0,
        tc::FnMode::Proof => 1,
        tc::FnMode::Spec => 2,
    }
}

pub(crate) fn float_tag(f: FloatTy) -> u8 {
    match f {
        FloatTy::F16 => 0,
        FloatTy::F32 => 1,
        FloatTy::F64 => 2,
        FloatTy::F128 => 3,
    }
}

pub(crate) fn mutbl_tag(m: tc::Mutbl) -> u8 {
    match m {
        tc::Mutbl::Not => 0,
        tc::Mutbl::Mut => 1,
    }
}

// ---------------------------------------------------------------------------------------------
// Reading.

/// The head in `bytes`, its terms interned into `tys` through the table's own constructors
/// (`intern_shared`, `intern_list_shared`, `dynamic_shared`), so equal structure is an equal
/// `PTy` there. Through a SHARED borrow: `tys` is a table over stable columns (heads.rs
/// `Store::new`), so a head is imported into a body's table while the body's check holds a
/// view of it (blaze-typeck `PTys`, live); a table over owned columns refuses
/// (`Malformed::SharedIntern`). A fn head's `text` is handed in and checked against the
/// record's digest of it; `alloc` holds the head's own lists and its lifetime part.
/// This entry point is for records with no opaque references. Use [`decode_retaining`] to
/// read any head on its own or [`decode_with_origins`] to import it into a store.
pub fn decode<'n>(bytes: &[u8], text: Option<&'n str>, tys: &PortableTys<'_>, alloc: Mem) -> Result<Head<'n>, HeadRecordError> {
    decode_with_origins(bytes, text, tys, alloc, &mut |key, _| Err(E::MissingOpaqueOrigin { key }))
}

/// Deliver each distinct origin by key only after checking the complete record, before
/// returning a head through which the caller can see the terms. Importers stage these
/// registrations until every record of the frozen cell has passed its checks.
pub fn decode_with_origins<'n>(
    bytes: &[u8],
    text: Option<&'n str>,
    tys: &PortableTys<'_>,
    alloc: Mem,
    register: &mut dyn FnMut(ItemKey, OpaqueOrigin) -> Result<(), HeadRecordError>,
) -> Result<Head<'n>, HeadRecordError> {
    decode_with_origins_boxed(bytes, text, tys, alloc, register).map(blaze_own::Box::into_inner)
}

/// As [`decode_with_origins`], keeping the decoded [`Head`] boxed in `alloc` to avoid placing
/// a large enum value on the stack during small-stack body checks.
pub fn decode_with_origins_boxed<'n>(
    bytes: &[u8],
    text: Option<&'n str>,
    tys: &PortableTys<'_>,
    alloc: Mem,
    register: &mut dyn FnMut(ItemKey, OpaqueOrigin) -> Result<(), HeadRecordError>,
) -> Result<blaze_own::Box<Head<'n>, Mem>, HeadRecordError> {
    let record = decode_retaining(bytes, text, tys, alloc)?;
    for &(key, origin) in record.origins.0.iter() {
        register(key, origin)?;
    }
    Ok(record.head)
}

/// Verifies that `text` matches a frozen `FnHead`'s recorded length and `TEXT_DOMAIN` digest.
pub fn verify_fn_text(text: &str, want_len: u32, text_prefix: Option<u32>, want: [u8; 32]) -> bool {
    if text_prefix.map_or_else(|| u32::try_from(text.len()).ok(), Some) != Some(want_len) {
        return false;
    }
    fn_record_text(text, text_prefix).is_some_and(|part| ContentId::of(TEXT_DOMAIN, part).0 == want)
}

/// As [`decode_with_origins_boxed`], using `keep_text` to retain inline synthetic text (such as
/// RFC 3681 field defaults) into the store's `'n` text frame.
pub fn decode_with_origins_boxed_inline<'n>(
    bytes: &[u8],
    text: Option<&'n str>,
    tys: &PortableTys<'_>,
    alloc: Mem,
    keep_text: &mut dyn FnMut(&str) -> &'n str,
    register: &mut dyn FnMut(ItemKey, OpaqueOrigin) -> Result<(), HeadRecordError>,
) -> Result<blaze_own::Box<Head<'n>, Mem>, HeadRecordError> {
    let record = decode_retaining_with(bytes, ReadText::Source(text), tys, alloc, Some(keep_text), None)?;
    for &(key, origin) in record.origins.0.iter() {
        register(key, origin)?;
    }
    Ok(record.head)
}

/// As [`decode_with_origins_boxed_inline`], delegating fn-text digest verification to
/// `verify_text` so a stretch can verify each immutable `(key, prefix, want, text)` once (rule 74).
pub fn decode_with_origins_boxed_inline_verified<'n>(
    bytes: &[u8],
    text: Option<&'n str>,
    tys: &PortableTys<'_>,
    alloc: Mem,
    keep_text: &mut dyn FnMut(&str) -> &'n str,
    verify_text: &mut dyn FnMut(ItemKey, u32, Option<u32>, [u8; 32], &'n str) -> bool,
    register: &mut dyn FnMut(ItemKey, OpaqueOrigin) -> Result<(), HeadRecordError>,
) -> Result<blaze_own::Box<Head<'n>, Mem>, HeadRecordError> {
    let record = decode_retaining_with(bytes, ReadText::Source(text), tys, alloc, Some(keep_text), Some(verify_text))?;
    for &(key, origin) in record.origins.0.iter() {
        register(key, origin)?;
    }
    Ok(record.head)
}

/// A standalone head and its origin table. The table belongs to this record, so writing it
/// again needs only the table in which its terms were interned.
pub struct DecodedHead<'n> {
    head: blaze_own::Box<Head<'n>, Mem>,
    origins: Guarded<'static, CapVec<(ItemKey, OpaqueOrigin)>>,
}

impl<'n> DecodedHead<'n> {
    pub fn as_ref(&self) -> HeadRef<'_, 'n> {
        (*self.head).as_ref()
    }

    pub fn encode<'b>(&self, tys: PTys<'_>, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, HeadRecordError> {
        encode_with_origins(self.as_ref(), tys, alloc, &|key| {
            let at = self.origins.0.binary_search_by_key(&key, |&(k, _)| k).map_err(|_| E::MissingOpaqueOrigin { key })?;
            self.origins.0.get(at).map(|entry| entry.1).ok_or(E::MissingOpaqueOrigin { key })
        })
    }
}

/// Open a head for standalone inspection or byte-exact rewriting. A store imports with
/// [`decode_with_origins`] so it also has the routes when another type exposes an opaque.
pub fn decode_retaining<'n>(bytes: &[u8], text: Option<&'n str>, tys: &PortableTys<'_>, alloc: Mem) -> Result<DecodedHead<'n>, HeadRecordError> {
    decode_retaining_with(bytes, ReadText::Source(text), tys, alloc, None, None)
}

/// Stack-inline `PTy` buffer used by [`In`] so decoding typical head records (<= 64 terms,
/// <= 16 list items) avoids both `blaze_mem::frame::task` setup and heap scratch allocations.
enum SmallPTys<'s, const N: usize> {
    Inline { len: usize, buf: [PTy; N] },
    Heap(Guarded<'s, CapVec<PTy>>),
}

impl<'s, const N: usize> SmallPTys<'s, N> {
    #[inline(always)]
    fn new() -> Self {
        Self::Inline { len: 0, buf: [PTy(0); N] }
    }

    fn len(&self) -> usize {
        match self {
            Self::Inline { len, .. } => *len,
            Self::Heap(v) => v.0.len(),
        }
    }

    fn get(&self, at: usize) -> Option<&PTy> {
        match self {
            Self::Inline { len, buf } => buf.get(..*len).and_then(|s| s.get(at)),
            Self::Heap(v) => v.0.get(at),
        }
    }

    fn as_slice(&self) -> &[PTy] {
        match self {
            Self::Inline { len, buf } => buf.get(..*len).unwrap_or(&[]),
            Self::Heap(v) => v.0.as_slice(),
        }
    }

    fn clear(&mut self) {
        match self {
            Self::Inline { len, .. } => *len = 0,
            Self::Heap(v) => v.0.clear(),
        }
    }

    fn reserve(&mut self, additional: usize, alloc: Alloc<'s>) {
        match self {
            Self::Inline { len, buf } => {
                let needed = len.saturating_add(additional);
                if needed > N {
                    with alloc = alloc {
                        let mut v = guard(CapVec::with_capacity(needed), alloc);
                        if let Some(s) = buf.get(..*len) {
                            v.0.extend_from_slice(s);
                        }
                        *self = Self::Heap(v);
                    }
                }
            }
            Self::Heap(v) => with alloc = v.1 { v.0.reserve(additional) },
        }
    }

    fn push(&mut self, value: PTy, alloc: Alloc<'s>) {
        match self {
            Self::Inline { len, buf } => {
                if let Some(slot) = buf.get_mut(*len) {
                    *slot = value;
                    *len += 1;
                    return;
                }
                with alloc = alloc {
                    let mut v = guard(CapVec::with_capacity(N.saturating_mul(2).max(8)), alloc);
                    v.0.extend_from_slice(buf.as_slice());
                    v.0.push(value);
                    *self = Self::Heap(v);
                }
            }
            Self::Heap(v) => with alloc = v.1 { v.0.push(value) },
        }
    }
}

const INLINE_DECODE_TERMS: usize = 64;
const INLINE_DECODE_SCRATCH: usize = 16;

enum ReadText<'n> {
    Source(Option<&'n str>),
    /// A view validates wire structure only. Its temporary head never escapes,
    /// so it records the text extent for range checks without retaining text.
    Embedded,
}

fn decode_retaining_body<'n, 's>(
    bytes: &[u8],
    text: ReadText<'n>,
    tys: &PortableTys<'_>,
    alloc: Mem,
    scratch_alloc: Alloc<'s>,
    keep_text: Option<&mut dyn FnMut(&str) -> &'n str>,
    verify_text: Option<&mut dyn FnMut(ItemKey, u32, Option<u32>, [u8; 32], &'n str) -> bool>,
) -> Result<DecodedHead<'n>, HeadRecordError> {
    let mut r = In {
        bytes,
        at: 0,
        err: None,
        tys,
        locals: SmallPTys::new(),
        scratch: SmallPTys::new(),
        origins: guard(CapVec::new(), alloc),
        alloc,
        scratch_alloc,
    };
    match r.read_head(text, keep_text, verify_text) {
        Some(head) => Ok(DecodedHead { head, origins: r.origins }),
        None => Err(r.take_err()),
    }
}

fn decode_retaining_with<'n>(
    bytes: &[u8],
    text: ReadText<'n>,
    tys: &PortableTys<'_>,
    alloc: Mem,
    keep_text: Option<&mut dyn FnMut(&str) -> &'n str>,
    verify_text: Option<&mut dyn FnMut(ItemKey, u32, Option<u32>, [u8; 32], &'n str) -> bool>,
) -> Result<DecodedHead<'n>, HeadRecordError> {
    // Peek `terms` in the 13-byte header (`magic[4] + version[4] + kind[1] + terms[4]`) so
    // heads with `<= INLINE_DECODE_TERMS` terms decode entirely on the stack without opening a
    // `blaze_mem::frame::task` scratch frame.
    let small_terms = bytes
        .get(9..13)
        .and_then(|b| <[u8; 4]>::try_from(b).ok())
        .map(|b| usize::try_from(u32::from_le_bytes(b)).unwrap_or(usize::MAX))
        .map_or(true, |terms| terms <= INLINE_DECODE_TERMS);
    if small_terms {
        decode_retaining_body(bytes, text, tys, alloc, alloc, keep_text, verify_text)
    } else {
        blaze_mem::frame::task(blaze_mem::Tag::Parse, |decode_frame| {
            let erased = blaze_own::Erased::new(decode_frame);
            decode_retaining_body(bytes, text, tys, alloc, erased.handle(), keep_text, verify_text)
        })
    }
}

struct HeadPrefix {
    kind: u8,
    terms: usize,
    function: Option<(ItemKey, blaze_effects::ItemRow)>,
    nodes_at: usize,
}

/// Read the header and any function authority before the local term table.
fn read_prefix(bytes: &[u8], mut visit: impl FnMut(tc::UsingParam)) -> Result<HeadPrefix, E> {
    let (magic, rest) = split_array::<4>(bytes).ok_or(E::Short { what: "the magic", at: 0 })?;
    if magic != MAGIC {
        return Err(E::NotThisRecord);
    }
    let (version, rest) = split_array(rest).ok_or(E::Short { what: "the version", at: 4 })?;
    let found = u32::from_le_bytes(version);
    if found != VERSION {
        return Err(E::Version { format: "BZHD", expected: VERSION, found });
    }
    let ([kind], rest) = split_array::<1>(rest).ok_or(E::Short { what: "the head's kind", at: 8 })?;
    let short_terms = || E::Short { what: "the term table", at: 9 };
    let (terms, rest) = split_array(rest).ok_or_else(short_terms)?;
    let terms = u32::from_le_bytes(terms);
    if terms > MOST_TERMS {
        return Err(E::TooBig { what: "a head's terms" });
    }
    let terms = usize::try_from(terms).map_err(|_| E::TooBig { what: "a head's terms" })?;
    // Even a zero-term head needs a payload after its table.
    if terms >= rest.len() {
        return Err(short_terms());
    }
    if kind != K_FN {
        return Ok(HeadPrefix { kind, terms, function: None, nodes_at: bytes.len() - rest.len() });
    }
    let what = "a fn's key, effect row and using parameters";
    let short = || E::Short { what, at: 13 };
    let (key, rest) = split_array(rest).ok_or_else(short)?;
    let (row, rest) = split_array(rest).ok_or_else(short)?;
    let effects = blaze_effects::ItemRow::from_bytes(row).ok_or(E::Shape { what: "a fn's declared effect row" })?;
    let (count, mut rest) = split_array(rest).ok_or_else(short)?;
    let count = usize::try_from(u32::from_le_bytes(count)).map_err(|_| E::TooBig { what })?;
    if count > rest.len() / 13 {
        return Err(short());
    }
    for _ in 0..count {
        let (name, after_name) = split_array(rest).ok_or_else(short)?;
        let ([byte], after_mutbl) = split_array::<1>(after_name).ok_or_else(short)?;
        let mutbl = mutbl_of(byte).ok_or(E::Byte { what: "a using parameter's mutability", byte })?;
        let (index, tail) = split_array(after_mutbl).ok_or_else(short)?;
        visit(tc::UsingParam { name: Name(u64::from_le_bytes(name)), mutbl, param_index: u32::from_le_bytes(index) });
        rest = tail;
    }
    if terms >= rest.len() {
        return Err(short_terms());
    }
    let function = Some((ItemKey(u128::from_le_bytes(key)), effects));
    Ok(HeadPrefix { kind, terms, function, nodes_at: bytes.len() - rest.len() })
}

/// The reader: the bytes, where it is, and the record's terms as interned so far.
struct In<'r, 't, 'a, 's> {
    bytes: &'r [u8],
    at: usize,
    // Every failed read stores its diagnostic here before propagating None.
    err: Option<E>,
    tys: &'t PortableTys<'a>,
    /// The record's term `i` is `locals[i]` in `tys` (stack-inline for <= 64 terms, spilling to
    /// `scratch_alloc` for larger records).
    locals: SmallPTys<'s, INLINE_DECODE_TERMS>,
    scratch: SmallPTys<'s, INLINE_DECODE_SCRATCH>,
    origins: Guarded<'static, CapVec<(ItemKey, OpaqueOrigin)>>,
    alloc: Mem,
    scratch_alloc: Alloc<'s>,
}

impl<'r> In<'r, '_, '_, '_> {
    #[cold]
    #[inline(never)]
    fn take_err(&mut self) -> E {
        self.err.take().unwrap_or(E::Shape { what: "failed head read without a diagnostic" })
    }

    #[cold]
    #[inline(never)]
    fn fail<T>(&mut self, error: E) -> Option<T> {
        if self.err.is_none() {
            self.err = Some(error);
        }
        None
    }

    #[cold]
    #[inline(never)]
    fn fail_short<T>(&mut self, what: &'static str, at: usize) -> Option<T> {
        self.fail(E::Short { what, at })
    }

    #[inline(always)]
    fn accept<T>(&mut self, result: Result<T, E>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) => self.fail(error),
        }
    }

    #[inline(always)]
    fn tagged<T>(&mut self, field: &'static str, kind: &'static str, decode: impl FnOnce(u8) -> Option<T>) -> Option<T> {
        let byte = self.u8(field)?;
        decode(byte).or_else(|| self.fail_byte(kind, byte))
    }

    #[cold]
    #[inline(never)]
    fn fail_byte<T>(&mut self, what: &'static str, byte: u8) -> Option<T> {
        self.fail(E::Byte { what, byte })
    }

    fn read_head<'n>(
        &mut self,
        text: ReadText<'n>,
        keep_text: Option<&mut dyn FnMut(&str) -> &'n str>,
        verify_text: Option<&mut dyn FnMut(ItemKey, u32, Option<u32>, [u8; 32], &'n str) -> bool>,
    ) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let mut params = UsingParams::new_in(self.alloc);
        let HeadPrefix { kind, terms, function, nodes_at } = self.accept(read_prefix(self.bytes, |param| {
            params.push(param);
        }))?;
        self.at = nodes_at;
        self.locals.reserve(terms, self.scratch_alloc);
        for _ in 0..terms {
            self.node()?;
        }
        let mut head = match function {
            Some((key, effects)) => self.fn_head(key, effects, params, text, keep_text, verify_text)?,
            None => self.decode_head_kind(kind)?,
        };
        // Form 22: the regions section, every column laid again over its type here, once.
        if let Some(filed) = self.opt("a head's regions section", |r| r.regions_section())? {
            self.accept(regions_fit_head((*head).as_ref(), filed.regions(), self.tys.view()))?;
            self.accept(head.set_regions(filed))?;
        }
        if self.at != self.bytes.len() {
            return self.fail(E::Trailing { at: self.at });
        }
        self.dedup_origins()?;
        Some(head)
    }

    #[inline(always)]
    fn box_head<'n>(&self, head: Head<'n>) -> blaze_own::Box<Head<'n>, Mem> {
        blaze_own::Box::new_in(head, self.alloc)
    }

    #[inline(never)]
    fn decode_head_kind<'n>(
        &mut self,
        kind: u8,
    ) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        match kind {
            K_ADT => self.adt(),
            K_CTOR => self.ctor(),
            K_TRAIT => self.trait_(),
            K_IMPL => self.impl_(),
            K_ALIAS => self.alias(),
            K_ALIAS_REFUSED => self.alias_refused(),
            K_FN_REFUSED => self.fn_refused(),
            K_TRAIT_ALIAS => self.trait_alias(),
            K_OPAQUE => self.opaque(),
            byte => self.fail_byte("the head's kind", byte),
        }
    }

    #[inline(never)]
    fn dedup_origins(&mut self) -> Option<()> {
        self.origins.0.sort_unstable_by_key(|&(key, _)| key);
        for pair in self.origins.0.windows(2) {
            let [(key, first), (next, second)] = pair else {
                return self.fail(E::Shape { what: "incomplete opaque origin pair" });
            };
            if key == next && first != second {
                let error = E::ConflictingOpaqueOrigin { key: *key, origins: Box::new((*first, *second)) };
                return self.fail(error);
            }
        }
        dedup_sorted(&mut self.origins.0);
        Some(())
    }

    #[inline(never)]
    fn ctor<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.key("a constructor's key")?;
        let adt = self.key("a constructor's ADT")?;
        let generics = self.u32("a constructor's generics")?;
        let inputs = self.own("a constructor's inputs", |r| r.ty("a constructor's input"))?;
        let output = self.ty("a constructor's output")?;
        Some(self.box_head(Head::Ctor { key, sig: CtorSig { adt, generics, inputs, output }, regions: None }))
    }

    #[inline(never)]
    fn alias<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.lib("an alias's key")?;
        let generics = self.u32("an alias's generics")?;
        let ty = self.ty("an alias's type")?;
        let defaults = self.defaults()?;
        let const_params = self.const_params_own()?;
        let slots = self.opt("an alias's laid regions", |r| {
            let lifetimes = r.u32("an alias's lifetime count")?;
            let slots = r.own("an alias's region slots", |r| match r.u8("an alias's region slot")? {
                0 => match r.u32("an alias's lifetime index")? {
                    i if i < lifetimes => Some(AliasSlot::Lifetime(i)),
                    _invalid => r.fail(E::Shape { what: "an alias's region slot names a lifetime past its count" }),
                },
                1 => Some(AliasSlot::Static),
                2 => Some(AliasSlot::Late { binder: r.u32("an alias's bound lifetime's binder")?, var: r.u32("an alias's bound lifetime's variable")? }),
                3 => Some(AliasSlot::ObjectDefault),
                _invalid => r.fail(E::Shape { what: "an alias's region slot of no known kind" }),
            })?;
            Some(AliasRegions { lifetimes, slots })
        })?;
        let bound = self.opt("an alias's pointer effect bound", |r| {
            let pointer = if let Ok(PNode::Param(i)) = r.tys.view().node(ty) {
                let Ok(slot) = usize::try_from(i) else {
                    return r.fail(E::TooBig { what: "an alias parameter index" });
                };
                let Some(&Some(default)) = defaults.as_slice().get(slot).filter(|_| i < generics) else {
                    return r.fail(E::Shape { what: "an alias effect bound without a parameter default" });
                };
                default
            } else {
                ty
            };
            if !matches!(r.tys.view().node(pointer), Ok(PNode::FnPtr(..))) {
                return r.fail(E::Shape { what: "an effect bound on a non-pointer alias" });
            }
            r.effect_bound("a function-pointer effect bound")
        })?;
        Some(self.box_head(Head::Alias { key, generics, ty, defaults, const_params, slots, bound }))
    }

    fn effect_bound(&mut self, what: &'static str) -> Option<blaze_effects::EffectSet> {
        let bits = u16::from_le_bytes(self.array(what)?);
        let bound = blaze_effects::EffectSet::from_bits(bits);
        if bound.bits() != bits || !bound.device_violations().is_pure() {
            return self.fail(E::Shape { what });
        }
        Some(bound)
    }

    #[inline(never)]
    fn alias_refused<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.lib("a refused alias's key")?;
        let n = self.count("a refused alias's why")?;
        let text = self.take(n, "a refused alias's why")?;
        let mut why = OwnedVec::with_capacity_in(text.len(), self.alloc);
        why.extend_from_slice_in(text);
        Some(self.box_head(Head::AliasRefused { key, why }))
    }

    #[inline(never)]
    fn fn_refused<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.key("a refused fn's key")?;
        let n = self.count("a refused fn's why")?;
        let text = self.take(n, "a refused fn's why")?;
        let mut why = OwnedVec::with_capacity_in(text.len(), self.alloc);
        why.extend_from_slice_in(text);
        Some(self.box_head(Head::FnRefused { key, why }))
    }

    #[inline(never)]
    fn trait_alias<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.lib("a trait alias's key")?;
        let generics = self.u32("a trait alias's generics")?;
        let clauses = self.own("a trait alias's clauses", |r| r.clause())?;
        let traits = self.own("a trait alias's traits", |r| Some((r.lib("a trait alias's trait")?, r.list("a trait alias's trait arguments")?)))?;
        let super_lifetimes = self.super_lifetimes()?;
        Some(self.box_head(Head::TraitAlias { key, head: TraitAliasHead { generics, clauses, traits, super_lifetimes } }))
    }

    #[inline(never)]
    fn opaque<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.key("an opaque type's key")?;
        let fn_ = self.key("an opaque type's fn")?;
        let index = self.u32("an opaque type's index")?;
        self.accept(check_opaque_row(key, fn_, index))?;
        let preds = self.opt("an opaque type's bounds", |r| r.preds())?;
        Some(self.box_head(Head::Opaque { key, fn_, index, preds, regions: None }))
    }

    #[inline(always)]
    fn take(&mut self, n: usize, what: &'static str) -> Option<&'r [u8]> {
        let at = self.at;
        let Some(end) = at.checked_add(n) else { return self.fail_short(what, at) };
        let Some(bytes) = self.bytes.get(at..end) else { return self.fail_short(what, at) };
        self.at = end;
        Some(bytes)
    }
    #[inline(always)]
    fn array<const N: usize>(&mut self, what: &'static str) -> Option<[u8; N]> {
        let mut array = [0; N];
        array.copy_from_slice(self.take(N, what)?);
        Some(array)
    }
    /// A text written by [`Out::text`]: its length, then its bytes, UTF-8.
    #[inline(always)]
    fn text(&mut self, what: &'static str) -> Option<&'r str> {
        let n = self.count(what)?;
        let bytes = self.take(n, what)?;
        self.accept(record_utf8(bytes, what).map_err(InvalidText::diagnostic))
    }
    fn unstable(&mut self, what_feature: &'static str, what_implied_by: &'static str) -> Option<super::heads::Unstable> {
        let feature = self.text(what_feature)?.into();
        let implied_by = self.opt(what_implied_by, |r| Some(r.text(what_implied_by)?.into()))?;
        Some(super::heads::Unstable { feature, implied_by })
    }
    #[inline(always)]
    fn u8(&mut self, what: &'static str) -> Option<u8> {
        let [byte] = self.array::<1>(what)?;
        Some(byte)
    }
    #[inline(always)]
    fn u32(&mut self, what: &'static str) -> Option<u32> {
        Some(u32::from_le_bytes(self.array(what)?))
    }
    #[inline(always)]
    fn u64(&mut self, what: &'static str) -> Option<u64> {
        Some(u64::from_le_bytes(self.array(what)?))
    }
    #[inline(always)]
    fn u128(&mut self, what: &'static str) -> Option<u128> {
        Some(u128::from_le_bytes(self.array(what)?))
    }
    #[inline(always)]
    fn flag(&mut self, what: &'static str) -> Option<bool> {
        match self.u8(what)? {
            0 => Some(false),
            1 => Some(true),
            byte => self.fail_byte(what, byte),
        }
    }
    #[inline(always)]
    fn lib(&mut self, what: &'static str) -> Option<LibKey> {
        Some(LibKey(ContentId(self.array(what)?)))
    }
    #[inline(always)]
    fn key(&mut self, what: &'static str) -> Option<ItemKey> {
        Some(ItemKey(self.u128(what)?))
    }
    #[inline(always)]
    fn name(&mut self, what: &'static str) -> Option<Name> {
        Some(Name(self.u64(what)?))
    }
    fn coherence_marks(&mut self) -> Option<CoherenceMarks> {
        let byte = self.u8("coherence marks")?;
        if byte & !3 != 0 {
            return self.fail_byte("coherence marks", byte);
        }
        Some(CoherenceMarks { fundamental: byte & 1 != 0, incoherent: byte & 2 != 0 })
    }
    fn field_region(&mut self, lifetimes: u32, generics: u32) -> Option<blaze_typeck::borrow_air::FieldRegion> {
        use blaze_typeck::borrow_air::FieldRegion;

        Some(match self.u8("a field region's kind")? {
            0 => FieldRegion::Static,
            1 => {
                let i = self.u32("a field's lifetime parameter")?;
                if i >= lifetimes {
                    return self.fail(E::Shape { what: "a field's lifetime parameter exceeds the ADT's arity" });
                }
                FieldRegion::Lifetime(i)
            }
            2 => {
                let i = self.u32("a field's type parameter")?;
                if i >= generics {
                    return self.fail(E::Shape { what: "a field's type parameter exceeds the ADT's arity" });
                }
                FieldRegion::Arg(i)
            }
            3 => FieldRegion::Bound(self.u32("a field's bound region")?),
            byte => return self.fail_byte("a field region's kind", byte),
        })
    }
    /// A count, refused when the bytes left cannot hold that many entries of one byte each.
    #[inline(always)]
    fn count(&mut self, what: &'static str) -> Option<usize> {
        let at = self.at;
        let n = usize::try_from(self.u32(what)?).ok().or_else(|| self.fail(E::TooBig { what }))?;
        if n > self.bytes.len().saturating_sub(self.at) {
            return self.fail_short(what, at);
        }
        Some(n)
    }
    #[inline(always)]
    fn opt<T>(&mut self, what: &'static str, one: impl FnOnce(&mut Self) -> Option<T>) -> Option<Option<T>> {
        if self.flag(what)? { Some(Some(one(self)?)) } else { Some(None) }
    }
    /// `n` entries into a list in the reader's allocator.
    fn own<T>(&mut self, what: &'static str, mut one: impl FnMut(&mut Self) -> Option<T>) -> Option<OwnedVec<'static, T>> {
        let n = self.count(what)?;
        let mut v = OwnedVec::with_capacity_in(n.min(INITIAL_ROWS), self.alloc);
        for _ in 0..n {
            let x = one(self)?;
            v.push_in(x);
        }
        Some(v)
    }
    /// A term reference: an index into the record's terms read so far.
    #[inline(always)]
    fn ty(&mut self, what: &'static str) -> Option<PTy> {
        let i = self.u32(what)?;
        let node = u32::try_from(self.locals.len()).ok().or_else(|| self.fail(E::TooBig { what }))?;
        let at = usize::try_from(i).ok().or_else(|| self.fail(E::TooBig { what }))?;
        self.locals.get(at).copied().or_else(|| self.fail(E::Order { what, node, child: i }))
    }
    fn tys_into_scratch(&mut self, what: &'static str) -> Option<()> {
        let n = self.count(what)?;
        self.scratch.clear();
        for _ in 0..n {
            let t = self.ty(what)?;
            self.scratch.push(t, self.scratch_alloc);
        }
        Some(())
    }
    /// A list, interned into the table.
    fn list(&mut self, what: &'static str) -> Option<List> {
        self.tys_into_scratch(what)?;
        self.accept(self.tys.intern_list_shared(self.scratch.as_slice()).map_err(E::table))
    }
    fn intern(&mut self, n: PNode) -> Option<()> {
        let t = self.accept(self.tys.intern_shared(n).map_err(E::table))?;
        self.locals.push(t, self.scratch_alloc);
        Some(())
    }

    /// One term of the record's table, interned, its children by earlier indices only.
    fn node(&mut self) -> Option<()> {
        let tag = self.u8("a term's tag")?;
        if tag == T_DYNAMIC {
            return self.node_dynamic();
        }
        if tag == T_RECORD_DEFAULTS {
            return self.node_record_defaults();
        }
        let n = match tag {
            T_BOOL | T_CHAR | T_INT | T_UINT | T_FLOAT | T_STR | T_NEVER | T_ERROR | T_PARAM | T_CONST_PARAM => self.node_scalar(tag)?,
            T_TUPLE | T_REF | T_OUT_REF | T_PTR | T_ARRAY | T_SLICE | T_PAT | T_ADT | T_FNDEF | T_FNPTR => self.node_compound(tag)?,
            T_ALIAS | T_OPAQUE | T_CONST_VALUE | T_EX_TRAIT | T_EX_PROJ | T_EX_AUTO | T_FOREIGN => self.node_item(tag)?,
            T_RECORD | T_UNION => self.node_structural(tag)?,
            byte => return self.fail_byte("a term's tag", byte),
        };
        self.intern(n)
    }

    #[inline(never)]
    fn node_dynamic(&mut self) -> Option<()> {
        // Through the table's own constructor, which keeps the one canonical form.
        self.tys_into_scratch("a trait object's predicates")?;
        let t = self.accept(self.tys.dynamic_shared(self.scratch.as_slice()).map_err(E::table))?;
        self.locals.push(t, self.scratch_alloc);
        Some(())
    }

    #[inline(never)]
    fn node_record_defaults(&mut self) -> Option<()> {
        let s = blaze_typeck::RecordSchema(self.u64("a record's schema")?);
        let dtag = self.u64("a record's defaults tag")?;
        let n = self.u32("a record's field name count")?;
        self.record_field_names(s, n)?;
        let l = self.list("a record's fields")?;
        let t = self.accept(self.tys.intern_record_with_defaults_shared(s, l, dtag).map_err(E::table))?;
        self.locals.push(t, self.scratch_alloc);
        Some(())
    }

    #[inline(never)]
    fn node_scalar(&mut self, tag: u8) -> Option<PNode> {
        Some(match tag {
            T_BOOL => PNode::Bool,
            T_CHAR => PNode::Char,
            T_INT => PNode::Int(self.tagged("an integer type", "an integer type", int_of)?),
            T_UINT => PNode::Uint(self.tagged("an unsigned integer type", "an unsigned integer type", uint_of)?),
            T_FLOAT => PNode::Float(match self.u8("a float type")? {
                0 => FloatTy::F16,
                1 => FloatTy::F32,
                2 => FloatTy::F64,
                3 => FloatTy::F128,
                byte => return self.fail_byte("a float type", byte),
            }),
            T_STR => PNode::Str,
            T_NEVER => PNode::Never,
            T_ERROR => PNode::Error,
            T_PARAM => PNode::Param(self.u32("a parameter's index")?),
            T_CONST_PARAM => PNode::ConstParam(self.u32("a const parameter's index")?),
            byte => return self.fail_byte("a term's tag", byte),
        })
    }

    #[inline(never)]
    fn node_compound(&mut self, tag: u8) -> Option<PNode> {
        const W: &str = "a term";
        Some(match tag {
            T_TUPLE => PNode::Tuple(self.list("a tuple's elements")?),
            T_REF => {
                let m = self.tagged("a reference's mutability", "a mutability", mutbl_of)?;
                PNode::Ref(m, self.ty(W)?)
            }
            T_OUT_REF => PNode::OutRef(self.ty(W)?),
            T_PTR => {
                let m = self.tagged("a pointer's mutability", "a mutability", mutbl_of)?;
                PNode::Ptr(m, self.ty(W)?)
            }
            T_ARRAY => {
                let e = self.ty(W)?;
                PNode::Array(e, self.ty(W)?)
            }
            T_SLICE => PNode::Slice(self.ty(W)?),
            T_PAT => {
                let base = self.ty(W)?;
                PNode::Pat(base, self.list("a pattern type's ranges")?)
            }
            T_ADT => {
                let k = self.key("an ADT's key")?;
                PNode::Adt(k, self.list("an ADT's arguments")?)
            }
            T_FNDEF => {
                let k = self.key("a fn item's key")?;
                PNode::FnDef(k, self.list("a fn item's arguments")?)
            }
            T_FNPTR => {
                let h = self.tagged("a fn pointer's header", "a fn header", tc::FnPtrHeader::from_bits)?;
                let l = self.list("a fn pointer's inputs and output")?;
                PNode::FnPtr(l, h)
            }
            byte => return self.fail_byte("a term's tag", byte),
        })
    }

    #[inline(never)]
    fn node_item(&mut self, tag: u8) -> Option<PNode> {
        Some(match tag {
            T_ALIAS => {
                let trait_ = self.key("a projection's trait")?;
                let name = self.name("a projection's name")?;
                PNode::Alias { trait_, name, args: self.list("a projection's arguments")? }
            }
            T_OPAQUE => {
                let k = self.key("an opaque type's key")?;
                let tag = self.u8("an opaque type's defining head kind")?;
                let lib = self.lib("an opaque type's defining library item")?;
                let owner = self.key("an opaque type's checker owner")?;
                let index = self.u32("an opaque type's tagged ordinal")?;
                let want = match tag {
                    1 => Want::Head(lib),
                    4 => Want::Fn(lib),
                    5 => Want::Members(lib),
                    6 => Want::MemberFn(lib, owner),
                    byte => return self.fail_byte("an opaque type's defining head kind", byte),
                };
                let origin = OpaqueOrigin { want, owner, index };
                self.accept(origin.check(k))?;
                with alloc = self.alloc {
                    self.origins.0.push((k, origin));
                }
                PNode::Opaque(k, self.list("an opaque type's arguments")?)
            }
            T_CONST_VALUE => {
                let ty = self.ty(NODE_ITEM_TERM)?;
                PNode::ConstValue { ty, bits: self.u128("a const value's bits")? }
            }
            T_EX_TRAIT => {
                let k = self.key("a trait object's principal")?;
                PNode::ExTrait(k, self.list("a principal's arguments")?)
            }
            T_EX_PROJ => {
                let trait_ = self.key("a trait object's projection trait")?;
                let name = self.name("a trait object's projection name")?;
                let args = self.list("a trait object's projection arguments")?;
                PNode::ExProj { trait_, name, args, term: self.ty(NODE_ITEM_TERM)? }
            }
            T_EX_AUTO => PNode::ExAuto(self.key("a trait object's auto trait")?),
            T_FOREIGN => PNode::Foreign(self.key("an extern type")?),
            byte => return self.fail_byte("a term's tag", byte),
        })
    }

    #[inline(never)]
    fn node_structural(&mut self, tag: u8) -> Option<PNode> {
        Some(match tag {
            T_RECORD => {
                let s = blaze_typeck::RecordSchema(self.u64("a record's schema")?);
                let n = self.u32("a record's field name count")?;
                self.record_field_names(s, n)?;
                PNode::Record(s, self.list("a record's fields")?)
            }
            T_UNION => PNode::Union(self.list("a union's members")?),
            byte => return self.fail_byte("a term's tag", byte),
        })
    }

    fn record_field_names(&mut self, schema: blaze_typeck::RecordSchema, n: u32) -> Option<()> {
        let alloc = self.scratch_alloc;
        with alloc = alloc {
            let capacity = self.accept(usize::try_from(n).map_err(|_| E::TooBig { what: "a record's field names" }))?.min(INITIAL_ROWS);
            let mut names = guard(CapVec::with_capacity(capacity), alloc);
            for _ in 0..n {
                names.0.push(self.name("a record's field name")?);
            }
            if n > 0 || schema == blaze_typeck::RecordSchema::EMPTY {
                self.accept(self.tys.register_record_schema_shared(schema, names.0.as_slice()).map_err(E::table))?;
            }
        }
        Some(())
    }

    fn named_tys_own(&mut self, what: &'static str) -> Option<OwnedVec<'static, (Name, PTy)>> {
        self.own(what, |r| Some((r.name(what)?, r.ty(what)?)))
    }
    fn named_keys_own(&mut self, what: &'static str) -> Option<OwnedVec<'static, (Name, ItemKey)>> {
        self.own(what, |r| Some((r.name(what)?, r.key(what)?)))
    }
    fn defaults(&mut self) -> Option<OwnedVec<'static, Option<PTy>>> {
        self.own("parameter defaults", |r| r.opt("a parameter default", |r| r.ty("a parameter default")))
    }
    fn const_params_own(&mut self) -> Option<OwnedVec<'static, (u32, PTy)>> {
        self.own("const parameters", |r| Some((r.u32("a const parameter")?, r.ty("a const parameter's type")?)))
    }
    fn self_ty(&mut self) -> Option<SelfTy> {
        match self.u8("a fn's `Self`")? {
            0 => Some(SelfTy::None),
            1 => Some(SelfTy::Trait(self.lib("a fn's `Self` trait")?)),
            2 => {
                let t = self.ty("a fn's `Self` type")?;
                let tr = self.opt("`Self`'s trait", |r| Some((r.lib("`Self`'s trait")?, r.list("`Self`'s trait arguments")?)))?;
                Some(SelfTy::Ty(t, tr))
            }
            byte => self.fail_byte("a fn's `Self`", byte),
        }
    }
    /// `Out::scope`'s fields, into the reader's allocator (`FnHead`, `MemberFrame`).
    fn scope_own(&mut self) -> Option<(OwnedVec<'static, (Name, u32)>, OwnedVec<'static, (u32, PTy)>, OwnedVec<'static, ParamBound>, SelfTy)> {
        let params = self.own("a fn's parameters in scope", |r| Some((r.name("a parameter's name")?, r.u32("a parameter's index")?)))?;
        let consts = self.own("const parameters", |r| Some((r.u32("a const parameter")?, r.ty("a const parameter's type")?)))?;
        let bounds = self.own("a fn's parameter bounds", |r| {
            let param = r.u32("a bound's parameter")?;
            let trait_ = r.lib("a bound's trait")?;
            Some(ParamBound { param, trait_, args: r.list("a parameter bound's arguments")? })
        })?;
        let self_ = self.self_ty()?;
        Some((params, consts, bounds, self_))
    }
    fn clause(&mut self) -> Option<PClause> {
        Some(match self.u8("a clause's tag")? {
            0 => {
                let trait_ = self.key("a trait clause's trait")?;
                PClause::Trait { trait_, args: self.list("a trait clause's arguments")? }
            }
            1 => {
                let trait_ = self.key("a projection clause's trait")?;
                let args = self.list("a projection clause's arguments")?;
                let name = self.name("a projection clause's name")?;
                PClause::Projection { trait_, args, name, term: self.ty("a projection clause's term")? }
            }
            2 => {
                let cond = self.key("a const clause's condition")?;
                PClause::Const { cond, args: self.list("a const clause's arguments")? }
            }
            3 => {
                let ty = self.ty("a type outlives clause's type")?;
                PClause::TypeOutlives { ty, region: self.rregion()? }
            }
            4 => {
                let long = self.rregion()?;
                PClause::RegionOutlives { long, short: self.rregion()? }
            }
            5 => {
                let container = self.ty("a for-fields clause's container")?;
                let trait_ = self.key("a for-fields clause's trait")?;
                PClause::ForFields { container, trait_, args: self.list("a for-fields clause's arguments")? }
            }
            6 => {
                let row = self.ty("a row-lacks clause's row")?;
                let field = self.name("a row-lacks clause's field")?;
                PClause::RowLacks { row, field }
            }
            byte => return self.fail_byte("a clause's tag", byte),
        })
    }
    /// A head's clauses, boxed where they are made ([`HeadPreds`]): what `opt` and the head's
    /// constructor move is the box.
    fn preds(&mut self) -> Option<HeadPreds> {
        let clauses = self.own("where-clauses", |r| r.clause())?;
        let conds = self.own("`where const` conditions", |r| Some(lf::ConstIdx(r.u32("a `where const` condition")?)))?;
        Some(blaze_own::Box::new_in(Preds::decoded(clauses, conds, self.alloc), self.alloc))
    }
    fn region(&mut self) -> Option<Region> {
        let tag = self.u8("a region's tag")?;
        let n = self.u32("a region's index")?;
        Some(match tag {
            0 => Region::Static,
            1 => Region::Named(n),
            2 => Region::Anon(n),
            3 => Region::Hidden(n),
            byte => return self.fail_byte("a region's tag", byte),
        })
    }
    /// [`Out::life`] read back.
    fn life<T>(&mut self, what: &'static str, one: impl FnOnce(&mut Self) -> Option<T>) -> Option<Option<Result<T, LifeRefusal>>> {
        Some(match self.u8(what)? {
            0 => None,
            1 => Some(Ok(one(self)?)),
            2 => Some(Err(self.refusal()?)),
            byte => return self.fail_byte(what, byte),
        })
    }
    /// [`Out::refusal`] read back.
    fn refusal(&mut self) -> Option<LifeRefusal> {
        use LifeRefusal as R;
        let tag = self.u8("a lifetime refusal's rule")?;
        let a = self.u32("a lifetime refusal's first field")?;
        let b = self.u32("a lifetime refusal's second field")?;
        let at = blaze_surface::Range::new(a, b);
        Some(match tag {
            0 => R::NoHead,
            1 => R::Text,
            2 => R::Form,
            3 => R::TypeTable,
            4 => R::UnknownAdt,
            5 => R::ParamCount { text: a, head: b },
            6 => R::FieldCount { text: a, head: b },
            7 => R::TypeNode,
            8 => R::Bound,
            9 => R::Unaligned { at },
            10 => R::Unresolved { at },
            11 => R::Alias { at },
            12 => R::DefaultWithPositions { at },
            13 => R::LifetimeArgs { at },
            14 => R::TwoLifetimesOneOrigin { at },
            15 => R::UnknownLifetime { at },
            16 => R::ElisionUndecided { at },
            17 => R::ElidedInField { at },
            18 => R::ObjectDefault { at },
            19 => R::SelfRegions { at },
            byte => return self.fail_byte("a lifetime refusal's rule", byte),
        })
    }
    /// A trait's or an impl's lifetime part (form 10).
    fn container_life(&mut self) -> Option<Option<Result<ContainerLife, LifeRefusal>>> {
        self.life("a container's lifetime part", |r| {
            let lifetimes = r.u32("a container's lifetimes")?;
            let elided = r.u32("a container's elided lifetimes")?;
            let self_regions = r.own("a container's self regions", |r| r.region())?;
            let bounds = r.own("a container's lifetime bounds", |r| Some((r.region()?, r.region()?)))?;
            let names = r.own("a container's lifetime names", |r| Some((r.u64("a lifetime's name")?, r.u32("a lifetime's index")?)))?;
            Some(ContainerLife { lifetimes, elided, self_regions, bounds, names })
        })
    }

    /// [`Out::regions_section`] read back. Every length is checked here, once: the arity table
    /// in strict key order, each column laid again over its type by the one counter (a slot
    /// short or long is [`HeadRecordError::Regions`]), each `Param` inside the head's count,
    /// clauses by `nth` and fields by (variant, field) strictly ascending ([`check_parts`]).
    #[inline(never)]
    fn regions_arity(&mut self) -> Option<ArityTable> {
        let adts = self.own("a head's region arity: ADTs", |r| Some((r.key("an ADT's key")?, r.u32("an ADT's lifetime count")?)))?;
        let opaques = self.own("a head's region arity: opaque types", |r| Some((r.key("an opaque type's key")?, r.u32("an opaque type's captures")?)))?;
        let aliases = self.own("a head's region arity: projections", |r| {
            Some((r.key("a projection's trait")?, r.name("a projection's name")?, r.u32("a projection's lifetime count")?))
        })?;
        let traits = self.own("a head's region arity: traits", |r| Some((r.key("a trait's key")?, r.u32("a trait's lifetime count")?)))?;
        if !adts.windows(2).all(|w| matches!(w, [a, b] if a.0 < b.0))
            || !opaques.windows(2).all(|w| matches!(w, [a, b] if a.0 < b.0))
            || !aliases.windows(2).all(|w| matches!(w, [a, b] if (a.0, a.1) < (b.0, b.1)))
            || !traits.windows(2).all(|w| matches!(w, [a, b] if a.0 < b.0))
        {
            return self.fail(E::Shape { what: "a head's region arity table is not in strict key order" });
        }
        Some(ArityTable { adts, opaques, aliases, traits })
    }

    #[inline(never)]
    fn regions_clauses(&mut self, arity: &ArityTable, regions: &mut HeadRegions<Mem>) -> Option<()> {
        regions.sig = self.opt("a head's signature column", |r| r.rcol(arity, "a head's signature column"))?;
        regions.written_output = self.opt("a head's written output column", |r| r.rcol(arity, "a head's written output column"))?;
        let clauses = self.count("a head's clause columns")?;
        for _ in 0..clauses {
            let nth = self.u32("a clause column's place")?;
            let binders = self.u32("a clause column's binders")?;
            let col = self.rcol(arity, "a clause's column")?;
            regions.clauses.push(ClauseRegions { nth, binders, col });
        }
        let outlives = self.count("a head's outlives clauses")?;
        for _ in 0..outlives {
            let c = match self.u8("an outlives clause's form")? {
                0 => ROutlives::Type { clause: self.u32("a type outlives clause's clause")?, region: self.rregion()? },
                1 => ROutlives::Region { long: self.rregion()?, short: self.rregion()? },
                byte => return self.fail_byte("an outlives clause's form", byte),
            };
            regions.outlives.push(c);
        }
        Some(())
    }

    #[inline(never)]
    fn regions_members(&mut self, arity: &ArityTable, regions: &mut HeadRegions<Mem>) -> Option<()> {
        let fields = self.count("a head's field columns")?;
        for _ in 0..fields {
            let variant = self.u32("a field column's variant")?;
            let field = self.u32("a field column's field")?;
            let col = self.rcol(arity, "a field's column")?;
            regions.fields.push((variant, field, col));
        }
        regions.impl_header = self.opt("an impl's header columns", |r| {
            let self_ = r.rcol(arity, "an impl's self type column")?;
            let trait_ = r.opt("an impl's trait reference column", |r| r.rcol(arity, "an impl's trait reference column"))?;
            Some((self_, trait_))
        })?;
        let assocs = self.count("an impl's associated type columns")?;
        for _ in 0..assocs {
            let name = self.name("an impl's associated type's name")?;
            let col = self.rcol(arity, "an impl's associated type column")?;
            regions.impl_assoc.push((name, col));
        }
        regions.opaque_captures = self.opt("an opaque type's captures", |r| r.u32("an opaque type's captures"))?;
        Some(())
    }

    #[inline(never)]
    fn regions_section(&mut self) -> Option<FiledRegions> {
        let arity = self.regions_arity()?;
        let params = self.rparams()?;
        let mut regions = HeadRegions::new_in(params, self.alloc);
        self.regions_clauses(&arity, &mut regions)?;
        self.regions_members(&arity, &mut regions)?;
        self.accept(check_parts(&regions))?;
        Some(FiledRegions::of(regions, arity, self.alloc))
    }
    /// [`Out::rparams`] read back: late indices strictly ascending and inside the count.
    fn rparams(&mut self) -> Option<LifetimeParams<Mem>> {
        let what = "a head's lifetime parameters";
        let count = self.u32("a head's lifetime parameter count")?;
        let mut params = LifetimeParams::new_in(count, self.alloc);
        let late = self.count("a head's late-bound lifetimes")?;
        let mut last: Option<u32> = None;
        for _ in 0..late {
            let i = self.u32("a late-bound lifetime")?;
            if last.is_some_and(|l| l >= i) {
                return self.fail(E::Shape { what: "a head's late-bound lifetimes are not in strict order" });
            }
            last = Some(i);
            self.accept(params.set_late(i).map_err(|error| E::regions(what, error)))?;
        }
        let pairs = self.count("a head's lifetime outlives pairs")?;
        for _ in 0..pairs {
            let long = self.rregion()?;
            let short = self.rregion()?;
            self.accept(params.add_outlives(long, short).map_err(|error| E::regions(what, error)))?;
        }
        Some(params)
    }
    /// [`Out::rcol`] read back and laid over its type with the record's own counts.
    fn rcol(&mut self, arity: &ArityTable, what: &'static str) -> Option<RegionCol<Mem>> {
        let ty = self.ty(what)?;
        let n = self.count(what)?;
        let mut inline = [RRegion::Static; 16];
        if let Some(slice) = inline.get_mut(..n) {
            for slot in slice.iter_mut() {
                *slot = self.rregion()?;
            }
            self.accept(RegionCol::lay(&self.tys.view(), ty, arity, slice, self.alloc).map_err(|error| E::regions(what, error)))
        } else {
            let alloc = self.alloc;
            with alloc = alloc {
                let mut slots = guard(CapVec::with_capacity(n.min(INITIAL_ROWS)), alloc);
                for _ in 0..n {
                    slots.0.push(self.rregion()?);
                }
                self.accept(RegionCol::lay(&self.tys.view(), ty, arity, slots.0.as_slice(), alloc).map_err(|error| E::regions(what, error)))
            }
        }
    }
    fn rregion(&mut self) -> Option<RRegion> {
        Some(match self.u8("a region's form")? {
            0 => RRegion::Static,
            1 => RRegion::Param(self.u32("a region's parameter")?),
            2 => RRegion::Late { binder: self.u32("a late region's binder")?, var: self.u32("a late region's variable")? },
            byte => return self.fail_byte("a region's form", byte),
        })
    }

    fn callable(&mut self) -> Option<tc::effect_row::Callable> {
        let capture = match self.u8("a callable's capture")? {
            0 => CallableCapture::None,
            1 => CallableCapture::Ref,
            2 => CallableCapture::RefMut,
            3 => CallableCapture::Move,
            byte => return self.fail_byte("a callable's capture", byte),
        };
        let base = self.effect_bound("callable effect row")?;
        if base != base.intrinsic_only() {
            return self.fail(E::Shape { what: "callable effect row" });
        }
        let mut row = EffectRowSet::concrete(base);
        let what = "a callable's effect variables";
        let count = self.count(what)?;
        if count > MAX_ROW_VARS {
            return self.fail(E::TooBig { what });
        }
        for _ in 0..count {
            let var = EffectVar(self.u32(what)?);
            if row.vars().last().is_some_and(|&last| last >= var) {
                return self.fail(E::Shape { what });
            }
            let Ok(next) = row.union(EffectRowSet::poly(blaze_effects::EffectSet::PURE, var)) else {
                return self.fail(E::TooBig { what });
            };
            row = next;
        }
        Some((capture, row))
    }

    #[inline(never)]
    fn fn_head<'n>(
        &mut self,
        key: ItemKey,
        effects: blaze_effects::ItemRow,
        using_params: UsingParams<'static>,
        text: ReadText<'n>,
        keep_text: Option<&mut dyn FnMut(&str) -> &'n str>,
        verify_text: Option<&mut dyn FnMut(ItemKey, u32, Option<u32>, [u8; 32], &'n str) -> bool>,
    ) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let mode = self.u8("a fn text's mode")?;
        let (text, text_prefix, text_inline, text_len) = match mode {
            0 | 1 => {
                let prefix = mode == 1;
                let want_len = self.u32("a fn text's length")?;
                let want: [u8; 32] = self.array("a fn text's digest")?;
                let text_prefix = prefix.then_some(want_len);
                match text {
                    ReadText::Source(None) => return self.fail(E::NoText),
                    ReadText::Source(Some(text)) => {
                        let ok = match verify_text {
                            Some(check) => check(key, want_len, text_prefix, want, text),
                            None => verify_fn_text(text, want_len, text_prefix, want),
                        };
                        if !ok {
                            return self.fail(E::Text { key, want_len, got_len: text.len() });
                        }
                        (text, text_prefix, false, text.len())
                    }
                    ReadText::Embedded => {
                        let Ok(len) = usize::try_from(want_len) else {
                            return self.fail(E::TooBig { what: "a fn's text" });
                        };
                        ("", text_prefix, false, len)
                    }
                }
            }
            2 => {
                let len = usize::try_from(self.u32("a synthetic fn text's length")?)
                    .ok().or_else(|| self.fail(E::Shape { what: "a synthetic fn's text length overflows usize" }))?;
                let raw = self.take(len, "a synthetic fn's text")?;
                let s = self.accept(record_utf8(raw, "a synthetic fn's text").map_err(InvalidText::diagnostic))?;
                let kept = match keep_text {
                    Some(keep) => keep(s),
                    None => match text {
                        ReadText::Embedded => "",
                        ReadText::Source(Some(given)) if given == s => given,
                        ReadText::Source(_) => return self.fail(E::NoText),
                    },
                };
                (kept, None, true, len)
            }
            byte => return self.fail_byte("a fn text's mode", byte),
        };
        let lib = self.lib("a fn's library key")?;
        let container = self.opt("a fn's container", |r| r.key("a fn's container"))?;
        let parent = self.u32("a fn's parent generics")?;
        let own = self.u32("a fn's own generics")?;
        let declared = self.u32("a fn's declared generics")?;
        let self_param = self.flag("a fn's `self` parameter")?;
        let header = self.tagged("a fn's header", "a fn header", tc::FnPtrHeader::from_bits)?;
        let inputs = self.own("a fn's inputs", |r| r.ty("a fn's input"))?;
        let mut input_names = OwnedVec::with_capacity_in(inputs.len(), self.alloc);
        for _ in &inputs {
            input_names.push_in(self.opt("a fn's input name", |r| r.name("an input name"))?);
        }
        let mut positional_opt_out = OwnedVec::with_capacity_in(inputs.len(), self.alloc);
        for _ in &inputs {
            positional_opt_out.push_in(self.flag("a fn's positional opt-out")?);
        }
        let mut param_defaults = OwnedVec::new_in(self.alloc);
        let mut default_scalars = OwnedVec::new_in(self.alloc);
        if self.flag("a fn's default column")? {
            if inputs.is_empty() {
                return self.fail(E::Shape { what: "an empty parameter default column" });
            }
            for _ in &inputs {
                let (present, scalar) = match self.u8("a parameter default")? {
                    0 => (false, None),
                    1 => return self.fail(E::Shape { what: "a parameter default without scalar bits" }),
                    2 => (true, Some(self.u128("a parameter default's scalar bits")?)),
                    3 => (true, None),
                    byte => return self.fail_byte("a parameter default", byte),
                };
                param_defaults.push_in(present);
                default_scalars.push_in(scalar);
            }
        }
        let mut param_callables = OwnedVec::new_in(self.alloc);
        if self.flag("a fn's callable column")? {
            if inputs.is_empty() {
                return self.fail(E::Shape { what: "an empty callable column" });
            }
            for _ in &inputs {
                param_callables.push_in(self.opt("a callable contract", Self::callable)?);
            }
        }
        let unsafe_hazards = match self.u8("a fn's unsafe hazards")? {
            0 => None,
            1 => Some(UnsafeHazards::Unscoped),
            2 => Some(UnsafeHazards::Invalid),
            3 => {
                let bits = self.u8("scoped unsafe hazards")?;
                if bits == 0 {
                    return self.fail(E::Shape { what: "empty scoped unsafe declaration" });
                }
                Some(UnsafeHazards::Scoped(UnsafeHazardSet::from_bits_exact(bits)))
            }
            byte => return self.fail_byte("a fn's unsafe hazards", byte),
        };
        let output = self.ty("a fn's output")?;
        let has_body = self.flag("a fn's body flag")?;
        let c_variadic = self.flag("a fn's C-variadic flag")?;
        let bits = u16::from_le_bytes(self.array("a fn's qualifiers")?);
        let qualifiers = super::heads::FnQualifiers::from_bits(bits).or_else(|| self.fail(E::Shape { what: "a fn's qualifiers" }))?;
        let const_unstable = self.opt("a fn's `rustc_const_unstable`", |r| {
            r.unstable("a fn's `rustc_const_unstable` feature", "a fn's `rustc_const_unstable` `implied_by`")
        })?;
        let allow_const_fn_unstable = self.own("a fn's `rustc_allow_const_fn_unstable` features", |r| {
            r.name("a `rustc_allow_const_fn_unstable` feature name")
        })?;
        let cost_bits = u16::from_le_bytes(self.array("a fn's cost contract")?);
        let cost = tc::CostContract::from_bits(cost_bits).or_else(|| self.fail(E::Shape { what: "a fn's cost contract" }))?;
        let open_effect_base = self.opt("an open effect row", |r| r.effect_bound("an open effect row's base"))?;
        let linear_type_params = u64::from_le_bytes(self.array("a fn's linear type parameters")?);
        let consumes_params = u64::from_le_bytes(self.array("a fn's consumed parameters")?);
        let param_views = self.own("a fn's parameter views", |r| {
            let idx = u16::from_le_bytes(r.array("a parameter view's index")?);
            let masks = r.array("a parameter view's field masks")?;
            let view = tc::FieldView::from_bytes(masks);
            if view.to_bytes() != masks {
                return r.fail(E::Shape { what: "a parameter view's field masks" });
            }
            Some((idx, view))
        })?;
        let fn_ptr_effects = self.own("a fn's pointer effect bounds", |r| {
            let idx = r.u32("a function-pointer input slot")?;
            Some((idx, r.effect_bound("a function-pointer effect bound")?))
        })?;
        let effect_type_params = self.own("a fn's type-parameter effect bounds", |r| {
            let idx = r.u32("an effect-bounded type parameter's index")?;
            let row = blaze_effects::ItemRow::from_bytes(r.array("a type parameter's declared effect row")?)
                .or_else(|| r.fail(E::Shape { what: "a type parameter's declared effect row" }))?;
            Some((idx, row))
        })?;
        let legacy_const_generics = self.own("a fn's legacy const generic positions", |r| r.u32("a legacy const generic position"))?;
        let explicit_empty_using = self.flag("a fn's explicit empty `using {}` flag")?;
        let return_regions = self.own("a fn's return region annotations", |r| r.name("a return region name"))?;
        let param_regions = self.own("a fn's parameter region annotations", |r| {
            let idx = r.u32("a parameter region's index")?;
            let reg = r.name("a parameter region's name")?;
            Some((idx, reg))
        })?;
        let module = self.lib("a fn's module")?;
        let (params, consts, bounds, self_) = self.scope_own()?;
        let self_assoc = self.named_tys_own("a fn's `Self` associated types")?;
        let preds = self.opt("a fn's where-clauses", |r| r.preds())?;
        let static_ = self.opt("a static's mutability", |r| r.tagged("a static's mutability", "a mutability", mutbl_of))?;
        let misses = self.fn_head_misses(text_len)?;
        let head = FnHead {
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
            unsafe_hazards,
            output,
            return_regions,
            param_regions,
            has_body,
            module,
            params,
            consts,
            bounds,
            self_,
            self_assoc,
        };
        self.accept(validate_signature_columns(&head, self.tys.view()))?;
        let head = blaze_own::Box::new_in(head, self.alloc);
        Some(self.box_head(Head::Fn { key, head, preds, static_, regions: None, misses }))
    }

    #[inline(never)]
    fn fn_head_misses(&mut self, text_len: usize) -> Option<OwnedVec<'static, HeadMiss>> {
        self.own("a fn's signature misses", |r| {
            let at = blaze_surface::Range::new(r.u32("a signature miss's start")?, r.u32("a signature miss's end")?);
            if at.start > at.end || usize::try_from(at.end).map_or(true, |end| end > text_len) {
                return r.fail(E::Shape { what: "a signature miss's range is not within the fn's text" });
            }
            let words = r.text("a signature miss's words")?.into();
            let of = match r.u8("a signature miss's kind")? {
                0 => MissOf::Type,
                1 => MissOf::Trait,
                2 => MissOf::ViewField,
                _invalid => return r.fail(E::Shape { what: "a signature miss of no known kind" }),
            };
            Some(HeadMiss { at, words, of })
        })
    }

    #[inline(never)]
    fn adt<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.lib("an ADT's key")?;
        let kind = match self.u8("an ADT's kind")? {
            0 => tc::AdtKind::Struct,
            1 => tc::AdtKind::Enum,
            2 => tc::AdtKind::Union,
            byte => return self.fail_byte("an ADT's kind", byte),
        };
        let generics = self.u32("an ADT's generics")?;
        let declared_variance = self.own("an ADT's declared variances", |r| {
            use blaze_zir::TypeParamVariance;
            match r.u8("a declared variance")? {
                0 => Some(TypeParamVariance::Inferred),
                1 => Some(TypeParamVariance::Covariant),
                2 => Some(TypeParamVariance::Contravariant),
                3 => Some(TypeParamVariance::Invariant),
                byte => r.fail_byte("a declared variance", byte),
            }
        })?;
        let mut variant_non_exhaustive = OwnedVec::new_in(self.alloc);
        let variants = self.own("an ADT's variants", |r| {
            let key = r.key("a variant's key")?;
            let name = r.name("a variant's name")?;
            let ctor = match r.u8("a variant's constructor kind")? {
                0 => tc::CtorKind::Braces,
                1 => tc::CtorKind::Tuple,
                2 => tc::CtorKind::Unit,
                byte => return r.fail_byte("a variant's constructor kind", byte),
            };
            let is_cold = r.flag("a variant's cold marker")?;
            let marked = r.flag("a variant's non-exhaustive marker")?;
            if marked && kind != tc::AdtKind::Enum {
                return r.fail(E::Shape { what: "a non-enum has a non-exhaustive variant" });
            }
            variant_non_exhaustive.push_in(marked);
            let start = r.u32("a variant's first field")?;
            let len = r.u32("a variant's field count")?;
            Some(tc::Variant { key, name, ctor, is_cold, fields: List { start, len } })
        })?;
        let fields = self.own("an ADT's fields", |r| Some(tc::Field { name: r.name("a field's name")?, ty: r.ty("a field's type")? }))?;
        let field_vis = self.own("an ADT's field visibilities", |r| {
            let byte = r.u8("an ADT's field visibility")?;
            MemberVis::of_byte(byte).or_else(|| r.fail_byte("an ADT's field visibility", byte))
        })?;
        let repr = self.repr()?;
        let valid = blaze_build::layout::ValidRange {
            start: self.opt("an ADT's valid range start", |r| r.u128("a valid range start"))?,
            end: self.opt("an ADT's valid range end", |r| r.u128("a valid range end"))?,
        };
        let args = self.flag("an ADT's `#[blaze::args]` mark")?;
        let capability = self.flag("an ADT's `#[blaze::capability]` mark")?;
        let handle = self.flag("an ADT's `#[blaze::handle]` mark")?;
        let sans_io = self.flag("an ADT's `#![blaze::sans_io]` scope mark")?;
        let coarse_key = self.flag("an ADT's `#[blaze::coarse_key]` mark")?;
        let pod = self.flag("an ADT's `#[blaze::pod]` mark")?;
        let zeroable = self.flag("an ADT's `#[blaze::zeroable]` mark")?;
        let immovable = self.flag("an ADT's `#[blaze::immovable]` mark")?;
        let reflect = self.flag("an ADT's `#[blaze::reflect]` mark")?;
        let soa = self.flag("an ADT's `#[blaze::soa]` mark")?;
        let non_exhaustive = self.flag("an ADT's `#[non_exhaustive]` mark")?;
        let linear_byte = self.u8("an ADT's linearity marks")?;
        let linear = super::heads::LinearMarks::from_byte(linear_byte).or_else(|| self.fail(E::Byte { what: "an ADT's linearity marks", byte: linear_byte }))?;
        let marks = self.coherence_marks()?;
        let always_sized = self.flag("an ADT's syntactic always-sized flag")?;
        let lifetimes = self.u32("an ADT's declared lifetime arity")?;
        let (field_region_at, field_region_list) = with alloc = self.alloc {
            let mut field_region_at = Covariant::new(CapVec::with_capacity(fields.len()), self.alloc);
            let mut field_region_list = Covariant::new(CapVec::new(), self.alloc);
            for _ in &fields {
                if self.flag("a field's region row is present")? {
                    let len = self.count("a field's region count")?;
                    let too_big = || E::TooBig { what: "an ADT's field regions" };
                    let start = self.accept(u32::try_from(field_region_list.len()).map_err(|_| too_big()))?;
                    let count = self.accept(u32::try_from(len).map_err(|_| too_big()))?;
                    start.checked_add(count).or_else(|| self.fail(too_big()))?;
                    field_region_at.push((start, count));
                    for _ in 0..len {
                        field_region_list.push(self.field_region(lifetimes, generics)?);
                    }
                } else {
                    field_region_at.push(super::borrows::NO_ROW);
                }
            }
            (field_region_at, field_region_list)
        };
        let discrs = self.own("an enum's discriminants", |r| Some(i128::from_le_bytes(r.array("a discriminant")?)))?;
        let defaults = self.defaults()?;
        let const_params = self.const_params_own()?;
        let field_defaults = self.own("an ADT's field defaults", |r| r.opt("a field default", |r| r.key("a field default's key")))?;
        let preds = self.opt("an ADT's where-clauses", |r| r.preds())?;
        let life = self.life("an ADT's lifetime part", |r| {
            let variances = r.own("an ADT's variances", |r| {
                let variance = match r.u8("a variance")? {
                    0 => Variance::Co,
                    1 => Variance::Contra,
                    2 => Variance::In,
                    byte => return r.fail_byte("a variance", byte),
                };
                Some(LifeVariance { variance, computed: r.flag("a variance's computed flag")? })
            })?;
            let bounds = r.own("an ADT's lifetime bounds", |r| Some((r.region()?, r.region()?)))?;
            let fields = r.own("an ADT's field regions", |r| r.region())?;
            let field_ends = r.own("an ADT's field region ends", |r| r.u32("a field region end"))?;
            Some(AdtLife { lifetimes, variances, bounds, fields, field_ends })
        })?;
        let fieldless = self.opt("a fieldless enum's variant count", |r| r.u32("a fieldless enum's variant count"))?;
        let field_regions = super::borrows::FieldRegions::new(field_region_at, field_region_list, self.alloc);
        let field_index = AdtRow::index_fields(&fields, self.alloc);
        let row = AdtRow { kind, generics, declared_variance, variants, variant_non_exhaustive, fields, field_index, field_vis, repr, valid, discrs, args, capability, handle, sans_io, coarse_key, pod, zeroable, immovable, reflect, soa, non_exhaustive, linear, marks, always_sized, lifetimes, field_regions };
        self.accept(row.validate_variant_keys(checker_of(key), self.scratch_alloc).map_err(|what| E::Shape { what }))?;
        if row.field_vis.len() != row.fields.len() {
            return self.fail(E::Shape { what: "an ADT's field visibilities are not one per field" });
        }
        if !field_defaults.is_empty() && field_defaults.len() != row.fields.len() {
            return self.fail(E::Shape { what: "an ADT's field defaults are not one per field" });
        }
        Some(self.box_head(Head::Adt { key, row, defaults, const_params, field_defaults, preds, life, fieldless, regions: None }))
    }

    fn repr(&mut self) -> Option<ReprAttrs> {
        let bits = self.u8("an ADT's repr flags")?;
        if bits & !0x1f != 0 {
            return self.fail(E::Byte { what: "an ADT's repr flags", byte: bits });
        }
        let int = match self.u8("an ADT's integer repr")? {
            0 => None,
            1 => Some(IntRepr::Signed(self.tagged("an integer repr", "an integer type", int_of)?)),
            2 => Some(IntRepr::Unsigned(self.tagged("an integer repr", "an unsigned integer type", uint_of)?)),
            byte => return self.fail_byte("an ADT's integer repr", byte),
        };
        let packed = self.opt("an ADT's `packed`", |r| r.u8("an ADT's `packed`"))?;
        let align = self.opt("an ADT's `align`", |r| r.u8("an ADT's `align`"))?;
        let wire_version = self.opt("an ADT's `wire` version", |r| {
            let lo = r.u8("an ADT's `wire` version lo")?;
            let hi = r.u8("an ADT's `wire` version hi")?;
            Some(u16::from_le_bytes([lo, hi]))
        })?;
        let repr = ReprAttrs {
            c: bits & 1 != 0,
            int,
            transparent: bits & 2 != 0,
            packed,
            align,
            simd: bits & 4 != 0,
            hide_niche: bits & 8 != 0,
            soa: bits & 16 != 0,
            wire_version,
        };
        self.accept(crate::front_words::check_repr(repr).map_err(|what| E::Shape { what }))
    }

    fn member(&mut self) -> Option<MemberFacts> {
        let name = self.name("a member's name")?;
        let shape = match self.u8("a member's shape")? {
            0 => MemberShape::Const,
            1 => MemberShape::Type { generic: self.flag("an associated type's generic flag")? },
            2 => {
                let receiver = match self.u8("a member fn's receiver")? {
                    0 => Receiver::Absent,
                    1 => Receiver::Value,
                    2 => Receiver::Ref,
                    3 => Receiver::RefMut,
                    4 => Receiver::Box,
                    5 => Receiver::Rc,
                    6 => Receiver::Arc,
                    7 => Receiver::PinOfPointer,
                    8 => Receiver::Other,
                    byte => return self.fail_byte("a member fn's receiver", byte),
                };
                let own_non_lifetime_params = self.u32("a member fn's parameters")?;
                let bits = self.u8("a member fn's flags")?;
                if bits & !0x0f != 0 {
                    return self.fail(E::Byte { what: "a member fn's flags", byte: bits });
                }
                MemberShape::Fn(FnFacts {
                    receiver,
                    own_non_lifetime_params,
                    where_self_sized: bits & 1 != 0,
                    is_async: bits & 2 != 0,
                    opaque_return: bits & 4 != 0,
                    self_outside_receiver: bits & 8 != 0,
                })
            }
            3 => MemberShape::Unread(match self.u8("a member's unread form")? {
                0 => Unread::TypedReceiver,
                1 => Unread::SignatureType,
                byte => return self.fail_byte("a member's unread form", byte),
            }),
            byte => return self.fail_byte("a member's shape", byte),
        };
        Some(MemberFacts { name, shape })
    }

    fn super_lifetime(&mut self) -> Option<SuperLifetime> {
        match self.u8("a supertrait lifetime argument's kind")? {
            0 => Some(SuperLifetime::Static),
            1 => Some(SuperLifetime::Param(self.u32("a supertrait lifetime parameter")?)),
            2 => Some(SuperLifetime::Other),
            byte => self.fail_byte("a supertrait lifetime argument's kind", byte),
        }
    }
    fn super_lifetimes(&mut self) -> Option<SuperLifetimes> {
        let edges = self.own("a trait's supertrait lifetime edges", |r| {
            let k = r.lib("a supertrait's key")?;
            let start = r.u32("a supertrait's lifetime args start")?;
            let end = r.u32("a supertrait's lifetime args end")?;
            Some((k, start, end))
        })?;
        let args = self.own("a trait's supertrait lifetime arguments", |r| r.super_lifetime())?;
        let alias_outlives = self.own("a trait's alias outlives lifetimes", |r| r.super_lifetime())?;
        for &(_, start, end) in edges.iter() {
            if start > end || usize::try_from(end).map_or(true, |e| e > args.len()) {
                return self.fail(E::Shape { what: "a supertrait's lifetime argument range is past its arguments" });
            }
        }
        Some(SuperLifetimes { edges, args, alias_outlives })
    }
    #[inline(never)]
    fn trait_<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.lib("a trait's key")?;
        let generics = self.u32("a trait's generics")?;
        let defaults = self.own("parameter defaults", |r| r.opt("a parameter default", |r| r.ty("a parameter default")))?;
        let assoc = self.own("a trait's associated types", |r| r.name("an associated type's name"))?;
        let fns = self.named_keys_own("a trait's fns")?;
        let flags = tc::TraitFlags(self.u32("a trait's flags")?);
        let linear_type_params = u64::from_le_bytes(self.array("a trait's linear type parameters")?);
        let effect_type_params = self.own("a trait's type-parameter effect bounds", |r| {
            let idx = r.u32("an effect-bounded type parameter's index")?;
            let row = blaze_effects::ItemRow::from_bytes(r.array("a type parameter's declared effect row")?)
                .or_else(|| r.fail(E::Shape { what: "a type parameter's declared effect row" }))?;
            Some((idx, row))
        })?;
        let marks = self.coherence_marks()?;
        let all_self_defaults = self.flag("a trait's parameters all default to Self")?;
        let capability = self.flag("a trait's capability marker")?;
        let members = self.own("a trait's member facts", |r| r.member())?;
        let self_outlives_params = self.own("a trait's `Self` outlives lifetime parameters", |r| r.u32("a trait's `Self` outlives lifetime parameter"))?;
        let head = TraitHead { generics, defaults, assoc, fns, flags, linear_type_params, effect_type_params, members, marks, all_self_defaults, capability, self_outlives_params };
        if head.all_self_defaults != super::heads::all_self_defaults(&head.defaults, self.tys.view()) {
            return self.fail(E::Shape { what: "a trait's Self-default flag disagrees with its parameter defaults" });
        }
        let extra = self.opt("a trait's members part", |r| {
            let supertraits = r.own("a trait's supertrait clauses", |r| r.clause())?;
            let assoc = r.own("a trait's associated type rows", |r| {
                let name = r.name("an associated type's name")?;
                let item = r.key("an associated type's key")?;
                let default = r.opt("an associated type's default", |r| r.ty("an associated type's default"))?;
                Some(tc::AssocTyDef { name, item, default })
            })?;
            let consts = r.named_keys_own("a trait's associated constants")?;
            Some(TraitExtra { supertraits, assoc, consts })
        })?;
        let supers = self.own("a trait's supertraits", |r| Some((r.lib("a supertrait")?, r.list("a supertrait's arguments")?)))?;
        let super_lifetimes = self.opt("a trait's supertrait lifetimes", |r| r.super_lifetimes())?;
        let const_params = self.const_params_own()?;
        let preds = self.opt("a trait's where-clauses", |r| r.preds())?;
        let mut assoc_side = OwnedVec::with_capacity_in(head.assoc.len(), self.alloc);
        for &name in &head.assoc {
            let generics = self.opt("an associated type's parameter count", |r| r.u32("an associated type's parameter count"))?;
            let where_ = self.opt("an associated type's outlives clauses", |r| {
                let n = r.count("an associated type's outlives clauses")?;
                let mut clauses = [Outlives { subject: Outlived::SelfTy, lifetime: Name(0) }; super::gat::MOST_OUTLIVES];
                let Some(kept) = clauses.get_mut(..n) else { return r.fail(E::Shape { what: "more outlives clauses than an associated type keeps" }) };
                for c in kept.iter_mut() {
                    let subject = match r.u8("an outlives clause's subject")? {
                        0 => Outlived::SelfTy,
                        1 => Outlived::Type(r.name("an outlives clause's type")?),
                        2 => Outlived::Lifetime(r.name("an outlives clause's lifetime")?),
                        byte => return r.fail_byte("an outlives clause's subject", byte),
                    };
                    *c = Outlives { subject, lifetime: r.name("an outlives clause's bound")? };
                }
                Some(AssocWhere::of(kept))
            })?;
            let consts = self.opt("an associated type's const parameters", |r| r.const_params_own())?;
            let bounds = self.opt("an associated type's item bounds", |r| r.preds())?;
            if bounds.is_some() && !extra.as_ref().is_some_and(|x| x.assoc.iter().any(|a| a.name == name)) {
                return self.fail(E::Shape { what: "an associated type's item bounds with no row in the trait's members part" });
            }
            let regions = match self.u8("an associated type's regions")? {
                0 => AssocRegions::None,
                1 => AssocRegions::Laid(self.regions_section()?),
                2 => {
                    let byte = self.u8("an associated type's unlaid kind")?;
                    let detail = self.array::<{ Unlaid::DETAIL }>("an associated type's unlaid detail")?;
                    let u = Unlaid::of_bytes(byte, detail).or_else(|| self.fail_byte("an associated type's unlaid kind", byte))?;
                    AssocRegions::Unlaid(u)
                }
                3 => AssocRegions::HeadRefused,
                byte => return self.fail_byte("an associated type's regions", byte),
            };
            if !matches!(regions, AssocRegions::None) && !extra.as_ref().is_some_and(|x| x.assoc.iter().any(|a| a.name == name)) {
                return self.fail(E::Shape { what: "an associated type's regions with no row in the trait's members part" });
            }
            assoc_side.push_in(AssocSide { name, generics, where_, consts, bounds, regions });
        }
        let life = self.container_life()?;
        Some(self.box_head(Head::Trait { key, head, extra, supers, super_lifetimes, const_params, preds, assoc_side, life, regions: None }))
    }

    #[inline(never)]
    fn impl_<'n>(&mut self) -> Option<blaze_own::Box<Head<'n>, Mem>> {
        let key = self.key("an impl's key")?;
        let generics = self.u32("an impl's generics")?;
        let self_ty = self.ty("an impl's self type")?;
        let trait_ = self.opt("an impl's trait", |r| r.key("an impl's trait"))?;
        let n = self.count("an impl's trait arguments")?;
        self.scratch.clear();
        self.scratch.push(self_ty, self.scratch_alloc);
        for _ in 0..n {
            let t = self.ty("an impl's trait argument")?;
            self.scratch.push(t, self.scratch_alloc);
        }
        let trait_args = match trait_ {
            None if n == 0 => tc::ArgsAfterSelf::NONE,
            None => return self.fail(E::Shape { what: "an inherent impl with trait arguments" }),
            Some(_) => {
                // The trait reference's whole list, `Self` first, split as the lowering does.
                let with_self = self.accept(self.tys.intern_list_shared(self.scratch.as_slice()).map_err(E::table))?;
                tc::ArgsAfterSelf::split(self.tys.view(), with_self, self_ty)
                    .ok().or_else(|| self.fail(E::Shape { what: "an impl's trait arguments do not follow its self type" }))?
            }
        };
        let assoc = self.named_tys_own("an impl's associated types")?;
        let fns = self.named_keys_own("an impl's fns")?;
        let fn_self = self.own("an impl's fn `self` flags", |r| match r.u8("an impl's fn `self` flag")? {
            0 => Some(false),
            1 => Some(true),
            byte => r.fail_byte("an impl's fn `self` flag", byte),
        })?;
        let fn_vis = self.own("an impl's fn visibilities", |r| {
            let byte = r.u8("an impl's fn visibility")?;
            MemberVis::of_byte(byte).or_else(|| r.fail_byte("an impl's fn visibility", byte))
        })?;
        let unstable = self.own("an impl's unstable members", |r| {
            let name = r.name("an unstable member's name")?;
            let u = r.unstable("an unstable member's feature", "an unstable member's `implied_by`")?;
            Some((name, u))
        })?;
        let consts = self.named_keys_own("an impl's constants")?;
        let polarity = match self.u8("an impl's polarity")? {
            0 => tc::ImplPolarity::Positive,
            1 => tc::ImplPolarity::Negative,
            2 => tc::ImplPolarity::Reservation,
            byte => return self.fail_byte("an impl's polarity", byte),
        };
        let preds = self.opt("an impl's where-clauses", |r| r.preds())?;
        let frame = self.opt("an impl's members' frame", |r| {
            let module = r.lib("a frame's module")?;
            let generics = r.u32("a frame's generics")?;
            let is_const = r.flag("a frame's const")?;
            let const_unstable = r.opt("a frame's `rustc_const_unstable`", |r| {
                r.unstable("a frame's `rustc_const_unstable` feature", "a frame's `rustc_const_unstable` `implied_by`")
            })?;
            let linear_type_params = u64::from_le_bytes(r.array("a frame's linear type parameters")?);
            let effect_type_params = r.own("a frame's type-parameter effect bounds", |r| {
                let idx = r.u32("an effect-bounded type parameter's index")?;
                let row = blaze_effects::ItemRow::from_bytes(r.array("a type parameter's declared effect row")?)
                    .or_else(|| r.fail(E::Shape { what: "a type parameter's declared effect row" }))?;
                Some((idx, row))
            })?;
            let (params, consts, bounds, self_) = r.scope_own()?;
            Some(MemberFrame { module, generics, is_const, const_unstable, linear_type_params, effect_type_params, params, consts, bounds, self_ })
        })?;
        let head = ImplHead { generics, self_ty, trait_, trait_args, assoc, fns, fn_self, fn_vis, unstable, consts, polarity };
        if head.fn_self.len() != head.fns.len() {
            return self.fail(E::Shape { what: "an impl's fn `self` flags are not one per fn" });
        }
        if head.fn_vis.len() != head.fns.len() {
            return self.fail(E::Shape { what: "an impl's fn visibilities are not one per fn" });
        }
        let life = self.container_life()?;
        Some(self.box_head(Head::Impl { key, head, preds, frame, life, regions: None }))
    }
}

#[inline(always)]
fn int_of(b: u8) -> Option<IntTy> {
    IntTy::of_code(u32::from(b))
}

#[inline(always)]
fn uint_of(b: u8) -> Option<UintTy> {
    UintTy::of_code(u32::from(b))
}

#[inline(always)]
fn mutbl_of(b: u8) -> Option<tc::Mutbl> {
    match b {
        0 => Some(tc::Mutbl::Not),
        1 => Some(tc::Mutbl::Mut),
        2..=255 => None,
    }
}

// ---------------------------------------------------------------------------------------------
// Equality.

/// The first part in which `a` and `b` differ, or `None`: both heads' terms must be in the one
/// hash-consed table `tys` (equal structure is an equal `PTy` there), so a type is compared by
/// its `PTy` and a list by its elements (never by where it sits in the list column). A fn's
/// text is compared by its bytes. Across two tables, compare the encodings instead (they are
/// canonical).
pub fn same(a: HeadRef<'_, '_>, b: HeadRef<'_, '_>, tys: PTys<'_>) -> Option<&'static str> {
    same_parts(a, b, tys).err()
}

fn same_parts(a: HeadRef<'_, '_>, b: HeadRef<'_, '_>, tys: PTys<'_>) -> Result<(), &'static str> {
    fn require(cond: bool, what: &'static str) -> Result<(), &'static str> {
        if cond { Ok(()) } else { Err(what) }
    }
    let l = |x: List, y: List| matches!((tys.list(x), tys.list(y)), (Ok(p), Ok(q)) if p == q);
    let clauses = |x: &[PClause], y: &[PClause]| {
        x.len() == y.len()
            && x.iter().zip(y).all(|(p, q)| match (*p, *q) {
                (PClause::Trait { trait_: t1, args: a1 }, PClause::Trait { trait_: t2, args: a2 }) => t1 == t2 && l(a1, a2),
                (
                    PClause::Projection { trait_: t1, args: a1, name: n1, term: e1 },
                    PClause::Projection { trait_: t2, args: a2, name: n2, term: e2 },
                ) => t1 == t2 && l(a1, a2) && n1 == n2 && e1 == e2,
                (PClause::Const { cond: c1, args: a1 }, PClause::Const { cond: c2, args: a2 }) => c1 == c2 && l(a1, a2),
                (PClause::TypeOutlives { ty: t1, region: r1 }, PClause::TypeOutlives { ty: t2, region: r2 }) => t1 == t2 && r1 == r2,
                (PClause::RegionOutlives { long: l1, short: s1 }, PClause::RegionOutlives { long: l2, short: s2 }) => l1 == l2 && s1 == s2,
                (
                    PClause::ForFields { container: c1, trait_: t1, args: a1 },
                    PClause::ForFields { container: c2, trait_: t2, args: a2 },
                ) => c1 == c2 && t1 == t2 && l(a1, a2),
                (PClause::RowLacks { row: r1, field: f1 }, PClause::RowLacks { row: r2, field: f2 }) => r1 == r2 && f1 == f2,
                (PClause::Trait { .. } | PClause::Projection { .. } | PClause::Const { .. }
                | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                | PClause::ForFields { .. } | PClause::RowLacks { .. }, _) => false,
            })
    };
    let preds = |x: Option<&Preds>, y: Option<&Preds>| match (x, y) {
        (None, None) => true,
        (Some(p), Some(q)) => clauses(&p.clauses, &q.clauses) && p.conds.iter().map(|c| c.0).eq(q.conds.iter().map(|c| c.0)),
        (Some(_), None) | (None, Some(_)) => false,
    };
    let lib_lists = |x: &[(LibKey, List)], y: &[(LibKey, List)]| x.len() == y.len() && x.iter().zip(y).all(|(p, q)| p.0 == q.0 && l(p.1, q.1));
    match (a, b) {
        (HeadRef::Fn { key: k1, head: h1, preds: p1, static_: s1, regions: g1, misses: m1 }, HeadRef::Fn { key: k2, head: h2, preds: p2, static_: s2, regions: g2, misses: m2 }) => {
            require(regions_same(g1, g2), "a fn's regions")?;
            require(m1 == m2, "a fn's signature misses")?;
            require(k1 == k2, "a fn's key")?;
            require(h1.lib == h2.lib, "a fn's library key")?;
            require(h1.text == h2.text, "a fn's text")?;
            require(h1.text_inline == h2.text_inline, "a fn's inline-text flag")?;
            require(h1.container == h2.container, "a fn's container")?;
            require((h1.parent, h1.own, h1.declared) == (h2.parent, h2.own, h2.declared), "a fn's generic counts")?;
            require(h1.self_param == h2.self_param, "a fn's `self` parameter")?;
            require(h1.header == h2.header, "a fn's header")?;
            require(h1.inputs[..] == h2.inputs[..], "a fn's inputs")?;
            require(h1.input_names.as_slice() == h2.input_names.as_slice(), "a fn's input names")?;
            require(h1.positional_opt_out.as_slice() == h2.positional_opt_out.as_slice(), "a fn's positional opt-outs")?;
            require(h1.param_defaults.as_slice() == h2.param_defaults.as_slice(), "a fn's parameter defaults")?;
            require(h1.default_scalars.as_slice() == h2.default_scalars.as_slice(), "a fn's scalar defaults")?;
            require(h1.param_callables.as_slice() == h2.param_callables.as_slice(), "a fn's callable contracts")?;
            require(h1.unsafe_hazards == h2.unsafe_hazards, "a fn's unsafe hazards")?;
            require(h1.output == h2.output, "a fn's output")?;
            require(h1.has_body == h2.has_body, "a fn's body flag")?;
            require(h1.c_variadic == h2.c_variadic, "a fn's C-variadic flag")?;
            require(h1.qualifiers == h2.qualifiers, "a fn's typing attributes, const qualifier and std-internal binding")?;
            require(h1.const_unstable == h2.const_unstable, "a fn's `rustc_const_unstable` attribute")?;
            require(h1.allow_const_fn_unstable[..] == h2.allow_const_fn_unstable[..], "a fn's `rustc_allow_const_fn_unstable` features")?;
            require(h1.cost == h2.cost, "a fn's cost contract")?;
            require(h1.authority.effects() == h2.authority.effects(), "a fn's declared effect row")?;
            require(h1.authority.open_effect_base() == h2.authority.open_effect_base(), "a fn's open effect row")?;
            require(h1.linear_type_params == h2.linear_type_params, "a fn's linear type parameters")?;
            require(h1.consumes_params == h2.consumes_params, "a fn's consumed parameters")?;
            require(h1.param_views[..] == h2.param_views[..], "a fn's parameter views")?;
            require(h1.fn_ptr_effects.as_slice() == h2.fn_ptr_effects.as_slice(), "a fn's pointer effect bounds")?;
            require(h1.effect_type_params[..] == h2.effect_type_params[..], "a fn's type-parameter effect bounds")?;
            require(h1.legacy_const_generics[..] == h2.legacy_const_generics[..], "a fn's legacy const generic positions")?;
            require(h1.authority.using_params() == h2.authority.using_params(), "a fn's `using` capability parameters")?;
            require(h1.authority.explicit_empty_using() == h2.authority.explicit_empty_using(), "a fn's explicit empty `using {}` flag")?;
            require(h1.return_regions[..] == h2.return_regions[..], "a fn's return region annotations")?;
            require(h1.param_regions[..] == h2.param_regions[..], "a fn's parameter region annotations")?;
            require(h1.module == h2.module, "a fn's module")?;
            require(h1.params[..] == h2.params[..], "a fn's parameters in scope")?;
            require(h1.consts[..] == h2.consts[..], "a fn's const parameters")?;
            require(
                h1.bounds.len() == h2.bounds.len()
                    && h1.bounds.iter().zip(&h2.bounds).all(|(x, y)| x.param == y.param && x.trait_ == y.trait_ && l(x.args, y.args)),
                "a fn's parameter bounds"
            )?;
            require(self_same(h1.self_, h2.self_, &l), "a fn's `Self`")?;
            require(h1.self_assoc[..] == h2.self_assoc[..], "a fn's `Self` associated types")?;
            require(preds(p1, p2), "a fn's where-clauses")?;
            require(s1 == s2, "a static's mutability")?;
            Ok(())
        }
        (
            HeadRef::Adt { key: k1, row: r1, defaults: d1, const_params: c1, field_defaults: f1, preds: p1, life: l1, fieldless: e1, regions: g1 },
            HeadRef::Adt { key: k2, row: r2, defaults: d2, const_params: c2, field_defaults: f2, preds: p2, life: l2, fieldless: e2, regions: g2 },
        ) => {
            require(regions_same(g1, g2), "an ADT's regions")?;
            require(e1 == e2, "a fieldless enum's variant count")?;
            require(f1 == f2, "an ADT's field defaults")?;
            require(k1 == k2, "an ADT's key")?;
            require(r1.kind == r2.kind && r1.generics == r2.generics, "an ADT's kind or generics")?;
            require(r1.declared_variance[..] == r2.declared_variance[..], "an ADT's declared variances")?;
            require(r1.variants[..] == r2.variants[..], "an ADT's variants")?;
            require(r1.variant_non_exhaustive[..] == r2.variant_non_exhaustive[..], "an ADT's variant non-exhaustive markers")?;
            require(r1.fields[..] == r2.fields[..], "an ADT's fields")?;
            require(r1.field_vis[..] == r2.field_vis[..], "an ADT's field visibilities")?;
            require(r1.repr == r2.repr && r1.valid == r2.valid, "an ADT's repr")?;
            require(r1.args == r2.args, "an ADT's `#[blaze::args]` mark")?;
            require(r1.capability == r2.capability, "an ADT's `#[blaze::capability]` mark")?;
            require(r1.handle == r2.handle, "an ADT's `#[blaze::handle]` mark")?;
            require(r1.sans_io == r2.sans_io, "an ADT's `#![blaze::sans_io]` scope mark")?;
            require(r1.coarse_key == r2.coarse_key, "an ADT's `#[blaze::coarse_key]` mark")?;
            require(r1.pod == r2.pod, "an ADT's `#[blaze::pod]` mark")?;
            require(r1.zeroable == r2.zeroable, "an ADT's `#[blaze::zeroable]` mark")?;
            require(r1.immovable == r2.immovable, "an ADT's `#[blaze::immovable]` mark")?;
            require(r1.reflect == r2.reflect, "an ADT's `#[blaze::reflect]` mark")?;
            require(r1.soa == r2.soa, "an ADT's `#[blaze::soa]` mark")?;
            require(r1.non_exhaustive == r2.non_exhaustive, "an ADT's `#[non_exhaustive]` mark")?;
            require(r1.linear == r2.linear, "an ADT's linearity marks")?;
            require(r1.marks == r2.marks, "an ADT's coherence marks")?;
            require(r1.lifetimes == r2.lifetimes, "an ADT's declared lifetime arity")?;
            require(r1.field_regions.at[..] == r2.field_regions.at[..] && r1.field_regions.list[..] == r2.field_regions.list[..], "an ADT's field region positions")?;
            require(r1.discrs[..] == r2.discrs[..], "an enum's discriminants")?;
            require(d1 == d2, "an ADT's parameter defaults")?;
            require(c1 == c2, "an ADT's const parameters")?;
            require(preds(p1, p2), "an ADT's where-clauses")?;
            require(
                life_same(l1, l2, |x, y| {
                    x.lifetimes == y.lifetimes
                        && x.variances[..] == y.variances[..]
                        && x.bounds[..] == y.bounds[..]
                        && x.fields[..] == y.fields[..]
                        && x.field_ends[..] == y.field_ends[..]
                }),
                "an ADT's lifetime part"
            )?;
            Ok(())
        }
        (HeadRef::Ctor { key: k1, sig: s1, regions: g1 }, HeadRef::Ctor { key: k2, sig: s2, regions: g2 }) => {
            require(regions_same(g1, g2), "a constructor's regions")?;
            require(k1 == k2 && s1.adt == s2.adt && s1.generics == s2.generics, "a constructor's keys or generics")?;
            require(s1.inputs[..] == s2.inputs[..] && s1.output == s2.output, "a constructor's signature")?;
            Ok(())
        }
        (
            HeadRef::Trait { key: k1, head: h1, extra: x1, supers: u1, super_lifetimes: sl1, const_params: c1, preds: p1, assoc_side: s1, life: l1, regions: g1 },
            HeadRef::Trait { key: k2, head: h2, extra: x2, supers: u2, super_lifetimes: sl2, const_params: c2, preds: p2, assoc_side: s2, life: l2, regions: g2 },
        ) => {
            require(regions_same(g1, g2), "a trait's regions")?;
            require(life_same(l1, l2, container_same), "a trait's lifetime part")?;
            require(h1.assoc.iter().all(|&n| s1.of(n) == s2.of(n)), "a trait's associated types' side rows")?;
            let item_of = |x: Option<&TraitExtra>, n: Name| x.and_then(|x| x.assoc.iter().find(|a| a.name == n)).map(|a| a.item);
            require(
                h1.assoc.iter().all(|&n| preds(s1.bounds(n, item_of(x1, n)), s2.bounds(n, item_of(x2, n)))),
                "a trait's associated types' item bounds"
            )?;
            require(
                h1.assoc.iter().all(|&n| match (s1.regions(n, item_of(x1, n)), s2.regions(n, item_of(x2, n))) {
                    (AssocRegionsRef::None, AssocRegionsRef::None) | (AssocRegionsRef::HeadRefused, AssocRegionsRef::HeadRefused) => true,
                    (AssocRegionsRef::Laid(a), AssocRegionsRef::Laid(b)) => regions_same(Some(a), Some(b)),
                    (AssocRegionsRef::Unlaid(a), AssocRegionsRef::Unlaid(b)) => a == b,
                    (AssocRegionsRef::None | AssocRegionsRef::HeadRefused | AssocRegionsRef::Laid(_) | AssocRegionsRef::Unlaid(_), _) => false,
                }),
                "a trait's associated types' regions"
            )?;
            require(k1 == k2 && h1.generics == h2.generics, "a trait's key or generics")?;
            require(h1.defaults[..] == h2.defaults[..], "a trait's parameter defaults")?;
            require(h1.assoc[..] == h2.assoc[..], "a trait's associated types")?;
            require(h1.fns[..] == h2.fns[..], "a trait's fns")?;
            require(h1.flags == h2.flags, "a trait's flags")?;
            require(h1.linear_type_params == h2.linear_type_params, "a trait's linear type parameters")?;
            require(h1.effect_type_params[..] == h2.effect_type_params[..], "a trait's type-parameter effect bounds")?;
            require(h1.marks == h2.marks, "a trait's coherence marks")?;
            require(h1.all_self_defaults == h2.all_self_defaults, "a trait's parameters all default to Self")?;
            require(h1.capability == h2.capability, "a trait's capability marker")?;
            require(h1.members[..] == h2.members[..], "a trait's member facts")?;
            require(h1.self_outlives_params[..] == h2.self_outlives_params[..], "a trait's `Self` outlives lifetime parameters")?;
            require(
                match (x1, x2) {
                    (None, None) => true,
                    (Some(x), Some(y)) => clauses(&x.supertraits, &y.supertraits) && x.assoc[..] == y.assoc[..] && x.consts[..] == y.consts[..],
                    (Some(_), None) | (None, Some(_)) => false,
                },
                "a trait's members part"
            )?;
            require(lib_lists(u1, u2), "a trait's supertraits")?;
            require(sl1 == sl2, "a trait's supertrait lifetimes")?;
            require(c1 == c2, "a trait's const parameters")?;
            require(preds(p1, p2), "a trait's where-clauses")?;
            Ok(())
        }
        (
            HeadRef::Impl { key: k1, head: h1, preds: p1, frame: m1, life: l1, regions: g1 },
            HeadRef::Impl { key: k2, head: h2, preds: p2, frame: m2, life: l2, regions: g2 },
        ) => {
            require(regions_same(g1, g2), "an impl's regions")?;
            require(life_same(l1, l2, container_same), "an impl's lifetime part")?;
            require(
                match (m1, m2) {
                    (None, None) => true,
                    (Some(x), Some(y)) => {
                        x.module == y.module
                            && x.generics == y.generics
                            && x.is_const == y.is_const
                            && x.const_unstable == y.const_unstable
                            && x.linear_type_params == y.linear_type_params
                            && x.effect_type_params[..] == y.effect_type_params[..]
                            && x.params[..] == y.params[..]
                            && x.consts[..] == y.consts[..]
                            && x.bounds.len() == y.bounds.len()
                            && x.bounds.iter().zip(&y.bounds).all(|(a, b)| a.param == b.param && a.trait_ == b.trait_ && l(a.args, b.args))
                            && self_same(x.self_, y.self_, &l)
                    }
                    (Some(_), None) | (None, Some(_)) => false,
                },
                "an impl's members' frame"
            )?;
            require(k1 == k2 && h1.generics == h2.generics, "an impl's key or generics")?;
            require(h1.self_ty == h2.self_ty, "an impl's self type")?;
            require(h1.trait_ == h2.trait_ && l(h1.trait_args.list(), h2.trait_args.list()), "an impl's trait")?;
            require(h1.assoc[..] == h2.assoc[..], "an impl's associated types")?;
            require(h1.fns[..] == h2.fns[..] && h1.fn_self[..] == h2.fn_self[..] && h1.fn_vis[..] == h2.fn_vis[..] && h1.unstable[..] == h2.unstable[..] && h1.consts[..] == h2.consts[..], "an impl's members")?;
            require(h1.polarity == h2.polarity, "an impl's polarity")?;
            require(preds(p1, p2), "an impl's where-clauses")?;
            Ok(())
        }
        (
            HeadRef::Alias { key: k1, generics: g1, ty: t1, defaults: d1, const_params: c1, slots: s1, bound: b1 },
            HeadRef::Alias { key: k2, generics: g2, ty: t2, defaults: d2, const_params: c2, slots: s2, bound: b2 },
        ) => {
            require(k1 == k2 && g1 == g2 && t1 == t2, "an alias's head")?;
            require(d1 == d2 && c1 == c2, "an alias's defaults or const parameters")?;
            require(s1 == s2, "an alias's laid regions")?;
            require(b1 == b2, "an alias's pointer effect bound")?;
            Ok(())
        }
        (HeadRef::TraitAlias { key: k1, head: h1 }, HeadRef::TraitAlias { key: k2, head: h2 }) => {
            require(k1 == k2 && h1.generics == h2.generics, "a trait alias's key or generics")?;
            require(clauses(&h1.clauses, &h2.clauses), "a trait alias's clauses")?;
            require(lib_lists(&h1.traits, &h2.traits), "a trait alias's traits")?;
            require(h1.super_lifetimes == h2.super_lifetimes, "a trait alias's supertrait lifetimes")?;
            Ok(())
        }
        (
            HeadRef::Opaque { key: k1, fn_: f1, index: i1, preds: p1, regions: g1 },
            HeadRef::Opaque { key: k2, fn_: f2, index: i2, preds: p2, regions: g2 },
        ) => {
            require(regions_same(g1, g2), "an opaque type's regions")?;
            require(k1 == k2 && f1 == f2 && i1 == i2, "an opaque type's keys")?;
            require(preds(p1, p2), "an opaque type's bounds")?;
            Ok(())
        }
        (HeadRef::AliasRefused { key: k1, why: w1 }, HeadRef::AliasRefused { key: k2, why: w2 }) => {
            require(k1 == k2 && w1 == w2, "a refused alias's key and why")?;
            Ok(())
        }
        (HeadRef::FnRefused { key: k1, why: w1 }, HeadRef::FnRefused { key: k2, why: w2 }) => {
            require(k1 == k2 && w1.same(w2), "a refused fn's key and why")?;
            Ok(())
        }
        (HeadRef::Fn { .. } | HeadRef::FnRefused { .. } | HeadRef::Adt { .. } | HeadRef::Ctor { .. } | HeadRef::Trait { .. }
            | HeadRef::Impl { .. } | HeadRef::Alias { .. } | HeadRef::AliasRefused { .. } | HeadRef::TraitAlias { .. }
            | HeadRef::Opaque { .. }, _) => Err("the head's kind"),
    }
}

/// Whether two lifetime parts are one: both not made, both refused by one rule at one place,
/// or both made and `eq`.
fn life_same<T>(a: Option<Result<&T, LifeRefusal>>, b: Option<Result<&T, LifeRefusal>>, eq: impl Fn(&T, &T) -> bool) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(Ok(x)), Some(Ok(y))) => eq(x, y),
        (Some(Err(x)), Some(Err(y))) => x == y,
        (Some(_), None) | (None, Some(_)) | (Some(Ok(_)), Some(Err(_))) | (Some(Err(_)), Some(Ok(_))) => false,
    }
}

fn container_same(x: &ContainerLife, y: &ContainerLife) -> bool {
    (x.lifetimes, x.elided) == (y.lifetimes, y.elided) && x.self_regions[..] == y.self_regions[..] && x.bounds[..] == y.bounds[..] && x.names[..] == y.names[..]
}

/// Whether two heads' regions are one: both absent, or both filed with equal parts and equal
/// counts (both in one type table).
fn regions_same(a: Option<&FiledRegions>, b: Option<&FiledRegions>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x.parts.arity == y.parts.arity && x.regions().same(y.regions()),
        (Some(_), None) | (None, Some(_)) => false,
    }
}

// ---------------------------------------------------------------------------------------------
// Regions (form 22, D148).

/// A head's regions as the store files them and a record holds them: the producer's
/// [`HeadRegions`] and, for every nominal node under its columns, the count the one counter
/// (`regions::region_arity`) read for it, so a record lays its columns again at open with no
/// world. Its only makers are [`FiledRegions::new`] and the record's reader: both check every
/// part ([`check_parts`]).
///
/// Its parts live in the head's allocator, never inline: a `Head` holds one in six of its
/// variants and a debug frame keeps every arm's copy of it, so ~620 bytes inline made each
/// frame that decodes, matches or files a head kilobytes wider (blaze-cli
/// `a_future_that_stops_being_send_reaches_its_caller` overflowed a 2 MiB test stack through
/// `decode_retaining` and `file_frozen`). [`FILED_REGIONS_MOST`] holds the size down.
pub struct FiledRegions {
    parts: Covariant<'static, CapBox<FiledParts>>,
}

/// What a [`FiledRegions`] holds.
struct FiledParts {
    regions: HeadRegions<Mem>,
    arity: ArityTable,
}

/// The most bytes a [`FiledRegions`] takes inline: one box (its pointer and allocator).
pub const FILED_REGIONS_MOST: usize = 16;
const _: () = assert!(size_of::<FiledRegions>() <= FILED_REGIONS_MOST);
const _: () = assert!(size_of::<Option<FiledRegions>>() <= FILED_REGIONS_MOST);
// Negative controls use the inline payloads directly, independent of which variant is largest.
const _: () = assert!(size_of::<FiledParts>() > FILED_REGIONS_MOST);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<FnHead<'static>>() > HEAD_MOST);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<(AdtRow, FiledParts, Preds)>() > HEAD_MOST);

impl FiledRegions {
    /// `regions` as the producer made them, with `facts` the counts it laid them by (the same
    /// [`Arity`] its `RegionCol::lay` calls read: only the nodes under its columns are asked).
    /// Refused by name: a `Param` past the head's count, clauses not in `nth` order, fields not
    /// in (variant, field) order, a node `facts` does not know, one item given two counts.
    pub fn new<F: Arity + ?Sized>(regions: HeadRegions<Mem>, facts: &F, tys: PTys<'_>, alloc: Mem) -> Result<FiledRegions, HeadRecordError> {
        check_parts(&regions)?;
        let mut arity = ArityTable {
            adts: Covariant::new(CapVec::new(), alloc),
            opaques: Covariant::new(CapVec::new(), alloc),
            aliases: Covariant::new(CapVec::new(), alloc),
            traits: Covariant::new(CapVec::new(), alloc),
        };
        let mut clash = false;
        each_col(&regions, &mut |col, what| {
            each_slot_node(tys, col.ty(), facts, alloc, &mut |_, node, own| {
                clash |= with alloc = alloc {
                    match node {
                        PNode::Adt(k, _) => note(&mut arity.adts, k, own),
                        PNode::Opaque(k, _) => note(&mut arity.opaques, k, own),
                        PNode::Alias { trait_, name, .. } | PNode::ExProj { trait_, name, .. } => note_alias(&mut arity.aliases, trait_, name, own),
                        PNode::ExTrait(k, _) => note(&mut arity.traits, k, own),
                        PNode::Bool | PNode::Char | PNode::Never | PNode::Str | PNode::Int(_) | PNode::Uint(_)
                        | PNode::Float(_) | PNode::Ref(..) | PNode::Ptr(..) | PNode::OutRef(_) | PNode::Slice(_)
                        | PNode::Tuple(_) | PNode::Union(_) | PNode::Dynamic(_) | PNode::FnDef(..) | PNode::ExAuto(_)
                        | PNode::Foreign(_) | PNode::Closure { .. } | PNode::Coroutine { .. } | PNode::Param(_)
                        | PNode::ConstParam(_) | PNode::Array(..) | PNode::Pat(..) | PNode::Record(..)
                        | PNode::FnPtr(..) | PNode::Future(..) | PNode::ConstValue { .. } | PNode::Infer | PNode::Error => false,
                    }
                };
                Ok(())
            })
            .map(|_| ())
            .map_err(|error| E::regions(what, error))
        })?;
        if clash {
            return Err(E::Shape { what: "one item given two region counts under one head's columns" });
        }
        Ok(FiledRegions::of(regions, arity, alloc))
    }

    /// The one constructor of the box (the producer's [`FiledRegions::new`] and the record's
    /// reader both check every part before it).
    fn of(regions: HeadRegions<Mem>, arity: ArityTable, alloc: Mem) -> FiledRegions {
        with alloc = alloc {
            FiledRegions { parts: Covariant::new(CapBox::new(FiledParts { regions, arity }), alloc) }
        }
    }

    /// The regions the producer made.
    pub fn regions(&self) -> &HeadRegions<Mem> {
        &self.parts.regions
    }

    /// The counts its columns were laid by (and, restored, read back by): a walk of a type
    /// under one of its columns counts by these, never by what the store has made since.
    pub fn arity(&self) -> &dyn Arity {
        &self.parts.arity
    }
}

impl blaze_typeck::region_facts::HeadRegionRead for FiledRegions {
    fn arity(&self) -> &dyn Arity {
        FiledRegions::arity(self)
    }

    fn impl_header(&self) -> Option<(ColView<'_>, Option<ColView<'_>>)> {
        self.regions().impl_header.as_ref().map(|(s, t)| (ColView::of(s), t.as_ref().map(ColView::of)))
    }

    fn clause_count(&self) -> usize {
        self.regions().clauses.len()
    }

    fn clause(&self, idx: usize) -> Option<(u32, u32, ColView<'_>)> {
        self.regions().clauses.get(idx).map(|c| (c.nth, c.binders, ColView::of(&c.col)))
    }
}

/// `(k, n)` into the key-sorted `v`; whether `k` was there with another count.
fn note(v: &mut CapVec<(ItemKey, u32)>, k: ItemKey, n: u32) -> bool using alloc: Alloc<'_> {
    match v.binary_search_by(|e| e.0.cmp(&k)) {
        Ok(i) => v.get(i).map_or(true, |entry| entry.1 != n),
        Err(i) => {
            v.insert_shift(i, (k, n));
            false
        }
    }
}

fn note_alias(v: &mut CapVec<(ItemKey, Name, u32)>, trait_: ItemKey, name: Name, n: u32) -> bool using alloc: Alloc<'_> {
    match v.binary_search_by(|e| (e.0, e.1).cmp(&(trait_, name))) {
        Ok(i) => v.get(i).map_or(true, |entry| entry.2 != n),
        Err(i) => {
            v.insert_shift(i, (trait_, name, n));
            false
        }
    }
}

/// The counts a record's columns were laid by, each list in strict key order: what
/// [`RegionCol::lay`] asks at open. A node not in it is `Count::NotKnown`, so a column over a
/// type the record did not count is refused, never laid by a guess.
struct ArityTable {
    adts: Covariant<'static, CapVec<(ItemKey, u32)>>,
    opaques: Covariant<'static, CapVec<(ItemKey, u32)>>,
    aliases: Covariant<'static, CapVec<(ItemKey, Name, u32)>>,
    /// Each trait under a clause's or an object's column (`ExTrait`): its lifetime count.
    traits: Covariant<'static, CapVec<(ItemKey, u32)>>,
}

impl PartialEq for ArityTable {
    fn eq(&self, other: &Self) -> bool {
        self.adts.as_slice() == other.adts.as_slice()
            && self.opaques.as_slice() == other.opaques.as_slice()
            && self.aliases.as_slice() == other.aliases.as_slice()
            && self.traits.as_slice() == other.traits.as_slice()
    }
}

impl Arity for ArityTable {
    fn trait_lifetimes(&self, trait_: ItemKey) -> Count {
        match self.traits.binary_search_by(|e| e.0.cmp(&trait_)) {
            Ok(i) => self.traits.as_slice().get(i).map_or(Count::NotKnown, |row| Count::Known(row.1)),
            Err(_) => Count::NotKnown,
        }
    }
    fn adt_lifetimes(&self, adt: ItemKey) -> Count {
        match self.adts.binary_search_by(|e| e.0.cmp(&adt)) {
            Ok(i) => self.adts.as_slice().get(i).map_or(Count::NotKnown, |row| Count::Known(row.1)),
            Err(_) => Count::NotKnown,
        }
    }
    fn opaque_captures(&self, opaque: ItemKey) -> Count {
        match self.opaques.binary_search_by(|e| e.0.cmp(&opaque)) {
            Ok(i) => self.opaques.as_slice().get(i).map_or(Count::NotKnown, |row| Count::Known(row.1)),
            Err(_) => Count::NotKnown,
        }
    }
    fn alias_lifetimes(&self, trait_: ItemKey, name: Name) -> Count {
        match self.aliases.binary_search_by(|e| (e.0, e.1).cmp(&(trait_, name))) {
            Ok(i) => self.aliases.as_slice().get(i).map_or(Count::NotKnown, |row| Count::Known(row.2)),
            Err(_) => Count::NotKnown,
        }
    }
}

/// Every column of `r`, with what it is, in `HeadRegions`' field order.
fn each_col(r: &HeadRegions<Mem>, f: &mut dyn FnMut(&RegionCol<Mem>, &'static str) -> Result<(), E>) -> Result<(), E> {
    if let Some(c) = &r.sig {
        f(c, "a head's signature column")?;
    }
    if let Some(c) = &r.written_output {
        f(c, "a head's written output column")?;
    }
    for c in r.clauses.iter() {
        f(&c.col, "a clause's column")?;
    }
    for (_, _, c) in r.fields.iter() {
        f(c, "a field's column")?;
    }
    if let Some((s, t)) = &r.impl_header {
        f(s, "an impl's self type column")?;
        if let Some(t) = t {
            f(t, "an impl's trait reference column")?;
        }
    }
    for (_, c) in r.impl_assoc.iter() {
        f(c, "an impl's associated type column")?;
    }
    Ok(())
}

/// The parts' own checks, once, where regions are filed and where a record is opened: every
/// `Param` inside the head's count, clauses by `nth` and fields by (variant, field) strictly
/// ascending.
fn check_parts(r: &HeadRegions<Mem>) -> Result<(), E> {
    let count = r.params.count();
    let inside = |what: &'static str, x: RRegion| match x {
        RRegion::Param(index) if index >= count => Err(E::regions(what, RegionError::LifetimePast { index, count })),
        RRegion::Static | RRegion::Param(_) | RRegion::Late { .. } => Ok(()),
    };
    each_col(r, &mut |col, what| col.as_slice().iter().try_for_each(|&s| inside(what, s)))?;
    for &c in r.outlives.iter() {
        match c {
            ROutlives::Type { region, .. } => inside("a head's type outlives clause", region)?,
            ROutlives::Region { long, short } => {
                inside("a head's lifetime outlives clause", long)?;
                inside("a head's lifetime outlives clause", short)?;
            }
        }
    }
    if !r.clauses.windows(2).all(|w| matches!(w, [a, b] if a.nth < b.nth)) {
        return Err(E::Shape { what: "a head's clause columns are not in strict clause order" });
    }
    if !r.fields.windows(2).all(|w| matches!(w, [a, b] if (a.0, a.1) < (b.0, b.1))) {
        return Err(E::Shape { what: "a head's field columns are not in strict (variant, field) order" });
    }
    // Strict name order: each name once, and the bytes one order for one set (rule 25).
    if !r.impl_assoc.windows(2).all(|w| matches!(w, [a, b] if a.0 < b.0)) {
        return Err(E::Shape { what: "an impl's associated type columns are not in strict name order" });
    }
    Ok(())
}

/// Whether the regions lie over THIS head's types: a fn's or a constructor's signature column
/// over `FnPtr(inputs.., output)`, an ADT's field columns over those fields' types, an impl's
/// self column over its self type. Checked at encode (the producer's bug) and at open (the
/// record's), with both in one table.
fn regions_fit_head(head: HeadRef<'_, '_>, r: &HeadRegions<Mem>, tys: PTys<'_>) -> Result<(), E> {
    let sig_over = |inputs: &[PTy], output: PTy, what: &'static str| -> Result<(), E> {
        let Some(sig) = r.sig.as_ref() else { return Ok(()) };
        let Ok(PNode::FnPtr(l, _)) = tys.node(sig.ty()) else { return Err(E::Shape { what }) };
        let fits = tys.list(l).is_ok_and(|io| io.split_last() == Some((&output, inputs)));
        if fits { Ok(()) } else { Err(E::Shape { what }) }
    };
    match head {
        HeadRef::Fn { head, .. } => sig_over(&head.inputs[..], head.output, "a fn's signature column is not laid over `FnPtr(inputs.., output)`"),
        HeadRef::Ctor { sig, .. } => sig_over(&sig.inputs[..], sig.output, "a constructor's signature column is not laid over `FnPtr(inputs.., output)`"),
        HeadRef::Adt { row, .. } => {
            for (variant, field, col) in r.fields.iter() {
                let ty = usize::try_from(*variant).ok()
                    .and_then(|i| row.variants.as_slice().get(i))
                    .filter(|v| *field < v.fields.len)
                    .and_then(|v| v.fields.start.checked_add(*field))
                    .and_then(|at| row.fields.as_slice().get(usize::try_from(at).ok()?))
                    .map(|f| f.ty);
                if ty != Some(col.ty()) {
                    return Err(E::Shape { what: "a field's column is not laid over that field's type" });
                }
            }
            Ok(())
        }
        HeadRef::Impl { head, .. } => {
            if let Some((s, _)) = &r.impl_header {
                if s.ty() != head.self_ty {
                    return Err(E::Shape { what: "an impl's self type column is not laid over its self type" });
                }
            }
            // Each associated type's column over that member's value (`ImplHead::assoc`).
            for (name, col) in r.impl_assoc.iter() {
                if !head.assoc.iter().any(|&(n, value)| n == *name && value == col.ty()) {
                    return Err(E::Shape { what: "an impl's associated type column is not laid over that member's value" });
                }
            }
            Ok(())
        }
        HeadRef::Trait { .. } | HeadRef::Opaque { .. } | HeadRef::FnRefused { .. } | HeadRef::Alias { .. } | HeadRef::AliasRefused { .. } | HeadRef::TraitAlias { .. } => Ok(()),
    }
}

/// The checker key a head's regions are filed and asked under: the key [`RegionFacts`] takes.
pub fn regions_key(at: HeadAt) -> ItemKey {
    match at {
        HeadAt::Fn(k) | HeadAt::Ctor(k) | HeadAt::Impl(k) | HeadAt::Opaque(k) => k,
        HeadAt::Adt(lib) | HeadAt::Trait(lib) | HeadAt::Alias(lib) | HeadAt::TraitAlias(lib) => checker_of(lib),
    }
}

/// The version an opened record had when it was of another form: what [`RegionTable::file_form`]
/// files, so a reader names the cause while the head is rebuilt.
pub fn form_of(e: &HeadRecordError) -> Option<u32> {
    match *e {
        E::Version { found, .. } => Some(found),
        E::NotThisRecord | E::Short { .. } | E::Byte { .. } | E::Order { .. } | E::Trailing { .. }
        | E::TooBig { .. } | E::Unencoded { .. } | E::Outside { .. } | E::Shape { .. } | E::NoText
        | E::Text { .. } | E::NotMade { .. } | E::MissingOpaqueOrigin { .. } | E::OpaqueOwner { .. }
        | E::InvalidOpaqueOrigin { .. } | E::InvalidOpaqueRow { .. } | E::ConflictingOpaqueOrigin { .. }
        | E::MissingOpaqueRow { .. } | E::Table(_) | E::Regions { .. } => None,
    }
}

/// The store's regions, by checker key ([`regions_key`]): each made head's, filed by its
/// lowering or from its record (heads.rs `Store::file_heads`); each refused head, so a reader
/// says so; each head whose record was of another form, while it is rebuilt. Filed through
/// `&self` as the store's other rows are, at addresses that hold until it drops.
pub struct RegionTable {
    made: Rows<ItemKey, FiledRegions, Mem>,
    refused: Rows<ItemKey, (), Mem>,
    forms: Rows<ItemKey, u32, Mem>,
    /// Heads filed whole whose regions were refused by name ([`RegionTable::file_unlaid`]).
    unlaid: Rows<ItemKey, (Unlaid, &'static str), Mem>,
}

impl RegionTable {
    pub fn clear(&mut self) {
        let RegionTable { made, refused, forms, unlaid } = self;
        made.clear();
        refused.clear();
        forms.clear();
        unlaid.clear();
    }
}

/// Why a head filed whole has no regions: the kind of its soft refusal, the one name a
/// reader is told ([`UnreadWhy::Refused`]) and the byte a frozen cell records it by (front2
/// tables/head.rs form 11: a head of a kind that holds regions is recorded laid or refused,
/// never absent, so its reader in another store reads the same answer as the store that made
/// it). Fresh and restored read equal: a reader is told the kind's name, not the producer's
/// detail (that is `Store::region_gaps`, the making store's).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unlaid {
    /// The walk met a region position it does not lay yet (types.rs `RegionRefusal::NotLaid`):
    /// its typed cause and the signature part it was met in, the same in every store (front2
    /// tables/head.rs form 12 records both); the making store's `region_gaps` holds which
    /// range.
    NotLaid { why: NotLaidWhy, part: SigPart },
    /// The one counter or the column refused: a count not filed, a table read, the step
    /// bound (types.rs `RegionRefusal::Regions`).
    Counts,
    /// Its container's regions were not filed with the container's head (types.rs
    /// `RegionRefusal::NoContainer`): the impl or trait refused its own.
    NoContainer,
    /// A lifetime written by name that no scope declares (E0261; `RegionRefusal::Undeclared`).
    Undeclared,
    /// A path written with another count of lifetime arguments than its ADT declares (E0107;
    /// `RegionRefusal::LifetimeArgs`).
    LifetimeArgs,
    /// A trait object's default lifetime its context does not decide here
    /// (`RegionRefusal::ObjectDefault`).
    ObjectDefault,
    /// A written type that names nothing (E0412; `RegionRefusal::NoType`).
    NoType,
    /// Its laid regions refused by the record's form ([`FiledRegions::new`]).
    Form,
    /// Its clauses', fields', header's or captures' columns refused (heads_regions.rs
    /// `RegionsRefusal`).
    Columns,
    /// Its cell's freeze made the head and not its regions (a producer's gap, D148).
    NotMade,
    /// Its record's regions and lifetime part did not line up (heads.rs `restore_container`).
    Disagree,
}

impl Unlaid {
    /// How many detail bytes follow the kind byte in a frozen cell's entry
    /// ([`Unlaid::detail`]): a cause byte, a part tag, a part index (u32 LE).
    pub const DETAIL: usize = 6;

    /// One of each kind (`NotLaid` by one cause and part: its detail is round-tripped on its
    /// own).
    const ALL: [Unlaid; 11] = [
        Unlaid::NotLaid { why: NotLaidWhy::Stack, part: SigPart::Whole },
        Unlaid::Form,
        Unlaid::Columns,
        Unlaid::NotMade,
        Unlaid::Disagree,
        Unlaid::Counts,
        Unlaid::NoContainer,
        Unlaid::Undeclared,
        Unlaid::LifetimeArgs,
        Unlaid::ObjectDefault,
        Unlaid::NoType,
    ];

    /// The name a reader is told.
    pub const fn name(self) -> &'static str {
        match self {
            Unlaid::NotLaid { why, .. } => why.text(),
            Unlaid::Counts => "a lifetime count the region walk was not given, or its column refused (types.rs `RegionRefusal::Regions`)",
            Unlaid::NoContainer => "its impl's or trait's own regions were not filed with the container's head, so a member's `Self` and group are unknown (types.rs `RegionRefusal::NoContainer`)",
            Unlaid::Undeclared => "a lifetime written by name that no scope of the head declares (rustc: E0261; types.rs `RegionRefusal::Undeclared`)",
            Unlaid::LifetimeArgs => "a path written with another number of lifetime arguments than it declares (rustc: E0107; types.rs `RegionRefusal::LifetimeArgs`)",
            Unlaid::ObjectDefault => "a trait object's default lifetime its context does not decide here (types.rs `RegionRefusal::ObjectDefault`)",
            Unlaid::NoType => "a written type that names nothing (rustc: E0412; types.rs `RegionRefusal::NoType`)",
            Unlaid::Form => "its laid regions were refused by the record's form (head_record.rs `FiledRegions::new`)",
            Unlaid::Columns => "its clauses', fields', header's or captures' region columns were refused (heads_regions.rs `RegionsRefusal`)",
            Unlaid::NotMade => "its cell's freeze made the head and not its regions (a producer's gap)",
            Unlaid::Disagree => "its record's regions and lifetime part disagree (heads.rs `restore_container`)",
        }
    }

    /// Its kind's byte in a frozen cell's directory (its detail follows: [`Unlaid::detail`]).
    pub const fn byte(self) -> u8 {
        match self {
            Unlaid::NotLaid { .. } => 0,
            Unlaid::Form => 1,
            Unlaid::Columns => 2,
            Unlaid::NotMade => 3,
            Unlaid::Disagree => 4,
            Unlaid::Counts => 5,
            Unlaid::NoContainer => 6,
            Unlaid::Undeclared => 7,
            Unlaid::LifetimeArgs => 8,
            Unlaid::ObjectDefault => 9,
            Unlaid::NoType => 10,
        }
    }

    /// Its detail in a frozen cell's directory: `NotLaid`'s cause byte, its part's tag and
    /// index (u32 LE); zeros for every other kind.
    pub const fn detail(self) -> [u8; Unlaid::DETAIL] {
        match self {
            Unlaid::NotLaid { why, part } => {
                let (tag, n) = part.bytes();
                let [a, b, c, d] = n.to_le_bytes();
                [why.byte(), tag, a, b, c, d]
            }
            Unlaid::Form | Unlaid::Columns | Unlaid::NotMade | Unlaid::Disagree | Unlaid::Counts
            | Unlaid::NoContainer | Unlaid::Undeclared | Unlaid::LifetimeArgs | Unlaid::ObjectDefault | Unlaid::NoType => [0; Unlaid::DETAIL],
        }
    }

    /// The refusal of kind byte `b` and detail `detail`, or `None` for a byte no kind writes or
    /// a detail its kind does not (one form per refusal: the bytes are canonical).
    pub fn of_bytes(b: u8, detail: [u8; Unlaid::DETAIL]) -> Option<Unlaid> {
        let kind = Unlaid::ALL.into_iter().find(|u| u.byte() == b)?;
        match kind {
            Unlaid::NotLaid { .. } => {
                let [cause, tag, a, b, c, d] = detail;
                let why = NotLaidWhy::of_byte(cause)?;
                let part = SigPart::of_bytes(tag, u32::from_le_bytes([a, b, c, d]))?;
                Some(Unlaid::NotLaid { why, part })
            }
            Unlaid::Form | Unlaid::Columns | Unlaid::NotMade | Unlaid::Disagree | Unlaid::Counts
            | Unlaid::NoContainer | Unlaid::Undeclared | Unlaid::LifetimeArgs | Unlaid::ObjectDefault | Unlaid::NoType => {
                (detail == [0; Unlaid::DETAIL]).then_some(kind)
            }
        }
    }

    /// The short class a refusal is counted by and printed FIRST (rule 19; blaze-cli
    /// `first_refusal_class` keeps a note up to its first `] `): `NotLaid/<cause>/<part>`
    /// (`NotLaid/ProjectionBoundElsewhere/Output`), or the kind's own name (`Counts`).
    pub fn class(self, out: &mut dyn core::fmt::Write) -> core::fmt::Result {
        match self {
            Unlaid::NotLaid { why, part } => write!(out, "NotLaid/{}/{}", why.name(), part.name()),
            Unlaid::Counts => out.write_str("Counts"),
            Unlaid::NoContainer => out.write_str("NoContainer"),
            Unlaid::Undeclared => out.write_str("Undeclared"),
            Unlaid::LifetimeArgs => out.write_str("LifetimeArgs"),
            Unlaid::ObjectDefault => out.write_str("ObjectDefault"),
            Unlaid::NoType => out.write_str("NoType"),
            Unlaid::Form => out.write_str("Form"),
            Unlaid::Columns => out.write_str("Columns"),
            Unlaid::NotMade => out.write_str("NotMade"),
            Unlaid::Disagree => out.write_str("Disagree"),
        }
    }
}

impl RegionTable {
    pub fn new_in(alloc: Mem) -> RegionTable {
        RegionTable { made: Rows::new_in(alloc), refused: Rows::new_in(alloc), forms: Rows::new_in(alloc), unlaid: Rows::new_in(alloc) }
    }

    /// Files `item`'s regions; a refusal or old form filed before is taken back (it is made now).
    pub fn file(&self, item: ItemKey, regions: FiledRegions) -> Result<(), super::rows::RowsError> {
        self.made.insert(item, regions)?;
        self.refused.remove(&item);
        self.forms.remove(&item);
        self.unlaid.remove(&item);
        Ok(())
    }

    /// Files that `item`'s head is filed whole and its regions are refused, of kind `kind`, for
    /// `what` (its name, or a restore's own detail): a reader is told so by name
    /// ([`UnreadWhy::Refused`]), never the head's error.
    pub fn file_unlaid(&self, item: ItemKey, kind: Unlaid, what: &'static str) -> Result<(), super::rows::RowsError> {
        self.unlaid.insert(item, (kind, what))?;
        self.made.remove(&item);
        self.refused.remove(&item);
        Ok(())
    }

    /// The kind of `item`'s regions refusal, when its head was filed whole without them.
    pub fn unlaid_of(&self, item: ItemKey) -> Option<Unlaid> {
        self.unlaid.get(&item).map(|&(kind, _)| kind)
    }

    /// Files that `item`'s head was refused (its error is the head's own, reported there).
    pub fn file_refused(&self, item: ItemKey) -> Result<(), super::rows::RowsError> {
        self.refused.insert(item, ())?;
        self.made.remove(&item);
        self.unlaid.remove(&item);
        Ok(())
    }

    /// Whether `item`'s head was filed as refused.
    pub fn is_refused(&self, item: ItemKey) -> bool {
        self.refused.contains_key(&item)
    }

    /// Files that `item`'s record was of form `found`: reported and rebuilt, never migrated.
    pub fn file_form(&self, item: ItemKey, found: u32) -> Result<(), super::rows::RowsError> {
        self.forms.insert(item, found)?;
        Ok(())
    }

    /// `item`'s regions, when made.
    pub fn made(&self, item: ItemKey) -> Option<&FiledRegions> {
        self.made.get(&item)
    }

    /// Why `item`'s regions are not here.
    pub fn unread(&self, item: ItemKey) -> RegionsUnread {
        let why = if self.refused.contains_key(&item) {
            UnreadWhy::HeadRefused
        } else if let Some(&found) = self.forms.get(&item) {
            UnreadWhy::RecordForm { found }
        } else if let Some(&(_, what)) = self.unlaid.get(&item) {
            UnreadWhy::Refused { what }
        } else {
            UnreadWhy::NoHead
        };
        RegionsUnread { item, why }
    }

    /// The reader over this table; `alloc` holds the clause views it hands out.
    pub fn reader<'a>(&self, alloc: Alloc<'a>) -> RegionReader<'_, 'a> {
        RegionReader { table: self, views: Rows::new_in(alloc), alloc }
    }
}

/// [`RegionFacts`] over a [`RegionTable`]: what the flow lowering's `Facts` hands its readers
/// (pieces L3, L4, L5). Each item's clause views are made once, when first asked, and kept.
pub struct RegionReader<'s, 'a> {
    table: &'s RegionTable,
    views: Rows<ItemKey, OwnedVec<'a, ClauseView<'s>>, Alloc<'a>>,
    alloc: Alloc<'a>,
}

impl<'s> RegionReader<'s, '_> {
    fn made(&self, item: ItemKey) -> Result<&'s FiledRegions, RegionsUnread> {
        let table: &'s RegionTable = self.table;
        table.made(item).ok_or_else(|| table.unread(item))
    }
}

impl RegionFacts for RegionReader<'_, '_> {
    fn sig(&self, item: ItemKey) -> Result<SigRegions<'_>, RegionsUnread> {
        self.made(item)?.regions().sig_view().ok_or(RegionsUnread { item, why: UnreadWhy::NoHead })
    }

    fn clauses(&self, item: ItemKey) -> Result<&[ClauseView<'_>], RegionsUnread> {
        if let Some(v) = self.views.get(&item) {
            return Ok(v.as_slice());
        }
        let r = self.made(item)?;
        let outlives = r.regions().outlives.as_slice();
        let mut v = OwnedVec::with_capacity_in(r.regions().clauses.len(), self.alloc);
        for c in r.regions().clauses.iter() {
            v.push_in(ClauseView::of_in(c, outlives));
        }
        self.views.insert(item, v).map_err(|error| RegionsUnread { item, why: UnreadWhy::Refused { what: match error {
            super::rows::RowsError::Full { .. } => "region clause view table full",
            super::rows::RowsError::ReentrantInsert => "reentrant region clause insertion",
        } } })?;
        self.views.get(&item).map(|v| v.as_slice()).ok_or(RegionsUnread { item, why: UnreadWhy::NoHead })
    }

    fn outlives(&self, item: ItemKey) -> Result<&[ROutlives], RegionsUnread> {
        Ok(self.made(item)?.regions().outlives.as_slice())
    }

    fn field(&self, adt: ItemKey, variant: u32, field: u32) -> Result<ColView<'_>, RegionsUnread> {
        let r = self.made(adt)?;
        let at = r.regions().fields.binary_search_by(|e| (e.0, e.1).cmp(&(variant, field))).map_err(|_| RegionsUnread { item: adt, why: UnreadWhy::NoHead })?;
        let entry = r.regions().fields.get(at).ok_or(RegionsUnread { item: adt, why: UnreadWhy::NoHead })?;
        Ok(ColView::of(&entry.2))
    }

    fn impl_header(&self, impl_: ItemKey) -> Result<(ColView<'_>, Option<ColView<'_>>), RegionsUnread> {
        let r = self.made(impl_)?;
        let (s, t) = r.regions().impl_header.as_ref().ok_or(RegionsUnread { item: impl_, why: UnreadWhy::NoHead })?;
        Ok((ColView::of(s), t.as_ref().map(ColView::of)))
    }

    fn opaque_captures(&self, opaque: ItemKey) -> Result<u32, RegionsUnread> {
        self.made(opaque)?.regions().opaque_captures.ok_or(RegionsUnread { item: opaque, why: UnreadWhy::NoHead })
    }

    fn lifetime_params(&self, item: ItemKey) -> Result<ParamsView<'_>, RegionsUnread> {
        Ok(ParamsView::of(&self.made(item)?.regions().params))
    }

    fn impl_assoc(&self, impl_: ItemKey, name: Name) -> Result<ColView<'_>, RegionsUnread> {
        let r = self.made(impl_)?;
        // Strict name order (`check_parts`): one search.
        let at = r.regions().impl_assoc.binary_search_by(|e| e.0.cmp(&name)).map_err(|_| RegionsUnread { item: impl_, why: UnreadWhy::NoHead })?;
        let entry = r.regions().impl_assoc.get(at).ok_or(RegionsUnread { item: impl_, why: UnreadWhy::NoHead })?;
        Ok(ColView::of(&entry.1))
    }
}

// ---- Pillar #1 (`BZFZ` / `BZHV`): Self-describing `DefOrigin`, 32 B `FnRowFacts`, `ObjectTrait`, zero-copy `HeadView<'m>` ----

/// Magic tag identifying a Pillar #1 zero-copy extended head record (`BZHV`).
pub const EXTENDED_HEAD_MAGIC: [u8; 4] = *b"BZHV";

/// Current version of the `BZHV` extended head envelope.
/// Version 4 uses byte 25 of each 36-byte variant row for the cold marker.
/// Version 5 stores the function mode in byte 7 of the fixed-width function facts.
/// Version 6 uses byte 26 of each variant row for its non-exhaustive marker.
/// Version 7 stores the CTFE capability summary in bytes 24–25 of each function row.
/// Version 8 includes packed legacy capabilities in the same summary.
pub const EXTENDED_HEAD_VERSION: u32 = 8;

/// Sentinel stored in [`FnRowFacts::c_variadic`] and [`FnRowFacts::intrinsic`] when absent.
pub const FN_ROW_NONE: u32 = u32::MAX;

/// Self-describing item origin carried in `BZFZ` / `HeadView` so codegen never inverts 128-bit
/// `ItemKey` hashes via crate-wide scans (`NoAdt` / `BodyError::NoHead` elimination).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DefOrigin<'m> {
    /// A module-level library item keyed directly by its 32-byte [`LibKey`].
    Item(LibKey),
    /// A member of a trait or impl container, with its exact member kind, UTF-8 name slice, and
    /// source member key.
    Member {
        container: LibKey,
        kind: super::keys::MemberKind,
        name: &'m [u8],
        source_member: LibKey,
    },
    /// An `impl Trait` opaque type anchored to its defining owner item, ordinal, and flags.
    Opaque {
        definer: ItemKey,
        index: u32,
        flags: u8,
    },
}

/// A fixed-width wire field and the bytes following it.
fn split_array<const N: usize>(bytes: &[u8]) -> Option<([u8; N], &[u8])> {
    let (field, rest) = split_bytes(bytes, N)?;
    let mut value = [0u8; N];
    value.copy_from_slice(field);
    Some((value, rest))
}

impl<'m> DefOrigin<'m> {
    /// Encodes this origin deterministically in little-endian bytes into `out`.
    pub fn encode_into(&self, out: &mut RecordBytes<'_>) -> Result<(), HeadRecordError> {
        match *self {
            DefOrigin::Item(lib) => {
                out.push(0);
                out.extend_from_slice(&lib.0.0);
                Ok(())
            }
            DefOrigin::Member { container, kind, name, source_member } => {
                let len = u32::try_from(name.len()).map_err(|_| E::TooBig { what: "a DefOrigin member name" })?;
                out.push(1);
                out.extend_from_slice(&container.0.0);
                out.push(member_kind_byte(kind));
                out.extend_from_slice(&len.to_le_bytes());
                out.extend_from_slice(name);
                out.extend_from_slice(&source_member.0.0);
                Ok(())
            }
            DefOrigin::Opaque { definer, index, flags } => {
                out.push(2);
                out.extend_from_slice(&definer.0.to_le_bytes());
                out.extend_from_slice(&index.to_le_bytes());
                out.push(flags);
                Ok(())
            }
        }
    }

    /// Decodes a [`DefOrigin<'m>`] zero-copy from the front of `bytes`, returning `(origin, rest)`.
    pub fn decode(bytes: &'m [u8]) -> Result<(DefOrigin<'m>, &'m [u8]), HeadRecordError> {
        let (&tag, rest) = bytes.split_first().ok_or_else(|| E::Short { what: "DefOrigin tag", at: 0 })?;
        match tag {
            0 => {
                let (lib_b, tail) = split_bytes(rest, 32).ok_or_else(|| E::Short { what: "DefOrigin::Item key", at: 1 })?;
                let mut id = [0u8; 32];
                id.copy_from_slice(lib_b);
                Ok((DefOrigin::Item(LibKey(ContentId(id))), tail))
            }
            1 => {
                let (cont_b, r1) = split_bytes(rest, 32).ok_or_else(|| E::Short { what: "DefOrigin::Member container", at: 1 })?;
                let (&kind_b, r2) = r1.split_first().ok_or_else(|| E::Short { what: "DefOrigin::Member kind", at: 33 })?;
                let kind = member_kind_of_byte(kind_b)?;
                let (len_b, r3) = split_array(r2).ok_or_else(|| E::Short { what: "DefOrigin::Member name len", at: 34 })?;
                let len = usize::try_from(u32::from_le_bytes(len_b))
                    .map_err(|_| E::TooBig { what: "DefOrigin::Member name len" })?;
                let (name, r4) = split_bytes(r3, len).ok_or_else(|| E::Short { what: "DefOrigin::Member name", at: 38 })?;
                let (src_b, tail) = split_bytes(r4, 32).ok_or_else(|| E::Short { what: "DefOrigin::Member source_member", at: 38 + len })?;
                let mut cont = [0u8; 32];
                cont.copy_from_slice(cont_b);
                let mut src = [0u8; 32];
                src.copy_from_slice(src_b);
                Ok((
                    DefOrigin::Member {
                        container: LibKey(ContentId(cont)),
                        kind,
                        name,
                        source_member: LibKey(ContentId(src)),
                    },
                    tail,
                ))
            }
            2 => {
                let (def_b, r1) = split_bytes(rest, 16).ok_or_else(|| E::Short { what: "DefOrigin::Opaque definer", at: 1 })?;
                let (idx_b, r2) = split_array(r1).ok_or_else(|| E::Short { what: "DefOrigin::Opaque index", at: 17 })?;
                let (&flags, tail) = r2.split_first().ok_or_else(|| E::Short { what: "DefOrigin::Opaque flags", at: 21 })?;
                let mut def = [0u8; 16];
                def.copy_from_slice(def_b);
                let index = u32::from_le_bytes(idx_b);
                Ok((DefOrigin::Opaque { definer: ItemKey(u128::from_le_bytes(def)), index, flags }, tail))
            }
            byte => Err(E::Byte { what: "DefOrigin tag", byte }),
        }
    }
}

pub(super) fn member_kind_byte(kind: super::keys::MemberKind) -> u8 {
    use super::keys::MemberKind;
    match kind {
        MemberKind::Fn => 0,
        MemberKind::Const => 1,
        MemberKind::Type => 2,
        MemberKind::Ctor => 3,
        MemberKind::Anon => 4,
    }
}

fn member_kind_of_byte(byte: u8) -> Result<super::keys::MemberKind, HeadRecordError> {
    use super::keys::MemberKind;
    match byte {
        0 => Ok(MemberKind::Fn),
        1 => Ok(MemberKind::Const),
        2 => Ok(MemberKind::Type),
        3 => Ok(MemberKind::Ctor),
        4 => Ok(MemberKind::Anon),
        _ => Err(E::Byte { what: "DefOrigin::Member kind", byte }),
    }
}

/// Function kind tag stored in [`FnRowFacts::kind`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum FnRowKind {
    Free = 0,
    Trait = 1,
    Impl = 2,
    Foreign = 3,
    Ctor = 4,
    Const = 5,
    Static = 6,
}

impl FnRowKind {
    pub const fn to_byte(self) -> u8 {
        match self {
            FnRowKind::Free => 0,
            FnRowKind::Trait => 1,
            FnRowKind::Impl => 2,
            FnRowKind::Foreign => 3,
            FnRowKind::Ctor => 4,
            FnRowKind::Const => 5,
            FnRowKind::Static => 6,
        }
    }

    pub const fn from_byte(byte: u8) -> Option<FnRowKind> {
        match byte {
            0 => Some(FnRowKind::Free),
            1 => Some(FnRowKind::Trait),
            2 => Some(FnRowKind::Impl),
            3 => Some(FnRowKind::Foreign),
            4 => Some(FnRowKind::Ctor),
            5 => Some(FnRowKind::Const),
            6 => Some(FnRowKind::Static),
            _ => None,
        }
    }
}

/// Fixed-width 32-byte POD function facts for zero-copy codegen (`HeadView` / `UnifiedAdts`),
/// eliminating `LazyProgram::row` (`symbols_of` / `head_abi` / `placed_fn` / `intrinsic_rule`).
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FnRowFacts {
    /// [`FnRowKind`] discriminant (`0..=6`).
    pub kind: u8,
    /// [`blaze_build::Abi`] discriminant, or `u8::MAX` for an ABI the builder does not support.
    pub abi: u8,
    /// Non-unwinding state (`0=may unwind`, `1=nounwind`, `2=unsaid`).
    pub nounwind: u8,
    /// `#[track_caller]` (`0=false`, `1=true`).
    pub track_caller: u8,
    /// `#[rustc_std_internal_symbol]` / std internal (`0=false`, `1=true`).
    pub is_std_internal: u8,
    /// Allocator shim tag (`0=none`, `1..` allocator shim id).
    pub alloc_shim: u8,
    /// Intrinsic category (`0=none`, `1=Table`, `2=Target`).
    pub intrinsic_kind: u8,
    /// Declaration mode, including for readers that never decode the embedded head.
    pub fn_mode: tc::FnMode,
    /// Raw `blaze_lir::func::FnAttrs` bitmask.
    pub fn_attrs: u32,
    /// Declared parameter count for C-variadic foreign fns ([`FN_ROW_NONE`] when not variadic).
    pub c_variadic: u32,
    /// Intrinsic ordinal ([`FN_ROW_NONE`] when `intrinsic_kind == 0`).
    pub intrinsic: u32,
    /// Trait/impl owner ordinal for `Trait` / `Impl` kinds (`0` otherwise).
    pub owner_index: u32,
    using_caps: u16,
    reserved: [u8; 6],
}

const _: () = assert!(core::mem::size_of::<FnRowFacts>() == 32);

impl FnRowFacts {
    /// Derives [`FnRowFacts`] from a lowered [`FnHead`].
    pub fn from_fn_head(head: &FnHead<'_>, is_static: bool, is_const: bool) -> FnRowFacts {
        let kind = if is_static {
            FnRowKind::Static
        } else if is_const {
            FnRowKind::Const
        } else if !head.has_body && head.container.is_none() {
            FnRowKind::Foreign
        } else {
            FnRowKind::Free
        };
        let (abi, nounwind) = match blaze_build::Abi::from_typeck(head.header.abi) {
            Some((abi, nounwind)) => (abi.to_byte(), u8::from(nounwind)),
            None => (u8::MAX, 2),
        };
        let c_variadic = if head.c_variadic {
            u32::try_from(head.inputs.len()).unwrap_or(FN_ROW_NONE)
        } else {
            FN_ROW_NONE
        };
        let fn_attrs = if nounwind == 1 { blaze_lir::func::FnAttrs::NOUNWIND } else { 0 };
        FnRowFacts {
            kind: kind.to_byte(),
            abi,
            nounwind,
            track_caller: 0,
            is_std_internal: u8::from(head.qualifiers.internal_symbol()),
            alloc_shim: 0,
            intrinsic_kind: 0,
            fn_mode: head.qualifiers.fn_mode(),
            fn_attrs,
            c_variadic,
            intrinsic: FN_ROW_NONE,
            owner_index: 0,
            using_caps: head.authority.using_caps().bits(),
            reserved: [0; 6],
        }
    }

    #[inline]
    pub const fn row_kind(self) -> Option<FnRowKind> {
        FnRowKind::from_byte(self.kind)
    }

    pub const fn fn_using_caps(self) -> blaze_air::const_eval_seam::ConstUsingCaps {
        blaze_air::const_eval_seam::ConstUsingCaps::from_bits(self.using_caps)
    }

    #[inline]
    pub const fn abi_enum(self) -> Option<blaze_build::Abi> {
        blaze_build::Abi::from_byte(self.abi)
    }

    #[inline]
    pub const fn nounwind_opt(self) -> Option<bool> {
        match self.nounwind {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    #[inline]
    pub const fn is_track_caller(self) -> bool {
        self.track_caller != 0
    }

    #[inline]
    pub const fn lir_attrs(self) -> blaze_lir::func::FnAttrs {
        blaze_lir::func::FnAttrs(self.fn_attrs)
    }

    #[inline]
    pub const fn c_variadic_count(self) -> Option<u32> {
        if self.c_variadic == FN_ROW_NONE { None } else { Some(self.c_variadic) }
    }

    #[inline]
    pub const fn is_std_internal_fn(self) -> bool {
        self.is_std_internal != 0
    }

    /// Canonical 32-byte little-endian encoding (zero uninitialized padding).
    pub const fn to_le_bytes(self) -> [u8; 32] {
        let [fa_0, fa_1, fa_2, fa_3] = self.fn_attrs.to_le_bytes();
        let [cv_0, cv_1, cv_2, cv_3] = self.c_variadic.to_le_bytes();
        let [iv_0, iv_1, iv_2, iv_3] = self.intrinsic.to_le_bytes();
        let [oi_0, oi_1, oi_2, oi_3] = self.owner_index.to_le_bytes();
        let [cap_lo, cap_hi] = self.using_caps.to_le_bytes();
        [
            self.kind,
            self.abi,
            self.nounwind,
            self.track_caller,
            self.is_std_internal,
            self.alloc_shim,
            self.intrinsic_kind,
            fn_mode_byte(self.fn_mode),
            fa_0, fa_1, fa_2, fa_3,
            cv_0, cv_1, cv_2, cv_3,
            iv_0, iv_1, iv_2, iv_3,
            oi_0, oi_1, oi_2, oi_3,
            cap_lo, cap_hi, 0, 0, 0, 0, 0, 0,
        ]
    }

    /// Strictly verifies and decodes a 32-byte little-endian [`FnRowFacts`].
    pub fn from_le_bytes(b: [u8; 32]) -> Result<FnRowFacts, HeadRecordError> {
        let [
            kind, abi, nounwind, track_caller, is_std_internal, alloc_shim, intrinsic_kind, mode,
            fa_0, fa_1, fa_2, fa_3,
            cv_0, cv_1, cv_2, cv_3,
            iv_0, iv_1, iv_2, iv_3,
            oi_0, oi_1, oi_2, oi_3,
            cap_lo, cap_hi, reserved @ ..,
        ] = b;
        if FnRowKind::from_byte(kind).is_none() {
            return Err(E::Byte { what: "FnRowFacts::kind", byte: kind });
        }
        if abi != u8::MAX && blaze_build::Abi::from_byte(abi).is_none() {
            return Err(E::Byte { what: "FnRowFacts::abi", byte: abi });
        }
        if nounwind > 2 {
            return Err(E::Byte { what: "FnRowFacts::nounwind", byte: nounwind });
        }
        if track_caller > 1 {
            return Err(E::Byte { what: "FnRowFacts::track_caller", byte: track_caller });
        }
        if is_std_internal > 1 {
            return Err(E::Byte { what: "FnRowFacts::is_std_internal", byte: is_std_internal });
        }
        if intrinsic_kind > 2 {
            return Err(E::Byte { what: "FnRowFacts::intrinsic_kind", byte: intrinsic_kind });
        }
        let fn_mode = match mode {
            0 => tc::FnMode::Exec,
            1 => tc::FnMode::Proof,
            2 => tc::FnMode::Spec,
            byte => return Err(E::Byte { what: "FnRowFacts::fn_mode", byte }),
        };
        if reserved != [0; 6] {
            return Err(E::Shape { what: "FnRowFacts reserved bytes must be zero" });
        }
        Ok(FnRowFacts {
            kind,
            abi,
            nounwind,
            track_caller,
            is_std_internal,
            alloc_shim,
            intrinsic_kind,
            fn_mode,
            fn_attrs: u32::from_le_bytes([fa_0, fa_1, fa_2, fa_3]),
            c_variadic: u32::from_le_bytes([cv_0, cv_1, cv_2, cv_3]),
            intrinsic: u32::from_le_bytes([iv_0, iv_1, iv_2, iv_3]),
            owner_index: u32::from_le_bytes([oi_0, oi_1, oi_2, oi_3]),
            using_caps: u16::from_le_bytes([cap_lo, cap_hi]),
            reserved,
        })
    }
}

/// Zero-copy view of a trait's vtable slot table encoded inside a [`HeadView<'m>`] (`BZHV`).
#[derive(Clone, Copy, Debug)]
pub struct ObjectTraitView<'m> {
    pub shape: ContentId,
    supers_raw: &'m [u8],
    methods_raw: &'m [u8],
}

impl<'m> ObjectTraitView<'m> {
    /// Number of direct supertraits in declaration order.
    #[inline]
    pub fn super_count(&self) -> usize {
        self.supers_raw.len() / 24
    }

    /// Reads direct supertrait `index` (`0..super_count()`).
    pub fn super_at(&self, index: usize) -> Option<blaze_build::vtable::ObjectSuper> {
        let off = index.checked_mul(24)?;
        let row = self.supers_raw.get(off..off.checked_add(24)?)?;
        let (k, rest) = split_array(row)?;
        let (start, rest) = split_array(rest)?;
        let (len, _) = split_array(rest)?;
        let start = u32::from_le_bytes(start);
        let len = u32::from_le_bytes(len);
        Some(blaze_build::vtable::ObjectSuper {
            trait_: ItemKey(u128::from_le_bytes(k)),
            args: List { start, len },
        })
    }

    /// Number of methods in declaration order.
    #[inline]
    pub fn method_count(&self) -> usize {
        self.methods_raw.len() / 20
    }

    /// Reads method `index` (`0..method_count()`).
    pub fn method_at(&self, index: usize) -> Option<blaze_build::vtable::ObjectMethod> {
        use blaze_build::vtable::{MethodDispatch, ObjectMethod};
        let off = index.checked_mul(20)?;
        let row = self.methods_raw.get(off..off.checked_add(20)?)?;
        let (k, rest) = split_array(row)?;
        let dispatch = match *rest.first()? {
            0 => MethodDispatch::None,
            1 => MethodDispatch::Direct,
            2 => MethodDispatch::ByValueShim,
            _ => return None,
        };
        Some(ObjectMethod { item: ItemKey(u128::from_le_bytes(k)), dispatch })
    }
}

/// Zero-copy view of an ADT's layout summary encoded inside a [`HeadView<'m>`] (`BZHV`).
#[derive(Clone, Copy, Debug)]
pub struct AdtHeadView<'m> {
    pub kind: tc::AdtKind,
    pub generics: u32,
    pub repr: ReprAttrs,
    pub valid: blaze_build::layout::ValidRange,
    variants_raw: &'m [u8],
    fields_raw: &'m [u8],
    discrs_raw: &'m [u8],
    ty_nodes_raw: &'m [u8],
    ty_lists_raw: &'m [u8],
}

impl<'m> AdtHeadView<'m> {
    #[inline]
    pub fn variant_count(&self) -> usize {
        self.variants_raw.len() / 36
    }

    pub fn variant_non_exhaustive(&self, index: usize) -> Option<bool> {
        let at = index.checked_mul(36)?.checked_add(26)?;
        Some(*self.variants_raw.get(at)? != 0)
    }

    pub fn variant_at(&self, index: usize) -> Option<tc::Variant> {
        let off = index.checked_mul(36)?;
        let row = self.variants_raw.get(off..off.checked_add(36)?)?;
        let (k, rest) = split_array(row)?;
        let (name, rest) = split_array(rest)?;
        let name = u64::from_le_bytes(name);
        let ([ctor, cold, _, _], rest) = split_array::<4>(rest)?;
        let ctor = match ctor {
            0 => tc::CtorKind::Braces,
            1 => tc::CtorKind::Tuple,
            2 => tc::CtorKind::Unit,
            _ => return None,
        };
        let (start, rest) = split_array(rest)?;
        let (len, _) = split_array(rest)?;
        let start = u32::from_le_bytes(start);
        let len = u32::from_le_bytes(len);
        Some(tc::Variant {
            key: ItemKey(u128::from_le_bytes(k)),
            name: Name(name),
            ctor,
            is_cold: cold != 0,
            fields: List { start, len },
        })
    }

    #[inline]
    pub fn field_count(&self) -> usize {
        self.fields_raw.len() / 12
    }

    pub fn field_at(&self, index: usize) -> Option<tc::Field> {
        let off = index.checked_mul(12)?;
        let row = self.fields_raw.get(off..off.checked_add(12)?)?;
        let (name, rest) = split_array(row)?;
        let (ty, _) = split_array(rest)?;
        let name = u64::from_le_bytes(name);
        let ty = u32::from_le_bytes(ty);
        Some(tc::Field { name: Name(name), ty: PTy(ty) })
    }

    #[inline]
    pub fn discriminant(&self, variant: u32) -> Option<i128> {
        let idx = usize::try_from(variant).ok()?;
        let off = idx.checked_mul(16)?;
        let row = self.discrs_raw.get(off..off.checked_add(16)?)?;
        let mut arr = [0u8; 16];
        arr.copy_from_slice(row);
        Some(i128::from_le_bytes(arr))
    }

    /// Number of embedded `TyWords` nodes in this ADT's local portable type table.
    #[inline]
    pub fn ty_node_count(&self) -> usize {
        self.ty_nodes_raw.len() / HEAD_TY_BYTES
    }

    /// Decodes local type node `index` (`0..ty_node_count()`).
    pub fn ty_node_at(&self, index: usize) -> Option<PNode> {
        let off = index.checked_mul(HEAD_TY_BYTES)?;
        read_head_ty(self.ty_nodes_raw.get(off..off.checked_add(HEAD_TY_BYTES)?)?.try_into().ok()?)
    }

    /// Number of embedded `u32` list words in this ADT's local portable type table.
    #[inline]
    pub fn ty_list_count(&self) -> usize {
        self.ty_lists_raw.len() / 4
    }

    /// Reads local type list entry `index` (`0..ty_list_count()`).
    pub fn ty_list_at(&self, index: usize) -> Option<PTy> {
        let off = index.checked_mul(4)?;
        let (row, _) = split_array(self.ty_lists_raw.get(off..)?)?;
        Some(PTy(u32::from_le_bytes(row)))
    }
}

/// Kind of head held by a zero-copy [`HeadView<'m>`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeadViewKind {
    Fn,
    Adt,
    Ctor,
    Trait,
    Impl,
    Alias,
    TraitAlias,
    Opaque,
    AliasRefused,
    FnRefused,
}

/// Input bundle for [`encode_extended_head`] (`BZHV` zero-copy envelope).
#[derive(Clone, Copy)]
pub struct ExtendedHeadInput<'a> {
    pub key: ItemKey,
    pub kind: HeadViewKind,
    pub origin: DefOrigin<'a>,
    pub fn_facts: Option<FnRowFacts>,
    pub export_symbol: Option<&'a str>,
    pub link_symbol: Option<&'a str>,
    pub object_trait: Option<ObjectTraitInput<'a>>,
    pub adt: Option<AdtHeadInput<'a>>,
    pub raw_bzhd: &'a [u8],
}

/// Trait-object vtable shape input for [`ExtendedHeadInput`].
#[derive(Clone, Copy)]
pub struct ObjectTraitInput<'a> {
    pub shape: ContentId,
    pub supers: &'a [blaze_build::vtable::ObjectSuper],
    pub methods: &'a [blaze_build::vtable::ObjectMethod],
}

/// ADT layout summary input for [`ExtendedHeadInput`].
#[derive(Clone, Copy)]
pub struct AdtHeadInput<'a> {
    pub kind: tc::AdtKind,
    pub generics: u32,
    pub repr: ReprAttrs,
    pub valid: blaze_build::layout::ValidRange,
    pub variants: &'a [tc::Variant],
    pub variant_non_exhaustive: &'a [bool],
    pub fields: &'a [tc::Field],
    pub discrs: &'a [i128],
    pub tys: PTys<'a>,
}

/// Zero-copy verified view over an mmap'd head record (`BZHD` or extended `BZHV` with
/// [`DefOrigin`], 32-byte [`FnRowFacts`], [`ObjectTraitView`], and [`AdtHeadView`]).
///
/// `Copy`, `Send + Sync`. Opening uses temporary storage to validate the embedded head.
#[derive(Clone, Copy, Debug)]
pub struct HeadView<'m> {
    bytes: &'m [u8],
    key: ItemKey,
    kind: HeadViewKind,
    origin: Option<DefOrigin<'m>>,
    fn_facts: Option<FnRowFacts>,
    export_symbol: Option<&'m str>,
    link_symbol: Option<&'m str>,
    object_trait: Option<ObjectTraitView<'m>>,
    adt: Option<AdtHeadView<'m>>,
    raw_bzhd: &'m [u8],
}

impl<'m> HeadView<'m> {
    /// Opens an extended zero-copy `BZHV` head record in place
    /// (Rule 24: legacy `BZHD` fallback deleted; all `HeadView` records use `BZHV`).
    #[inline]
    pub fn open(bytes: &'m [u8]) -> Result<HeadView<'m>, HeadRecordError> {
        HeadView::open_extended(bytes)
    }

    /// Opens and strictly verifies an extended `BZHV` record in place.
    pub fn open_extended(bytes: &'m [u8]) -> Result<HeadView<'m>, HeadRecordError> {
        let short = || E::Short { what: "BZHV header", at: 0 };
        let (hdr, mut rest) = split_bytes(bytes, 28).ok_or_else(short)?;
        let (magic, hdr) = split_bytes(hdr, 4).ok_or_else(short)?;
        if magic != EXTENDED_HEAD_MAGIC.as_slice() {
            return Err(E::NotThisRecord);
        }
        let (version, hdr) = split_array(hdr).ok_or_else(short)?;
        let found = u32::from_le_bytes(version);
        if found != EXTENDED_HEAD_VERSION {
            return Err(E::Version { format: "BZHV", expected: EXTENDED_HEAD_VERSION, found });
        }
        let (key_b, trailer) = split_array(hdr).ok_or_else(short)?;
        let key = ItemKey(u128::from_le_bytes(key_b));
        let &[kind, flags, r0, r1] = trailer else { return Err(short()) };
        let kind = head_view_kind_of_bzhd(kind)?;
        if r0 != 0 || r1 != 0 {
            return Err(E::Shape { what: "BZHV header reserved bytes must be zero" });
        }
        let (origin, after_origin) = DefOrigin::decode(rest)?;
        rest = after_origin;

        let fn_facts = if flags & 0x01 != 0 {
            let (fb, tail) = split_bytes(rest, 32).ok_or_else(|| E::Short { what: "BZHV FnRowFacts", at: bytes.len() - rest.len() })?;
            let mut arr = [0u8; 32];
            arr.copy_from_slice(fb);
            rest = tail;
            Some(FnRowFacts::from_le_bytes(arr)?)
        } else {
            None
        };

        let export_symbol = if flags & 0x02 != 0 {
            let (s, tail) = read_utf8_slice(rest, "BZHV export_symbol")?;
            rest = tail;
            Some(s)
        } else {
            None
        };

        let link_symbol = if flags & 0x04 != 0 {
            let (s, tail) = read_utf8_slice(rest, "BZHV link_symbol")?;
            rest = tail;
            Some(s)
        } else {
            None
        };

        let object_trait = if flags & 0x08 != 0 {
            let (ot, tail) = decode_object_trait_view(rest)?;
            rest = tail;
            Some(ot)
        } else {
            None
        };

        let adt = if flags & 0x10 != 0 {
            let (a, tail) = decode_adt_head_view(rest, key)?;
            rest = tail;
            Some(a)
        } else {
            None
        };

        let (bzhd_len_b, after_len) = split_array(rest).ok_or_else(|| E::Short { what: "BZHV raw_bzhd len", at: bytes.len() - rest.len() })?;
        let bzhd_len = usize::try_from(u32::from_le_bytes(bzhd_len_b))
            .map_err(|_| E::TooBig { what: "BZHV raw_bzhd len" })?;
        let (raw_bzhd, trailing) = split_bytes(after_len, bzhd_len).ok_or_else(|| E::Short { what: "BZHV raw_bzhd", at: bytes.len() - after_len.len() })?;
        if !trailing.is_empty() {
            return Err(E::Trailing { at: bytes.len() - trailing.len() });
        }
        if flags & !0x1f != 0 {
            return Err(E::Byte { what: "BZHV flags", byte: flags });
        }
        check_embedded_head(raw_bzhd, key, kind, fn_facts)?;
        Ok(HeadView {
            bytes,
            key,
            kind,
            origin: Some(origin),
            fn_facts,
            export_symbol,
            link_symbol,
            object_trait,
            adt,
            raw_bzhd,
        })
    }

    #[inline]
    pub const fn bytes(&self) -> &'m [u8] {
        self.bytes
    }

    #[inline]
    pub const fn key(&self) -> ItemKey {
        self.key
    }

    #[inline]
    pub const fn kind(&self) -> HeadViewKind {
        self.kind
    }

    #[inline]
    pub const fn origin(&self) -> Option<DefOrigin<'m>> {
        self.origin
    }

    #[inline]
    pub const fn fn_facts(&self) -> Option<FnRowFacts> {
        self.fn_facts
    }

    #[inline]
    pub const fn export_symbol(&self) -> Option<&'m str> {
        self.export_symbol
    }

    #[inline]
    pub const fn link_symbol(&self) -> Option<&'m str> {
        self.link_symbol
    }

    #[inline]
    pub const fn object_trait(&self) -> Option<ObjectTraitView<'m>> {
        self.object_trait
    }

    #[inline]
    pub const fn adt(&self) -> Option<AdtHeadView<'m>> {
        self.adt
    }

    #[inline]
    pub const fn raw_bzhd(&self) -> &'m [u8] {
        self.raw_bzhd
    }
}

/// Use the full reader even without a summary. The source digest of an external
/// item is checked separately when that source is supplied to the store.
fn check_embedded_head(bytes: &[u8], key: ItemKey, kind: HeadViewKind, facts: Option<FnRowFacts>) -> Result<(), E> {
    let alloc = Alloc::global();
    let tys = super::rows::stable_tys(alloc).map_err(E::table)?;
    let decoded = decode_retaining_with(bytes, ReadText::Embedded, &tys, alloc, None, None)?;
    if bytes.get(8).copied() != Some(bzhd_kind_of_view(kind)) {
        return Err(E::Shape { what: "BZHV kind disagrees with BZHD" });
    }
    if let HeadRef::Fn { key: fn_key, head, .. } = decoded.as_ref() {
        if fn_key != key || facts.is_some_and(|row| row.using_caps != head.authority.using_caps().bits()) {
            return Err(E::Shape { what: "BZHV function key or using capabilities disagree with BZHD" });
        }
    } else if facts.is_some() {
        return Err(E::Shape { what: "BZHV function facts on a non-function head" });
    }
    Ok(())
}

/// Encodes one extended zero-copy `BZHV` head record into `alloc`.
pub fn encode_extended_head<'a>(input: &ExtendedHeadInput<'_>, alloc: Alloc<'a>) -> Result<RecordBytes<'a>, HeadRecordError> {
    check_embedded_head(input.raw_bzhd, input.key, input.kind, input.fn_facts)?;
    let mut out = RecordBytes::new_in(alloc);
    let mut flags: u8 = 0;
    if input.fn_facts.is_some() {
        flags |= 0x01;
    }
    if input.export_symbol.is_some() {
        flags |= 0x02;
    }
    if input.link_symbol.is_some() {
        flags |= 0x04;
    }
    if input.object_trait.is_some() {
        flags |= 0x08;
    }
    if input.adt.is_some() {
        flags |= 0x10;
    }
    out.extend_from_slice(&EXTENDED_HEAD_MAGIC);
    out.extend_from_slice(&EXTENDED_HEAD_VERSION.to_le_bytes());
    out.extend_from_slice(&input.key.0.to_le_bytes());
    out.push(bzhd_kind_of_view(input.kind));
    out.push(flags);
    out.extend_from_slice(&[0u8; 2]);
    input.origin.encode_into(&mut out)?;

    if let Some(ff) = input.fn_facts {
        out.extend_from_slice(&ff.to_le_bytes());
    }
    if let Some(s) = input.export_symbol {
        write_utf8_slice(&mut out, s, "BZHV export_symbol")?;
    }
    if let Some(s) = input.link_symbol {
        write_utf8_slice(&mut out, s, "BZHV link_symbol")?;
    }
    if let Some(ot) = input.object_trait {
        out.extend_from_slice(&ot.shape.0);
        let sc = u32::try_from(ot.supers.len()).map_err(|_| E::TooBig { what: "ObjectTrait supers" })?;
        let mc = u32::try_from(ot.methods.len()).map_err(|_| E::TooBig { what: "ObjectTrait methods" })?;
        out.extend_from_slice(&sc.to_le_bytes());
        out.extend_from_slice(&mc.to_le_bytes());
        for s in ot.supers {
            out.extend_from_slice(&s.trait_.0.to_le_bytes());
            out.extend_from_slice(&s.args.start.to_le_bytes());
            out.extend_from_slice(&s.args.len.to_le_bytes());
        }
        for m in ot.methods {
            out.extend_from_slice(&m.item.0.to_le_bytes());
            let d = match m.dispatch {
                blaze_build::vtable::MethodDispatch::None => 0u8,
                blaze_build::vtable::MethodDispatch::Direct => 1u8,
                blaze_build::vtable::MethodDispatch::ByValueShim => 2u8,
            };
            out.extend_from_slice(&[d, 0, 0, 0]);
        }
    }
    if let Some(adt) = input.adt {
        encode_adt_head_input(&mut out, input.key, &adt)?;
    }
    let bzhd_len = u32::try_from(input.raw_bzhd.len()).map_err(|_| E::TooBig { what: "BZHV raw_bzhd" })?;
    out.extend_from_slice(&bzhd_len.to_le_bytes());
    out.extend_from_slice(input.raw_bzhd);
    Ok(out)
}

fn head_view_kind_of_bzhd(byte: u8) -> Result<HeadViewKind, HeadRecordError> {
    match byte {
        K_FN => Ok(HeadViewKind::Fn),
        K_ADT => Ok(HeadViewKind::Adt),
        K_CTOR => Ok(HeadViewKind::Ctor),
        K_TRAIT => Ok(HeadViewKind::Trait),
        K_IMPL => Ok(HeadViewKind::Impl),
        K_ALIAS => Ok(HeadViewKind::Alias),
        K_TRAIT_ALIAS => Ok(HeadViewKind::TraitAlias),
        K_OPAQUE => Ok(HeadViewKind::Opaque),
        K_ALIAS_REFUSED => Ok(HeadViewKind::AliasRefused),
        K_FN_REFUSED => Ok(HeadViewKind::FnRefused),
        _ => Err(E::Byte { what: "head view kind", byte }),
    }
}

fn bzhd_kind_of_view(kind: HeadViewKind) -> u8 {
    match kind {
        HeadViewKind::Fn => K_FN,
        HeadViewKind::Adt => K_ADT,
        HeadViewKind::Ctor => K_CTOR,
        HeadViewKind::Trait => K_TRAIT,
        HeadViewKind::Impl => K_IMPL,
        HeadViewKind::Alias => K_ALIAS,
        HeadViewKind::TraitAlias => K_TRAIT_ALIAS,
        HeadViewKind::Opaque => K_OPAQUE,
        HeadViewKind::AliasRefused => K_ALIAS_REFUSED,
        HeadViewKind::FnRefused => K_FN_REFUSED,
    }
}

fn write_utf8_slice(out: &mut RecordBytes<'_>, s: &str, what: &'static str) -> Result<(), HeadRecordError> {
    let len = u32::try_from(s.len()).map_err(|_| E::TooBig { what })?;
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

/// Keep the decoder's offset relative to the field until we select the offending byte.
struct InvalidText<'m> {
    what: &'static str,
    bytes: &'m [u8],
    error: core::str::Utf8Error,
}

impl InvalidText<'_> {
    fn diagnostic(self) -> HeadRecordError {
        let at = self.error.valid_up_to();
        match self.bytes.get(at) {
            Some(&byte) => E::Byte { what: self.what, byte },
            None => E::Short { what: self.what, at },
        }
    }
}

fn record_utf8<'m>(bytes: &'m [u8], what: &'static str) -> Result<&'m str, InvalidText<'m>> {
    core::str::from_utf8(bytes).map_err(|error| InvalidText { what, bytes, error })
}

fn read_utf8_slice<'m>(bytes: &'m [u8], what: &'static str) -> Result<(&'m str, &'m [u8]), HeadRecordError> {
    let (len_b, rest) = split_array(bytes).ok_or_else(|| E::Short { what, at: 0 })?;
    let len = usize::try_from(u32::from_le_bytes(len_b))
        .map_err(|_| E::TooBig { what })?;
    let (slice, tail) = split_bytes(rest, len).ok_or_else(|| E::Short { what, at: 4 })?;
    let s = record_utf8(slice, what).map_err(InvalidText::diagnostic)?;
    Ok((s, tail))
}

fn decode_object_trait_view<'m>(bytes: &'m [u8]) -> Result<(ObjectTraitView<'m>, &'m [u8]), HeadRecordError> {
    let short = || E::Short { what: "ObjectTraitView header", at: 0 };
    let (shape, rest) = split_array(bytes).ok_or_else(short)?;
    let (sc, rest) = split_array(rest).ok_or_else(short)?;
    let (mc, rest) = split_array(rest).ok_or_else(short)?;
    let sc = usize::try_from(u32::from_le_bytes(sc)).map_err(|_| E::TooBig { what: "ObjectTrait supers" })?;
    let mc = usize::try_from(u32::from_le_bytes(mc)).map_err(|_| E::TooBig { what: "ObjectTrait methods" })?;
    let sbytes = sc.checked_mul(24).ok_or(E::TooBig { what: "ObjectTrait supers bytes" })?;
    let mbytes = mc.checked_mul(20).ok_or(E::TooBig { what: "ObjectTrait methods bytes" })?;
    let (supers_raw, r1) = split_bytes(rest, sbytes).ok_or_else(|| E::Short { what: "ObjectTrait supers", at: 40 })?;
    let (methods_raw, tail) = split_bytes(r1, mbytes).ok_or_else(|| E::Short { what: "ObjectTrait methods", at: 40 + sbytes })?;
    for row in methods_raw.chunks_exact(20) {
        let &[.., dispatch, a, b, c] = row else { return Err(E::Short { what: "ObjectMethod", at: 40 + sbytes }) };
        if dispatch > 2 || a != 0 || b != 0 || c != 0 {
            return Err(E::Byte { what: "ObjectMethod dispatch/padding", byte: dispatch });
        }
    }
    Ok((ObjectTraitView { shape: ContentId(shape), supers_raw, methods_raw }, tail))
}

fn encode_adt_head_input(out: &mut RecordBytes<'_>, owner: ItemKey, adt: &AdtHeadInput<'_>) -> Result<(), HeadRecordError> {
    crate::front_words::check_repr(adt.repr).map_err(|what| E::Shape { what })?;
    AdtRow::validate_variants(owner, adt.kind, adt.variants, adt.variant_non_exhaustive, adt.fields.len(), *out.allocator())
        .map_err(|what| E::Shape { what })?;
    out.push(match adt.kind {
        tc::AdtKind::Struct => 0,
        tc::AdtKind::Enum => 1,
        tc::AdtKind::Union => 2,
    });
    let repr_bits = u8::from(adt.repr.c)
        | (u8::from(adt.repr.transparent) << 1)
        | (u8::from(adt.repr.simd) << 2)
        | (u8::from(adt.repr.hide_niche) << 3)
        | (u8::from(adt.repr.soa) << 4)
        | (u8::from(adt.repr.wire_version.is_some()) << 5);
    out.push(repr_bits);
    match adt.repr.int {
        None => {
            out.push(0);
            out.push(0);
        }
        Some(IntRepr::Signed(i)) => {
            out.push(1);
            out.push(int_tag(i));
        }
        Some(IntRepr::Unsigned(u)) => {
            out.push(2);
            out.push(uint_tag(u));
        }
    }
    match adt.repr.packed {
        None => out.extend_from_slice(&[0, 0]),
        Some(n) => out.extend_from_slice(&[1, n]),
    }
    match adt.repr.align {
        None => out.extend_from_slice(&[0, 0]),
        Some(n) => out.extend_from_slice(&[1, n]),
    }
    out.extend_from_slice(&adt.generics.to_le_bytes());
    let vflags = u8::from(adt.valid.start.is_some()) | (u8::from(adt.valid.end.is_some()) << 1);
    let [wlo, whi] = adt.repr.wire_version.unwrap_or(0).to_le_bytes();
    out.extend_from_slice(&[vflags, 0, wlo, whi]);
    out.extend_from_slice(&adt.valid.start.unwrap_or(0).to_le_bytes());
    out.extend_from_slice(&adt.valid.end.unwrap_or(0).to_le_bytes());
    let vc = u32::try_from(adt.variants.len()).map_err(|_| E::TooBig { what: "AdtHeadInput variants" })?;
    let fc = u32::try_from(adt.fields.len()).map_err(|_| E::TooBig { what: "AdtHeadInput fields" })?;
    let dc = u32::try_from(adt.discrs.len()).map_err(|_| E::TooBig { what: "AdtHeadInput discrs" })?;
    let nc = u32::try_from(adt.tys.len()).map_err(|_| E::TooBig { what: "AdtHeadInput ty nodes" })?;
    let lc = u32::try_from(adt.tys.lists_len()).map_err(|_| E::TooBig { what: "AdtHeadInput ty lists" })?;
    out.extend_from_slice(&vc.to_le_bytes());
    out.extend_from_slice(&fc.to_le_bytes());
    out.extend_from_slice(&dc.to_le_bytes());
    out.extend_from_slice(&nc.to_le_bytes());
    out.extend_from_slice(&lc.to_le_bytes());
    for (v, &marked) in adt.variants.iter().zip(adt.variant_non_exhaustive.iter()) {
        out.extend_from_slice(&v.key.0.to_le_bytes());
        out.extend_from_slice(&v.name.0.to_le_bytes());
        let c = match v.ctor {
            tc::CtorKind::Braces => 0u8,
            tc::CtorKind::Tuple => 1u8,
            tc::CtorKind::Unit => 2u8,
        };
        out.extend_from_slice(&[c, u8::from(v.is_cold), u8::from(marked), 0]);
        out.extend_from_slice(&v.fields.start.to_le_bytes());
        out.extend_from_slice(&v.fields.len.to_le_bytes());
    }
    for f in adt.fields {
        out.extend_from_slice(&f.name.0.to_le_bytes());
        out.extend_from_slice(&f.ty.0.to_le_bytes());
    }
    for &d in adt.discrs {
        out.extend_from_slice(&d.to_le_bytes());
    }
    for &node in adt.tys.nodes() {
        out.extend_from_slice(&write_head_ty(node));
    }
    for &entry in adt.tys.lists() {
        out.extend_from_slice(&entry.0.to_le_bytes());
    }
    Ok(())
}

// AIR type words use record-local identities. These standalone rows append the
// absolute item identity and, for projections, the member name. A constant
// uses the identity field for its bits.
const HEAD_TY_BYTES: usize = 44;
const HEAD_TY_INFER: u8 = 23;
const HEAD_TY_ERROR: u8 = 24;

fn write_head_ty(node: PNode) -> [u8; HEAD_TY_BYTES] {
    use blaze_typeck::typed_body::{AirTy, ConstBitsId, ItemId, PortableTy as T, Range, encode_ty};

    let mut row = [0; HEAD_TY_BYTES];
    let [tag, _, _, _, payload @ ..] = &mut row;
    let mut identity = [0; 16];
    let mut member = [0; 8];
    let extra = &mut identity;
    let item = |extra: &mut [u8; 16], key: ItemKey| {
        *extra = key.0.to_le_bytes();
        ItemId(0)
    };
    let range = |l: List| Range { start: l.start, end: l.start.wrapping_add(l.len) };
    let ty = match node {
        PNode::Bool => T::Bool,
        PNode::Char => T::Char,
        PNode::Never => T::Never,
        PNode::Str => T::Str,
        PNode::Int(IntTy::Isize) => T::Isize,
        PNode::Int(IntTy::I8) => T::I8,
        PNode::Int(IntTy::I16) => T::I16,
        PNode::Int(IntTy::I32) => T::I32,
        PNode::Int(IntTy::I64) => T::I64,
        PNode::Int(IntTy::I128) => T::I128,
        PNode::Int(IntTy::Bits(w)) => T::BitInt { signed: true, bits: w.get() },
        PNode::Uint(UintTy::Usize) => T::Usize,
        PNode::Uint(UintTy::U8) => T::U8,
        PNode::Uint(UintTy::U16) => T::U16,
        PNode::Uint(UintTy::U32) => T::U32,
        PNode::Uint(UintTy::U64) => T::U64,
        PNode::Uint(UintTy::U128) => T::U128,
        PNode::Uint(UintTy::Bits(w)) => T::BitInt { signed: false, bits: w.get() },
        PNode::Float(FloatTy::F16) => T::F16,
        PNode::Float(FloatTy::F32) => T::F32,
        PNode::Float(FloatTy::F64) => T::F64,
        PNode::Float(FloatTy::F128) => T::F128,
        PNode::Ref(Mutbl::Not, t) => T::SharedRef(AirTy(t.0)),
        PNode::Ref(Mutbl::Mut, t) => T::MutRef(AirTy(t.0)),
        PNode::Ptr(Mutbl::Not, t) => T::RawConst(AirTy(t.0)),
        PNode::Ptr(Mutbl::Mut, t) => T::RawMut(AirTy(t.0)),
        PNode::OutRef(t) => T::OutRef(AirTy(t.0)),
        PNode::Slice(t) => T::Slice(AirTy(t.0)),
        PNode::Tuple(l) => T::Tuple(range(l)),
        PNode::Union(l) => T::Union(range(l)),
        PNode::Dynamic(l) => T::DynTrait(range(l)),
        PNode::Adt(key, args) => T::Adt { item: item(extra, key), args: range(args) },
        PNode::FnDef(key, args) => T::FnDef { item: item(extra, key), args: range(args) },
        PNode::Opaque(key, args) => T::Opaque { item: item(extra, key), args: range(args) },
        PNode::ExTrait(key, args) => T::ExTrait { item: item(extra, key), args: range(args) },
        PNode::ExAuto(key) => T::ExAuto(item(extra, key)),
        PNode::Foreign(key) => T::Foreign(item(extra, key)),
        PNode::Closure { owner, ordinal, args } => T::Closure { item: item(extra, owner), ordinal, args: range(args) },
        PNode::Coroutine { owner, ordinal, args } => T::Coroutine { item: item(extra, owner), ordinal, args: range(args) },
        PNode::Param(i) => T::Param(i),
        PNode::ConstParam(i) => T::ConstParam(i),
        PNode::Array(t, n) => T::ArrayGeneric(AirTy(t.0), AirTy(n.0)),
        PNode::Pat(t, l) => T::Pattern { base: AirTy(t.0), members: range(l) },
        PNode::Record(schema, fields) => T::Record { schema: schema.0, fields: range(fields) },
        PNode::FnPtr(l, h) => T::FnPtr { sig: range(l), header: h.bits() },
        PNode::Future(e, a, b) => T::Future { ordinal: e.0, env: AirTy(a.0), output: AirTy(b.0) },
        PNode::Alias { trait_, name, args } => {
            member = name.0.to_le_bytes();
            T::Alias { item: item(extra, trait_), member: ItemId(0), args: range(args) }
        },
        PNode::ExProj { trait_, name, args, term } => {
            member = name.0.to_le_bytes();
            T::ExProjection { item: item(extra, trait_), args: range(args), term: AirTy(term.0) }
        },
        PNode::ConstValue { ty, bits } => {
            *extra = bits.to_le_bytes();
            T::ConstValue { ty: AirTy(ty.0), bits: ConstBitsId(0) }
        },
        PNode::Infer => {
            *tag = HEAD_TY_INFER;
            return row;
        }
        PNode::Error => {
            *tag = HEAD_TY_ERROR;
            return row;
        }
    };
    let wire = encode_ty(ty);
    *tag = wire.tag;
    let words = wire.w.into_iter().flat_map(u32::to_le_bytes);
    for (dst, byte) in payload.iter_mut().zip(words.chain(identity).chain(member)) {
        *dst = byte;
    }
    row
}

fn read_head_ty(row: &[u8; HEAD_TY_BYTES]) -> Option<PNode> {
    use blaze_typeck::typed_body::{PortableTy as T, Range, TyWords, decode_ty};

    let key = ItemKey(u128::from_le_bytes(row.get(20..36)?.try_into().ok()?));
    let name = Name(u64::from_le_bytes(row.get(36..44)?.try_into().ok()?));
    let list = |r: Range| List { start: r.start, len: r.end.wrapping_sub(r.start) };
    let mut words = [0; 4];
    for (word, bytes) in words.iter_mut().zip(row.get(4..20)?.chunks_exact(4)) {
        *word = u32::from_le_bytes(bytes.try_into().ok()?);
    }
    let ty = match *row.first()? {
        HEAD_TY_INFER => PNode::Infer,
        HEAD_TY_ERROR => PNode::Error,
        tag => match decode_ty(TyWords::new(tag, words))? {
            T::Bool => PNode::Bool,
            T::Char => PNode::Char,
            T::Never => PNode::Never,
            T::Str => PNode::Str,
            T::Isize => PNode::Int(IntTy::Isize),
            T::I8 => PNode::Int(IntTy::I8),
            T::I16 => PNode::Int(IntTy::I16),
            T::I32 => PNode::Int(IntTy::I32),
            T::I64 => PNode::Int(IntTy::I64),
            T::I128 => PNode::Int(IntTy::I128),
            T::Usize => PNode::Uint(UintTy::Usize),
            T::U8 => PNode::Uint(UintTy::U8),
            T::U16 => PNode::Uint(UintTy::U16),
            T::U32 => PNode::Uint(UintTy::U32),
            T::U64 => PNode::Uint(UintTy::U64),
            T::U128 => PNode::Uint(UintTy::U128),
            T::BitInt { signed: true, bits } => PNode::Int(IntTy::bits(bits)?),
            T::BitInt { signed: false, bits } => PNode::Uint(UintTy::bits(bits)?),
            T::F16 => PNode::Float(FloatTy::F16),
            T::F32 => PNode::Float(FloatTy::F32),
            T::F64 => PNode::Float(FloatTy::F64),
            T::F128 => PNode::Float(FloatTy::F128),
            T::SharedRef(t) => PNode::Ref(Mutbl::Not, PTy(t.0)),
            T::MutRef(t) => PNode::Ref(Mutbl::Mut, PTy(t.0)),
            T::RawConst(t) => PNode::Ptr(Mutbl::Not, PTy(t.0)),
            T::RawMut(t) => PNode::Ptr(Mutbl::Mut, PTy(t.0)),
            T::OutRef(t) => PNode::OutRef(PTy(t.0)),
            T::Slice(t) => PNode::Slice(PTy(t.0)),
            T::Tuple(r) => PNode::Tuple(list(r)),
            T::Union(r) => PNode::Union(list(r)),
            T::DynTrait(r) => PNode::Dynamic(list(r)),
            T::Adt { args, .. } => PNode::Adt(key, list(args)),
            T::FnDef { args, .. } => PNode::FnDef(key, list(args)),
            T::Opaque { args, .. } => PNode::Opaque(key, list(args)),
            T::ExTrait { args, .. } => PNode::ExTrait(key, list(args)),
            T::ExAuto(_) => PNode::ExAuto(key),
            T::Foreign(_) => PNode::Foreign(key),
            T::Closure { ordinal, args, .. } => PNode::Closure { owner: key, ordinal, args: list(args) },
            T::Coroutine { ordinal, args, .. } => PNode::Coroutine { owner: key, ordinal, args: list(args) },
            T::Param(i) => PNode::Param(i),
            T::ConstParam(i) => PNode::ConstParam(i),
            T::ArrayGeneric(t, n) => PNode::Array(PTy(t.0), PTy(n.0)),
            T::Pattern { base, members } => PNode::Pat(PTy(base.0), list(members)),
            T::Record { schema, fields } => PNode::Record(tc::RecordSchema(schema), list(fields)),
            T::FnPtr { sig, header } => PNode::FnPtr(list(sig), FnPtrHeader::from_bits(header)?),
            T::Future { ordinal, env, output } => PNode::Future(tc::ExprId(ordinal), PTy(env.0), PTy(output.0)),
            T::Alias { args, .. } => PNode::Alias { trait_: key, name, args: list(args) },
            T::ExProjection { args, term, .. } => PNode::ExProj { trait_: key, name, args: list(args), term: PTy(term.0) },
            T::ConstValue { ty, .. } => PNode::ConstValue { ty: PTy(ty.0), bits: key.0 },
            T::Unit | T::Array(..) | T::Capability(_) | T::Secret(_) => return None,
        },
    };
    (write_head_ty(ty) == *row).then_some(ty)
}

fn decode_adt_head_view<'m>(bytes: &'m [u8], owner: ItemKey) -> Result<(AdtHeadView<'m>, &'m [u8]), HeadRecordError> {
    let short = || E::Short { what: "AdtHeadView header", at: 0 };
    let (hdr, rest) = split_bytes(bytes, 68).ok_or_else(short)?;
    let &[kind, repr_bits, int_tag, int_byte, packed_tag, pack, align_tag, alignment,
        g0, g1, g2, g3, vflags, reserved, wlo, whi, ..] = hdr else {
        return Err(short());
    };
    let kind = match kind {
        0 => tc::AdtKind::Struct,
        1 => tc::AdtKind::Enum,
        2 => tc::AdtKind::Union,
        byte => return Err(E::Byte { what: "AdtHeadView kind", byte }),
    };
    if repr_bits & !0x3f != 0 {
        return Err(E::Byte { what: "AdtHeadView repr_bits", byte: repr_bits });
    }
    for (tag, payload) in [(int_tag, int_byte), (packed_tag, pack), (align_tag, alignment)] {
        if tag == 0 && payload != 0 {
            return Err(E::Shape { what: "an absent AdtHeadView repr option has a nonzero payload" });
        }
    }
    let int = match int_tag {
        0 => None,
        1 => Some(IntRepr::Signed(int_of(int_byte).ok_or_else(|| E::Byte { what: "an integer type", byte: int_byte })?)),
        2 => Some(IntRepr::Unsigned(uint_of(int_byte).ok_or_else(|| E::Byte { what: "an unsigned integer type", byte: int_byte })?)),
        byte => return Err(E::Byte { what: "AdtHeadView repr int tag", byte }),
    };
    let packed = match packed_tag {
        0 => None,
        1 => Some(pack),
        byte => return Err(E::Byte { what: "AdtHeadView repr packed tag", byte }),
    };
    let align = match align_tag {
        0 => None,
        1 => Some(alignment),
        byte => return Err(E::Byte { what: "AdtHeadView repr align tag", byte }),
    };
    let generics = u32::from_le_bytes([g0, g1, g2, g3]);
    let has_wire = repr_bits & 32 != 0;
    if vflags & !0x03 != 0 || reserved != 0 || (!has_wire && (wlo != 0 || whi != 0)) {
        return Err(E::Byte { what: "AdtHeadView valid flags", byte: vflags });
    }
    let wire_version = has_wire.then_some(u16::from_le_bytes([wlo, whi]));
    let repr = ReprAttrs {
        c: repr_bits & 1 != 0,
        int,
        transparent: repr_bits & 2 != 0,
        packed,
        align,
        simd: repr_bits & 4 != 0,
        hide_niche: repr_bits & 8 != 0,
        soa: repr_bits & 16 != 0,
        wire_version,
    };
    let repr = crate::front_words::check_repr(repr).map_err(|what| E::Shape { what })?;
    let vs: [u8; 16] = hdr.get(16..32).ok_or_else(short)?.try_into().map_err(|_| short())?;
    let ve: [u8; 16] = hdr.get(32..48).ok_or_else(short)?.try_into().map_err(|_| short())?;
    if (vflags & 1 == 0 && vs != [0; 16]) || (vflags & 2 == 0 && ve != [0; 16]) {
        return Err(E::Shape { what: "an absent AdtHeadView valid range bound has a nonzero payload" });
    }
    let valid = blaze_build::layout::ValidRange {
        start: (vflags & 1 != 0).then_some(u128::from_le_bytes(vs)),
        end: (vflags & 2 != 0).then_some(u128::from_le_bytes(ve)),
    };
    let count = |range: core::ops::Range<usize>| {
        let word = hdr.get(range).ok_or_else(short)?.try_into().map_err(|_| short())?;
        Ok::<u32, HeadRecordError>(u32::from_le_bytes(word))
    };
    let vc = usize::try_from(count(48..52)?).map_err(|_| E::TooBig { what: "AdtHeadView variants" })?;
    let field_count = count(52..56)?;
    let fc = usize::try_from(field_count).map_err(|_| E::TooBig { what: "AdtHeadView fields" })?;
    let dc = usize::try_from(count(56..60)?).map_err(|_| E::TooBig { what: "AdtHeadView discrs" })?;
    let nc = usize::try_from(count(60..64)?).map_err(|_| E::TooBig { what: "AdtHeadView ty nodes" })?;
    let lc = usize::try_from(count(64..68)?).map_err(|_| E::TooBig { what: "AdtHeadView ty lists" })?;
    let vbytes = vc.checked_mul(36).ok_or(E::TooBig { what: "AdtHeadView variants bytes" })?;
    let fbytes = fc.checked_mul(12).ok_or(E::TooBig { what: "AdtHeadView fields bytes" })?;
    let dbytes = dc.checked_mul(16).ok_or(E::TooBig { what: "AdtHeadView discrs bytes" })?;
    let nbytes = nc.checked_mul(HEAD_TY_BYTES).ok_or(E::TooBig { what: "AdtHeadView ty nodes bytes" })?;
    let lbytes = lc.checked_mul(4).ok_or(E::TooBig { what: "AdtHeadView ty lists bytes" })?;
    let (variants_raw, r1) = split_bytes(rest, vbytes).ok_or_else(|| E::Short { what: "AdtHeadView variants", at: 68 })?;
    let (fields_raw, r2) = split_bytes(r1, fbytes).ok_or_else(|| E::Short { what: "AdtHeadView fields", at: 68 + vbytes })?;
    let (discrs_raw, r3) = split_bytes(r2, dbytes).ok_or_else(|| E::Short { what: "AdtHeadView discrs", at: 68 + vbytes + fbytes })?;
    let (ty_nodes_raw, r4) = split_bytes(r3, nbytes).ok_or_else(|| E::Short { what: "AdtHeadView ty nodes", at: 68 + vbytes + fbytes + dbytes })?;
    let (ty_lists_raw, tail) = split_bytes(r4, lbytes).ok_or_else(|| E::Short { what: "AdtHeadView ty lists", at: 68 + vbytes + fbytes + dbytes + nbytes })?;
    let variant_key = |row: &[u8]| -> Result<[u8; 16], E> {
        let bad = || E::Shape { what: "an incomplete AdtHeadView variant key" };
        row.get(..16).ok_or_else(bad)?.try_into().map_err(|_| bad())
    };
    for row in variants_raw.chunks_exact(36) {
        let key = variant_key(row)?;
        if key == [0; 16] || key == owner.0.to_le_bytes() {
            return Err(E::Shape { what: "an AdtHeadView variant key is zero or equals its owner" });
        }
        let Some(&[ctor, cold, marked, padding, s0, s1, s2, s3, l0, l1, l2, l3]) = row.get(24..) else {
            return Err(E::Shape { what: "an incomplete AdtHeadView variant" });
        };
        let start = u32::from_le_bytes([s0, s1, s2, s3]);
        let len = u32::from_le_bytes([l0, l1, l2, l3]);
        if start.checked_add(len).map_or(true, |end| end > field_count) {
            return Err(E::Shape { what: "a variant's fields run past the ADT's" });
        }
        if cold > 1 {
            return Err(E::Byte { what: "AdtHeadView variant cold marker", byte: cold });
        }
        if marked > 1 || (marked != 0 && kind != tc::AdtKind::Enum) {
            return Err(E::Byte { what: "AdtHeadView variant non-exhaustive marker", byte: marked });
        }
        if ctor > 2 || padding != 0 {
            return Err(E::Byte { what: "AdtHeadView variant ctor/padding", byte: ctor });
        }
        if kind == tc::AdtKind::Union && ctor == 1 {
            return Err(E::Shape { what: "a union cannot have a tuple constructor" });
        }
    }
    // Sort full keys in scratch so even a shared prefix costs O(n log n).
    // The mapped rows stay in declaration order.
    const INLINE_KEYS: usize = 16;
    let duplicate = |keys: &mut [[u8; 16]]| -> Result<bool, E> {
        for (key, row) in keys.iter_mut().zip(variants_raw.chunks_exact(36)) {
            *key = variant_key(row)?;
        }
        keys.sort_unstable();
        Ok(keys.windows(2).any(|pair| matches!(pair, [a, b] if a == b)))
    };
    let mut inline = [[0; 16]; INLINE_KEYS];
    let has_duplicate = if let Some(keys) = inline.get_mut(..vc) {
        duplicate(keys)?
    } else {
        blaze_mem::frame::task(blaze_mem::Tag::Parse, |frame| {
            let rows = variants_raw.chunks_exact(36).len();
            let alloc = blaze_own::Erased::new(frame);
            let alloc = alloc.handle();
            let mut keys = with alloc = alloc {
                let keys = CapVec::try_with_capacity(rows)
                    .map_err(|cause| E::table(tc::CheckError::Limit(tc::Limit::Allocation(cause))))?;
                guard(keys, alloc)
            };
            with alloc = alloc { keys.0.resize(rows, [0u8; 16]); }
            duplicate(&mut keys.0)
        })?
    };
    if has_duplicate {
        return Err(E::Shape { what: "duplicate AdtHeadView variant key" });
    }
    Ok((
        AdtHeadView {
            kind,
            generics,
            repr,
            valid,
            variants_raw,
            fields_raw,
            discrs_raw,
            ty_nodes_raw,
            ty_lists_raw,
        },
        tail,
    ))
}

#[cfg(test)]
mod region_tests {
    //! Form 22: a head's regions in its record. Restore equals fresh in bytes (rule 26); every
    //! part survives; a column one slot short is refused at open; a lifetime-only edit moves
    //! the regions digest and not the erased one; an old form, a refused head and no head are
    //! each named by the reader.

    use super::{
        AdtHeadInput, AdtRow, Arity, AssocSides, CapVec, ClauseRegions, CoherenceMarks, ContentId,
        Count, Covariant, CtorSig, DefOrigin, E, EncodeScratch, ExtendedHeadInput, FiledRegions,
        FnHead, FnRowFacts, Head, HeadRecordError, HeadRef, HeadRegions, HeadView, HeadViewKind,
        ItemKey, LibKey, LifetimeParams, List, Mem, Name, NotLaidWhy, OwnedVec, PNode, PTy,
        PortableTys, ROutlives, RRegion, RecordBytes, RegionCol, RegionError, RegionFacts,
        RegionTable, RegionsUnread, ReprAttrs, SelfTy, SigPart, SuperLifetime, SuperLifetimes,
        TraitHead, UintTy, Unlaid, UnreadWhy, VERSION, checker_of, decode, decode_adt_head_view,
        encode, encode_adt_head_input, encode_extended_head, encode_with_digests_into, form_of,
        missing_origin, reader_digest, regions_digest, same, tc,
    };
    use blaze_typeck::{Abi, FnPtrHeader, Mutbl, Safety};

    const RUST: FnPtrHeader = FnPtrHeader { abi: Abi::Rust, safety: Safety::Safe, c_variadic: false };
    const S: ItemKey = ItemKey(0x5);
    const CTOR: ItemKey = ItemKey(0xc7);
    /// Two associated type names, `ASSOC_A < ASSOC_B`.
    const ASSOC_A: Name = Name(1);
    const ASSOC_B: Name = Name(2);

    fn a() -> Mem {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn invalid_symbol_keeps_its_field_and_utf8_offset() {
        assert!(matches!(
            super::record_utf8(&[b'a', 0xff], "BZHV link_symbol"),
            Err(super::InvalidText { what: "BZHV link_symbol", error, .. })
                if error.valid_up_to() == 1 && error.error_len() == Some(1)
        ));
        let bytes = [2, 0, 0, 0, b'a', 0xff];
        assert!(matches!(
            super::read_utf8_slice(&bytes, "BZHV link_symbol"),
            Err(E::Byte { what: "BZHV link_symbol", byte: 0xff })
        ));
    }

    /// Every refusal kind has its own byte and name, and reads back from its bytes (front2
    /// tables/head.rs form 12): the split of the one "position" kind by refusal form names the
    /// class in any store (rule 19). Control: a byte no kind writes reads as none, so
    /// `of_bytes` is not total by accident.
    #[test]
    fn each_unlaid_kind_round_trips_by_its_own_byte_and_name() {
        for (i, u) in Unlaid::ALL.iter().enumerate() {
            assert_eq!(Unlaid::of_bytes(u.byte(), u.detail()), Some(*u), "ORACLE: {u:?} does not read back from its bytes");
            for w in Unlaid::ALL[..i].iter() {
                assert_ne!(w.byte(), u.byte(), "ORACLE: {w:?} and {u:?} share a byte");
                assert_ne!(w.name(), u.name(), "ORACLE: {w:?} and {u:?} share a name");
            }
        }
        assert_eq!(Unlaid::of_bytes(crate::must_ok(u8::try_from(Unlaid::ALL.len()), "unlaid tag count"), [0; Unlaid::DETAIL]), None, "CONTROL: a byte past the kinds read as one");
    }

    /// `NotLaid` carries its cause and its signature part through its detail bytes, every cause
    /// and each part (an input's index too), and its class names both, short and first
    /// (`NotLaid/ProjectionBoundElsewhere/Output`, under 100 characters: blaze-cli
    /// `first_refusal_class`'s cut). Controls (the bytes are canonical): a cause byte past the
    /// causes, a part tag past the parts, an index on the output, and a detail under another
    /// kind each read as none.
    #[test]
    fn a_not_laid_refusal_round_trips_its_cause_and_part() {
        let parts = [SigPart::Whole, SigPart::Input(0), SigPart::Input(7), SigPart::Input(u32::MAX), SigPart::Output, SigPart::Header];
        let mut classes: std::vec::Vec<std::string::String> = std::vec::Vec::new();
        for why in NotLaidWhy::ALL {
            assert_eq!(NotLaidWhy::of_byte(why.byte()), Some(why), "ORACLE: {why:?} does not read back from its byte");
            for part in parts {
                let u = Unlaid::NotLaid { why, part };
                assert_eq!(Unlaid::of_bytes(u.byte(), u.detail()), Some(u), "ORACLE: {u:?} does not read back from its bytes");
                let mut class = std::string::String::new();
                crate::must_ok(u.class(&mut class), "class");
                assert!(class.starts_with("NotLaid/") && class.len() < 100 && !class.contains("] "), "ORACLE: {u:?}'s class {class:?}");
                assert!(class.contains(why.name()) && class.ends_with(part.name()), "ORACLE: {u:?}'s class {class:?} does not name its cause and part");
                classes.push(class);
            }
        }
        // Distinct causes are distinct classes (an input's index is not in the class).
        classes.sort();
        classes.dedup();
        assert_eq!(classes.len(), NotLaidWhy::ALL.len() * 4, "ORACLE: two causes or parts share a class");
        let good = Unlaid::NotLaid { why: NotLaidWhy::ProjectionBoundElsewhere, part: SigPart::Output }.detail();
        let mut bad = good;
        bad[0] = crate::must_ok(u8::try_from(NotLaidWhy::ALL.len()), "reason count");
        assert_eq!(Unlaid::of_bytes(0, bad), None, "CONTROL: a cause byte past the causes read as one");
        let mut bad = good;
        bad[1] = 4;
        assert_eq!(Unlaid::of_bytes(0, bad), None, "CONTROL: a part tag past the parts read as one");
        let mut bad = good;
        bad[2] = 1;
        assert_eq!(Unlaid::of_bytes(0, bad), None, "CONTROL: an index on the output read as one");
        assert_eq!(Unlaid::of_bytes(Unlaid::Counts.byte(), good), None, "CONTROL: a detail under `Counts` read as one");
    }

    /// `struct S<'a>(&'a u8)`: one lifetime; nothing else is nominal here.
    struct Toy;

    impl Arity for Toy {
        fn adt_lifetimes(&self, adt: ItemKey) -> Count {
            if adt == S { Count::Known(1) } else { Count::NotKnown }
        }
        fn opaque_captures(&self, _: ItemKey) -> Count {
            Count::NotKnown
        }
        fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Count {
            Count::NotKnown
        }
        fn trait_lifetimes(&self, _: ItemKey) -> Count {
            Count::NotKnown
        }
    }

    /// The types of `S`'s constructor `fn(&'a u8) -> S<'a>`: `&u8`, `S`, the fn pointer.
    struct Tys {
        tys: PortableTys<'static>,
        r: PTy,
        s: PTy,
        f: PTy,
    }

    fn tys() -> Tys {
        let tys = crate::must_ok(super::super::rows::stable_tys(a()), "a stable table");
        let u = crate::must_ok(tys.intern_shared(PNode::Uint(UintTy::U8)), "intern shared type");
        let r = crate::must_ok(tys.intern_shared(PNode::Ref(Mutbl::Not, u)), "intern shared type");
        let s = crate::must_ok(tys.intern_shared(PNode::Adt(S, List::EMPTY)), "intern shared type");
        let io = crate::must_ok(tys.intern_list_shared(&[r, s]), "intern shared type list");
        let f = crate::must_ok(tys.intern_shared(PNode::FnPtr(io, RUST)), "intern shared type");
        Tys { tys, r, s, f }
    }

    fn lay(t: &Tys, ty: PTy, slots: &[RRegion]) -> RegionCol<Mem> {
        RegionCol::lay(&t.tys.view(), ty, &Toy, slots, a()).unwrap_or_else(|e| panic!("lay: {e}"))
    }

    /// A head with every part: two parameters (`'b` late, `'a: 'static`), the signature, a
    /// written output, two clauses (one with a binder), both outlives forms, a field, an impl
    /// header with its trait reference, a capture count. `out` is the output's slot: the
    /// lifetime-only edit is `Param(0)` against `Param(1)`.
    fn every_part(t: &Tys, out: RRegion) -> FiledRegions {
        let (p0, p1) = (RRegion::Param(0), RRegion::Param(1));
        let mut params = LifetimeParams::new_in(2, a());
        crate::must_ok(params.set_late(1), "set late");
        crate::must_ok(params.add_outlives(p0, RRegion::Static), "add outlives");
        let mut r = HeadRegions::new_in(params, a());
        r.sig = Some(lay(t, t.f, &[p0, out]));
        r.written_output = Some(lay(t, t.s, &[p1]));
        r.clauses.push(ClauseRegions { nth: 0, binders: 1, col: lay(t, t.r, &[RRegion::Late { binder: 0, var: 0 }]) });
        r.clauses.push(ClauseRegions { nth: 2, binders: 0, col: lay(t, t.s, &[RRegion::Static]) });
        r.outlives.push(ROutlives::Type { clause: 0, region: RRegion::Static });
        r.outlives.push(ROutlives::Region { long: p0, short: p1 });
        r.fields.push((0, 0, lay(t, t.r, &[p0])));
        r.impl_header = Some((lay(t, t.s, &[p0]), Some(lay(t, t.r, &[p1]))));
        // Two `type X = U;` values, in name order: `&'a u8` and `S<'static>`.
        r.impl_assoc.push((ASSOC_A, lay(t, t.r, &[p0])));
        r.impl_assoc.push((ASSOC_B, lay(t, t.s, &[RRegion::Static])));
        r.opaque_captures = Some(1);
        FiledRegions::new(r, &Toy, t.tys.view(), a()).unwrap_or_else(|e| panic!("filed: {e}"))
    }

    fn ctor(t: &Tys) -> CtorSig {
        let mut inputs = OwnedVec::with_capacity_in(1, a());
        inputs.push_in(t.r);
        CtorSig { adt: S, generics: 0, inputs, output: t.s }
    }

    fn record(t: &Tys, sig: &CtorSig, regions: Option<&FiledRegions>) -> std::vec::Vec<u8> {
        let head = HeadRef::Ctor { key: CTOR, sig, regions };
        encode(head, t.tys.view(), a()).unwrap_or_else(|e| panic!("encode: {e}")).to_vec()
    }

    /// Rule 26: the record decoded into a FRESH table and written again is the same bytes; read
    /// back into its own table it is the same head; a record of other regions is other bytes.
    #[test]
    fn restore_equals_fresh_in_bytes() {
        let t = tys();
        let sig = ctor(&t);
        let filed = every_part(&t, RRegion::Param(0));
        let bytes = record(&t, &sig, Some(&filed));
        assert_eq!(&bytes[4..8], &VERSION.to_le_bytes());

        let fresh = tys_empty();
        let opened = decode(&bytes, None, &fresh, a()).unwrap_or_else(|e| panic!("open fresh: {e}"));
        let again = encode(opened.as_ref(), fresh.view(), a()).unwrap_or_else(|e| panic!("re-encode: {e}"));
        assert_eq!(&again[..], &bytes[..], "restore differs from fresh in bytes (rule 26)");

        let own = decode(&bytes, None, &t.tys, a()).unwrap_or_else(|e| panic!("open: {e}"));
        let made = HeadRef::Ctor { key: CTOR, sig: &sig, regions: Some(&filed) };
        assert_eq!(same(made, own.as_ref(), t.tys.view()), None);

        // CONTROL: other regions are other bytes and another head.
        let other = every_part(&t, RRegion::Param(1));
        assert_ne!(record(&t, &sig, Some(&other)), bytes, "CONTROL: a record ignores its regions");
        let planted = HeadRef::Ctor { key: CTOR, sig: &sig, regions: Some(&other) };
        assert_eq!(same(made, planted, t.tys.view()), Some("a constructor's regions"), "CONTROL: `same` ignores the regions");
    }

    fn tys_empty() -> PortableTys<'static> {
        crate::must_ok(super::super::rows::stable_tys(a()), "a stable table")
    }

    #[test]
    fn truncated_head_preserves_the_first_failed_field() {
        let t = tys();
        let bytes = record(&t, &ctor(&t), None);
        for (end, field, offset) in [
            (3, "the magic", 0),
            (7, "the version", 4),
            (8, "the head's kind", 8),
            (12, "the term table", 9),
            (13, "the term table", 9),
        ] {
            assert!(matches!(decode(&bytes[..end], None, &tys_empty(), a()),
                Err(E::Short { what, at }) if what == field && at == offset));
        }
        for end in 0..bytes.len() {
            assert!(decode(&bytes[..end], None, &tys_empty(), a()).is_err(), "opened prefix of length {end}");
        }
    }

    /// Every part read back is the part written, through the reader too.
    #[test]
    fn a_head_with_every_part_round_trips() {
        let t = tys();
        let sig = ctor(&t);
        let filed = every_part(&t, RRegion::Param(0));
        let bytes = record(&t, &sig, Some(&filed));
        let Head::Ctor { regions: Some(back), .. } = decode(&bytes, None, &t.tys, a()).unwrap_or_else(|e| panic!("open: {e}")) else {
            panic!("a constructor with its regions")
        };
        assert!(back.regions().same(filed.regions()), "a part changed in the round trip");
        assert!(back.parts.arity == filed.parts.arity);

        let table = RegionTable::new_in(a());
        crate::must_ok(table.file(CTOR, back), "file constructor regions");
        let read = table.reader(a());
        let (p0, p1) = (RRegion::Param(0), RRegion::Param(1));
        let s = crate::must_ok(read.sig(CTOR), "the signature");
        assert_eq!(s.params.count(), 2);
        assert_eq!(s.params.is_late(1), Ok(true));
        assert_eq!(s.params.is_late(0), Ok(false));
        assert_eq!(s.params.outlives(), [(p0, RRegion::Static)]);
        assert_eq!(s.col.as_slice(), [p0, p0]);
        assert_eq!(s.col.child(0), Some(&[p0][..]));
        assert_eq!(s.col.child(1), Some(&[p0][..]));
        assert_eq!(s.written_output.map(|c| c.ty()), Some(t.s));
        let clauses = crate::must_ok(read.clauses(CTOR), "the clauses");
        assert_eq!(clauses.len(), 2);
        assert_eq!((clauses[0].nth, clauses[0].binders), (0, 1));
        assert_eq!(clauses[0].col.as_slice(), [RRegion::Late { binder: 0, var: 0 }]);
        assert_eq!((clauses[1].nth, clauses[1].col.ty()), (2, t.s));
        // Asked again: the same views, kept.
        assert_eq!(crate::must_ok(read.clauses(CTOR), "again").len(), 2);
        assert_eq!(crate::must_ok(read.outlives(CTOR), "outlives"), [ROutlives::Type { clause: 0, region: RRegion::Static }, ROutlives::Region { long: p0, short: p1 }]);
        assert_eq!(crate::must_ok(read.field(CTOR, 0, 0), "the field").as_slice(), [p0]);
        assert_eq!(read.field(CTOR, 0, 1).map(|_| ()), Err(RegionsUnread { item: CTOR, why: UnreadWhy::NoHead }));
        let (self_, trait_) = crate::must_ok(read.impl_header(CTOR), "the impl header");
        assert_eq!((self_.ty(), self_.as_slice()), (t.s, &[p0][..]));
        assert_eq!(trait_.map(|c| c.ty()), Some(t.r));
        let a_ = crate::must_ok(read.impl_assoc(CTOR, ASSOC_A), "the first associated type");
        assert_eq!((a_.ty(), a_.as_slice()), (t.r, &[p0][..]));
        let b_ = crate::must_ok(read.impl_assoc(CTOR, ASSOC_B), "the second associated type");
        assert_eq!((b_.ty(), b_.as_slice()), (t.s, &[RRegion::Static][..]));
        // CONTROL: a name not filed is `NoHead`, never another name's column.
        assert_eq!(read.impl_assoc(CTOR, Name(3)).map(|_| ()), Err(RegionsUnread { item: CTOR, why: UnreadWhy::NoHead }));
        assert_eq!(read.opaque_captures(CTOR), Ok(1));
        assert_eq!(read.lifetime_params(CTOR).map(|p| p.count()), Ok(2));
    }

    /// A column one slot short is refused when the record is opened, naming the part; the
    /// untouched record opens (the control).
    #[test]
    fn a_column_one_slot_short_is_refused_at_open() {
        let t = tys();
        let sig = ctor(&t);
        let p0 = RRegion::Param(0);
        // Only a signature, so the record's tail is known: the signature column's slot count
        // (u32), its two slots (a tag and a u32 each), then the empty parts: written output (1),
        // clauses (4), outlives (4), fields (4), impl header (1), associated types (4),
        // captures (1).
        let mut params = LifetimeParams::new_in(1, a());
        crate::must_ok(params.add_outlives(p0, RRegion::Static), "add outlives");
        let mut r = HeadRegions::new_in(params, a());
        r.sig = Some(lay(&t, t.f, &[p0, p0]));
        let filed = FiledRegions::new(r, &Toy, t.tys.view(), a()).unwrap_or_else(|e| panic!("filed: {e}"));
        let bytes = record(&t, &sig, Some(&filed));
        assert!(decode(&bytes, None, &tys_empty(), a()).is_ok(), "CONTROL: the whole record does not open");

        let tail = 1 + 4 + 4 + 4 + 1 + 4 + 1;
        let slots_end = bytes.len() - tail;
        let one_slot = 1 + 4;
        let count_at = slots_end - 2 * one_slot - 4;
        assert_eq!(&bytes[count_at..count_at + 4], &2u32.to_le_bytes(), "the test's offsets do not find the column's count");
        let mut short = std::vec::Vec::new();
        short.extend_from_slice(&bytes[..count_at]);
        short.extend_from_slice(&1u32.to_le_bytes());
        short.extend_from_slice(&bytes[count_at + 4..slots_end - one_slot]);
        short.extend_from_slice(&bytes[slots_end..]);
        match decode(&short, None, &tys_empty(), a()) {
            Err(HeadRecordError::Regions { what, error }) if matches!(*error, RegionError::Length { want: 2, got: 1, .. }) => assert_eq!(what, "a head's signature column"),
            Err(e) => panic!("a short column refused for another reason: {e}"),
            Ok(_) => panic!("a column one slot short was opened"),
        }
        // A `Param` past the head's one lifetime is refused at open too.
        let mut past = bytes.clone();
        let last_param = slots_end - 4;
        past[last_param..slots_end].copy_from_slice(&1u32.to_le_bytes());
        assert!(
            matches!(decode(&past, None, &tys_empty(), a()), Err(HeadRecordError::Regions { error, .. }) if matches!(*error, RegionError::LifetimePast { index: 1, count: 1 })),
            "a `Param` past the head's count was opened"
        );
    }

    /// A lifetime-only edit (the output's `Param(0)` to `Param(1)`) moves the regions digest and
    /// not the erased one; an erased edit (another output type) moves both (the control).
    #[test]
    fn a_lifetime_only_edit_moves_only_the_regions_digest() {
        let t = tys();
        let sig = ctor(&t);
        let x = every_part(&t, RRegion::Param(0));
        let y = every_part(&t, RRegion::Param(1));
        let hx = HeadRef::Ctor { key: CTOR, sig: &sig, regions: Some(&x) };
        let hy = HeadRef::Ctor { key: CTOR, sig: &sig, regions: Some(&y) };
        let erased = |h| reader_digest(h, t.tys.view(), a()).unwrap_or_else(|e| panic!("erased: {e}"));
        let regions = |h| regions_digest(h, t.tys.view(), a()).unwrap_or_else(|e| panic!("regions: {e}"));
        assert_eq!(erased(hx), erased(hy), "a lifetime-only edit moved the erased digest");
        assert_ne!(regions(hx), regions(hy), "a lifetime-only edit did not move the regions digest");
        assert_eq!(regions(hx), regions(hx), "one head, two digests");

        // CONTROL: an erased edit, `fn(&u8) -> &u8` in place of `fn(&u8) -> S`, moves both.
        let io = crate::must_ok(t.tys.intern_list_shared(&[t.r, t.r]), "intern shared type list");
        let f2 = crate::must_ok(t.tys.intern_shared(PNode::FnPtr(io, RUST)), "intern shared type");
        let mut sig2_inputs = OwnedVec::with_capacity_in(1, a());
        sig2_inputs.push_in(t.r);
        let sig2 = CtorSig { adt: S, generics: 0, inputs: sig2_inputs, output: t.r };
        let mut r2 = HeadRegions::new_in(LifetimeParams::new_in(2, a()), a());
        r2.sig = Some(lay(&t, f2, &[RRegion::Param(0), RRegion::Param(0)]));
        let z = FiledRegions::new(r2, &Toy, t.tys.view(), a()).unwrap_or_else(|e| panic!("filed: {e}"));
        let hz = HeadRef::Ctor { key: CTOR, sig: &sig2, regions: Some(&z) };
        assert_ne!(erased(hx), erased(hz), "CONTROL: an erased edit did not move the erased digest");
        assert_ne!(regions(hx), regions(hz), "CONTROL: an erased edit did not move the regions digest");
    }

    /// An old form is the reader's `RecordForm`, a refused head its `HeadRefused`, no head its
    /// `NoHead`: each naming the item.
    #[test]
    fn the_reader_names_why_regions_are_not_read() {
        let t = tys();
        let sig = ctor(&t);
        let filed = every_part(&t, RRegion::Param(0));
        let mut old = record(&t, &sig, Some(&filed));
        old[4..8].copy_from_slice(&(VERSION - 1).to_le_bytes());
        let e = match decode(&old, None, &tys_empty(), a()) {
            Err(e) => e,
            Ok(_) => panic!("a record of the last form was opened"),
        };
        assert_eq!(form_of(&e), Some(VERSION - 1));
        let table = RegionTable::new_in(a());
        crate::must_ok(table.file_form(CTOR, VERSION - 1), "file form");
        crate::must_ok(table.file_refused(ItemKey(0xbad)), "file refused");
        let read = table.reader(a());
        assert_eq!(read.sig(CTOR).map(|_| ()), Err(RegionsUnread { item: CTOR, why: UnreadWhy::RecordForm { found: VERSION - 1 } }));
        assert_eq!(read.clauses(ItemKey(0xbad)).map(|_| ()), Err(RegionsUnread { item: ItemKey(0xbad), why: UnreadWhy::HeadRefused }));
        assert_eq!(read.lifetime_params(ItemKey(0x404)).map(|_| ()), Err(RegionsUnread { item: ItemKey(0x404), why: UnreadWhy::NoHead }));
        // CONTROL: rebuilt and filed, the same item reads.
        crate::must_ok(table.file(CTOR, filed), "file constructor regions");
        assert!(table.reader(a()).sig(CTOR).is_ok(), "CONTROL: a rebuilt head's regions do not read");
    }

    /// A signature column over another type than the head's inputs and output is refused at
    /// encode, by name.
    #[test]
    fn a_column_over_another_type_is_refused() {
        let t = tys();
        let sig = ctor(&t);
        let mut r = HeadRegions::new_in(LifetimeParams::new_in(1, a()), a());
        r.sig = Some(lay(&t, t.s, &[RRegion::Param(0)]));
        let filed = FiledRegions::new(r, &Toy, t.tys.view(), a()).unwrap_or_else(|e| panic!("filed: {e}"));
        let head = HeadRef::Ctor { key: CTOR, sig: &sig, regions: Some(&filed) };
        assert!(matches!(encode(head, t.tys.view(), a()), Err(HeadRecordError::Shape { .. })), "a signature column over `S` was written");
    }

    /// An impl's associated type columns out of name order (or one name twice) are refused
    /// when filed, by name: the reader's one search and the bytes' one order rest on it. A
    /// `Param` past the impl's count in one is refused too. CONTROL: the same columns in name
    /// order are filed.
    #[test]
    fn associated_type_columns_are_in_strict_name_order() {
        let t = tys();
        let p0 = RRegion::Param(0);
        let filed = |names: [Name; 2], count: u32| {
            let mut r = HeadRegions::new_in(LifetimeParams::new_in(count, a()), a());
            r.impl_assoc.push((names[0], lay(&t, t.r, &[p0])));
            r.impl_assoc.push((names[1], lay(&t, t.s, &[RRegion::Static])));
            FiledRegions::new(r, &Toy, t.tys.view(), a()).map(|_| ())
        };
        assert!(
            matches!(filed([ASSOC_B, ASSOC_A], 1), Err(HeadRecordError::Shape { what: "an impl's associated type columns are not in strict name order" })),
            "associated type columns out of name order were filed"
        );
        assert!(matches!(filed([ASSOC_A, ASSOC_A], 1), Err(HeadRecordError::Shape { .. })), "one associated type name filed twice");
        assert!(
            matches!(filed([ASSOC_A, ASSOC_B], 0), Err(HeadRecordError::Regions { what: "an impl's associated type column", error }) if matches!(*error, RegionError::LifetimePast { index: 0, count: 0 })),
            "an associated type column naming a `Param` past the impl's count was filed"
        );
        let control = filed([ASSOC_A, ASSOC_B], 1);
        assert!(control.is_ok(), "CONTROL: columns in name order were refused: {:?}", control.err().map(|e| std::format!("{e}")));
    }

    /// The previous layout lacks the variant's `#[non_exhaustive]` flag.
    #[test]
    fn previous_head_layouts_are_rejected() {
        let t = tys();
        let sig = ctor(&t);
        let filed = every_part(&t, RRegion::Param(0));
        let mut old = record(&t, &sig, Some(&filed));
        for version in [VERSION - 1, 62, 61, 50, 49, 34] {
            old[4..8].copy_from_slice(&version.to_le_bytes());
            let err = crate::must_err(decode(&old, None, &tys_empty(), a()).map(|_| ()), "old version must be rejected");
            assert_eq!(form_of(&err), Some(version));
        }
    }

    fn unit_variants() -> [tc::Variant; 2] {
        let cold = tc::Variant {
            key: ItemKey(71),
            name: Name::of("Slow"),
            ctor: tc::CtorKind::Unit,
            is_cold: true,
            fields: List { start: 0, len: 0 },
        };
        // Distinct keys can share their low bits.
        let hot = tc::Variant { key: ItemKey(71 + 2048), name: Name::of("Fast"), is_cold: false, ..cold };
        [cold, hot]
    }

    #[test]
    fn adt_records_reject_invalid_variant_keys_and_spans() {
        let key = LibKey(ContentId([0x33; 32]));
        let [cold, hot] = unit_variants();
        let mut variants = OwnedVec::new_in(a());
        variants.extend_from_slice_in(&[cold, hot]);
        let mut variant_non_exhaustive = OwnedVec::new_in(a());
        variant_non_exhaustive.extend_from_slice_in(&[false, true]);
        let mut discrs = OwnedVec::new_in(a());
        discrs.extend_from_slice_in(&[0, 1]);
        let mut row = AdtRow {
            declared_variance: OwnedVec::new_in(a()),
            kind: tc::AdtKind::Enum, generics: 0, marks: CoherenceMarks::default(),
            always_sized: true, lifetimes: 0,
            field_regions: super::super::borrows::FieldRegions::new(
                Covariant::new(CapVec::new(), a()), Covariant::new(CapVec::new(), a()), a(),
            ),
            variants, variant_non_exhaustive, fields: OwnedVec::new_in(a()),
            field_index: AdtRow::index_fields(&[], a()), field_vis: OwnedVec::new_in(a()),
            repr: ReprAttrs::RUST, valid: blaze_build::layout::ValidRange::default(), discrs,
            args: false, capability: false, handle: false, sans_io: false, coarse_key: false,
            pod: false, zeroable: false, immovable: false, reflect: false, soa: false,
            non_exhaustive: false, linear: super::super::heads::LinearMarks::default(),
        };
        let tys = tys_empty();
        let write = |row: &AdtRow| encode(HeadRef::Adt {
            key, row, defaults: &[], const_params: &[], field_defaults: &[],
            preds: None, life: None, fieldless: Some(2), regions: None,
        }, tys.view(), a());
        let mut bytes = crate::must_ok(write(&row), "write");
        assert!(decode(&bytes, None, &tys_empty(), a()).is_ok());
        {
            use blaze_zir::TypeParamVariance::{Contravariant, Covariant as Out, Inferred, Invariant};
            let annotations = [Inferred, Out, Contravariant, Invariant];
            row.declared_variance.extend_from_slice_in(&annotations);
            assert!(matches!(write(&row), Err(E::Shape { .. })));
            row.generics = 4;
            let encoded = crate::must_ok(write(&row), "encode explicit variance");
            let decoded = crate::must_ok(decode(&encoded, None, &tys_empty(), a()), "decode explicit variance");
            assert!(matches!(decoded, Head::Adt { row, .. } if row.declared_variance.as_slice() == annotations));
            row.declared_variance.clear();
            row.generics = 0;
        }
        let at = crate::must_some(bytes.windows(16).position(|k| k == hot.key.0.to_le_bytes()), "offset of hot variant key");
        let rejected = |row: &AdtRow| {
            assert!(matches!(write(row), Err(E::Shape { .. })));
            let mut out = RecordBytes::new_in(a());
            let input = AdtHeadInput {
                kind: row.kind, generics: row.generics, repr: row.repr, valid: row.valid,
                variants: &row.variants, variant_non_exhaustive: &row.variant_non_exhaustive,
                fields: &row.fields, discrs: &row.discrs, tys: tys.view(),
            };
            assert!(matches!(encode_adt_head_input(&mut out, checker_of(key), &input), Err(E::Shape { .. })));
            assert!(out.is_empty());
        };
        for invalid in [cold.key, checker_of(key), ItemKey(0)] {
            row.variants[1].key = invalid;
            rejected(&row);
            bytes[at..at + 16].copy_from_slice(&invalid.0.to_le_bytes());
            assert!(matches!(decode(&bytes, None, &tys_empty(), a()), Err(E::Shape { .. })));
        }
        row.variants[1] = hot;
        for (start, len) in [(0, 1), (1, 0), (u32::MAX, 1)] {
            row.variants[1].fields = List { start, len };
            rejected(&row);
        }
    }

    #[test]
    fn extended_adt_preserves_and_validates_variant_markers() {
        let [cold, hot] = unit_variants();
        let mut bytes = RecordBytes::new_in(a());
        crate::must_ok(encode_adt_head_input(&mut bytes, S, &AdtHeadInput {
            kind: tc::AdtKind::Enum,
            generics: 0,
            repr: ReprAttrs::RUST,
            valid: blaze_build::layout::ValidRange::default(),
            variants: &[cold, hot],
            variant_non_exhaustive: &[false, true],
            fields: &[],
            discrs: &[0, 1],
            tys: tys_empty().view(),
        }), "encode adt head input");
        let (view, rest) = crate::must_ok(decode_adt_head_view(&bytes, S), "decode adt head view");
        assert!(rest.is_empty());
        assert_eq!(view.variant_at(0), Some(cold));
        assert_eq!(view.variant_at(1), Some(hot));
        assert_eq!(view.variant_non_exhaustive(0), Some(false));
        assert_eq!(view.variant_non_exhaustive(1), Some(true));
        assert_eq!(view.variant_non_exhaustive(2), None);
        for offset in [3, 5, 7, 16, 31, 32, 47] {
            bytes[offset] = 1;
            assert!(matches!(decode_adt_head_view(&bytes, S), Err(E::Shape { .. })));
            bytes[offset] = 0;
        }
        for (start, len) in [(0u32, 1u32), (1, 0), (u32::MAX, 1)] {
            bytes[68 + 28..68 + 32].copy_from_slice(&start.to_le_bytes());
            bytes[68 + 32..68 + 36].copy_from_slice(&len.to_le_bytes());
            assert!(matches!(decode_adt_head_view(&bytes, S), Err(E::Shape { .. })));
        }
        bytes[68 + 28..68 + 36].fill(0);
        for offset in [68 + 25, 68 + 26] {
            let saved = bytes[offset];
            bytes[offset] = 2;
            assert!(matches!(decode_adt_head_view(&bytes, S), Err(HeadRecordError::Byte { byte: 2, .. })));
            bytes[offset] = saved;
        }
        let second = 68 + 36;
        for invalid in [cold.key, S, ItemKey(0)] {
            bytes[second..second + 16].copy_from_slice(&invalid.0.to_le_bytes());
            assert!(matches!(decode_adt_head_view(&bytes, S), Err(E::Shape { .. })));
        }
    }

    #[test]
    fn extended_adt_checks_full_keys_beyond_inline_scratch() {
        let [cold, _hot] = unit_variants();
        let mut variants = [cold; 64];
        for (i, variant) in (0u128..).zip(variants.iter_mut()) {
            variant.key = ItemKey(cold.key.0 + (i << 112));
        }
        let mut bytes = RecordBytes::new_in(a());
        crate::must_ok(encode_adt_head_input(&mut bytes, S, &AdtHeadInput {
            kind: tc::AdtKind::Enum, generics: 0, repr: ReprAttrs::RUST,
            valid: blaze_build::layout::ValidRange::default(),
            variants: &variants, variant_non_exhaustive: &[false; 64],
            fields: &[], discrs: &[], tys: tys_empty().view(),
        }), "encode adt head input");
        let (view, _) = crate::must_ok(decode_adt_head_view(&bytes, S), "decode adt head view");
        assert_eq!(view.variant_at(63), Some(variants[63]));
        bytes[0] = 2;
        bytes[68 + 24] = 1;
        assert!(matches!(decode_adt_head_view(&bytes, S), Err(E::Shape { .. })));
        bytes[0] = 1;
        bytes[68 + 24] = 2;
        let last = 68 + 63 * 36;
        bytes[last..last + 16].copy_from_slice(&cold.key.0.to_le_bytes());
        assert!(matches!(decode_adt_head_view(&bytes, S), Err(E::Shape { .. })));
    }

    #[test]
    fn extended_adt_rejects_out_of_range_repr_facts() {
        let mut bytes = RecordBytes::new_in(a());
        crate::must_ok(encode_adt_head_input(&mut bytes, S, &AdtHeadInput {
            kind: tc::AdtKind::Struct,
            generics: 0,
            repr: ReprAttrs { align: Some(29), wire_version: Some(1), ..ReprAttrs::RUST },
            valid: blaze_build::layout::ValidRange::default(),
            variants: &[],
            variant_non_exhaustive: &[],
            fields: &[],
            discrs: &[],
            tys: tys_empty().view(),
        }), "encode adt head input");
        let (view, _) = crate::must_ok(decode_adt_head_view(&bytes, S), "decode adt head view");
        assert_eq!(view.repr.align, Some(29));
        assert_eq!(view.repr.wire_version, Some(1));
        bytes[7] = 30;
        assert!(matches!(decode_adt_head_view(&bytes, S), Err(E::Shape { .. })));
        bytes[7] = 29;
        bytes[14] = 0;
        assert!(matches!(decode_adt_head_view(&bytes, S), Err(E::Shape { .. })));
    }

    #[test]
    fn pointer_alias_bounds_round_trip_and_change_the_reader_digest() {
        use blaze_effects::EffectSet;
        let t = tys();
        let [unbound, pure, diverging] = [None, Some(EffectSet::PURE), Some(EffectSet::DIVERGE)].map(|bound| {
            let head = HeadRef::Alias {
                key: LibKey(ContentId([0x34; 32])),
                generics: 0,
                ty: t.f,
                defaults: &[],
                const_params: &[],
                slots: None,
                bound,
            };
            let bytes = crate::must_ok(encode(head, t.tys.view(), a()), "encode pointer alias");
            let back = crate::must_ok(decode(&bytes, None, &t.tys, a()), "decode pointer alias");
            assert_eq!(same(head, back.as_ref(), t.tys.view()), None);
            crate::must_ok(reader_digest(head, t.tys.view(), a()), "digest pointer alias")
        });
        assert_ne!(unbound, pure);
        assert_ne!(unbound, diverging);
        assert_ne!(pure, diverging);
        let param = crate::must_ok(t.tys.intern_shared(PNode::Param(0)), "intern alias parameter");
        let head = HeadRef::Alias {
            key: LibKey(ContentId([0x35; 32])),
            generics: 1,
            ty: param,
            defaults: &[Some(t.f)],
            const_params: &[],
            slots: None,
            bound: Some(EffectSet::PURE),
        };
        let bytes = crate::must_ok(encode(head, t.tys.view(), a()), "encode default pointer bound");
        let back = crate::must_ok(decode(&bytes, None, &t.tys, a()), "decode default pointer bound");
        assert_eq!(same(head, back.as_ref(), t.tys.view()), None);
    }

    #[test]
    fn pointer_defaults_fit_the_defining_target() {
        use blaze_ty::{PtrBytes, TargetLayout};

        let narrow = TargetLayout::new(PtrBytes::B4);
        let wide = TargetLayout::new(PtrBytes::B8);
        let t = tys();
        for node in [PNode::Uint(UintTy::Usize), PNode::Int(tc::IntTy::Isize)] {
            let input = crate::must_ok(t.tys.intern_shared(node), "pointer integer");
            let scalar = crate::must_ok(super::DefaultScalarType::new(t.tys.view(), input), "pointer default");
            assert!(scalar.fits(u128::from(u32::MAX), narrow));
            assert!(!scalar.fits(0x1_0000_0000, narrow));
            assert!(scalar.fits(0x1_0000_0000, wide));
            assert!(!scalar.fits(1u128 << 64, wide));
        }
    }

    /// Extended `BZHV` head records expose `FnHead::{authority, linear_type_params, consumes_params,
    /// fn_ptr_effects, effect_type_params}` through their embedded `BZHD` payload.
    #[test]
    fn bzhv_extended_head_exposes_fn_effects_and_param_marks() {
        use blaze_air::const_eval_seam::ConstUsingCaps;

        let t = tys();
        let mut effect_type_params = OwnedVec::new_in(a());
        effect_type_params.push_in((1u32, blaze_effects::ItemRow::Declared(blaze_effects::Declared::Bound(blaze_effects::EffectSet::PURE))));
        let text = "unsafe(bounds) fn demo<#[blaze::linear] T, #[blaze::pure] F>(#[blaze::consumes] _x: T, _f: F, a: fn[&](&u8) -> S / {}, b: fn[move](&u8) -> S / {diverge, ..e}, timeout: u32 = 5000) using fs: S {}";
        let timeout = crate::must_ok(t.tys.intern_shared(PNode::Uint(UintTy::U32)), "timeout type");
        let fn_key = ItemKey(0xfeed_face);
        let lib_key = LibKey(ContentId([0x33; 32]));
        let head = FnHead {
            lib: lib_key,
            text,
            text_prefix: None,
            text_inline: true,
            container: None,
            parent: 0,
            own: 2,
            declared: 2,
            self_param: false,
            header: FnPtrHeader { safety: Safety::Unsafe, ..RUST },
            c_variadic: false,
            qualifiers: crate::must_some(super::super::heads::FnQualifiers::from_bits(0), "empty function qualifiers"),
            const_unstable: None,
            allow_const_fn_unstable: OwnedVec::new_in(a()),
            cost: tc::CostContract::NONE,
            authority: super::FnAuthority::from_head(
                blaze_effects::ItemRow::Declared(blaze_effects::Declared::Bound(blaze_effects::EffectSet::NET)),
                Some(blaze_effects::EffectSet::DIVERGE),
                super::UsingParams::from_slice_in(&[
                    tc::UsingParam { name: Name::of("fs"), mutbl: tc::Mutbl::Not, param_index: 5 },
                ], a()),
                false,
            ),
            linear_type_params: 0b01,
            consumes_params: 0b01,
            param_views: OwnedVec::new_in(a()),
            fn_ptr_effects: OwnedVec::from_slice_in(&[
                (2, blaze_effects::EffectSet::PURE),
                (3, blaze_effects::EffectSet::DIVERGE),
            ], a()),
            effect_type_params,
            legacy_const_generics: OwnedVec::new_in(a()),
            inputs: OwnedVec::from_slice_in(&[t.r, t.s, t.f, t.f, timeout, t.s], a()),
            input_names: OwnedVec::from_slice_in(&[
                Some(Name::of("_x")), Some(Name::of("_f")), Some(Name::of("a")), Some(Name::of("b")),
                Some(Name::of("timeout")), Some(Name::of("fs")),
            ], a()),
            positional_opt_out: OwnedVec::from_slice_in(&[true, true, false, false, false, false], a()),
            param_defaults: OwnedVec::from_slice_in(&[false, false, false, false, true, false], a()),
            default_scalars: OwnedVec::from_slice_in(&[None, None, None, None, Some(5000), None], a()),
            param_callables: OwnedVec::from_slice_in(&[
                None, None,
                Some((blaze_ty::CallableCapture::Ref, blaze_ty::effect_ty::EffectRowSet::PURE)),
                Some((blaze_ty::CallableCapture::Move, blaze_ty::effect_ty::EffectRowSet::poly(
                    blaze_effects::EffectSet::DIVERGE, blaze_ty::effect_ty::EffectVar(2),
                ))),
                None, None,
            ], a()),
            unsafe_hazards: Some(blaze_zir::UnsafeHazards::Scoped(
                blaze_zir::UnsafeHazardSet::singleton(blaze_zir::UnsafeHazard::Bounds),
            )),
            output: t.s,
            return_regions: OwnedVec::new_in(a()),
            param_regions: OwnedVec::new_in(a()),
            has_body: true,
            module: lib_key,
            params: OwnedVec::new_in(a()),
            consts: OwnedVec::new_in(a()),
            bounds: OwnedVec::new_in(a()),
            self_: SelfTy::None,
            self_assoc: OwnedVec::new_in(a()),
        };
        let href = HeadRef::Fn { key: fn_key, head: &head, preds: None, static_: None, regions: None, misses: &[] };
        let bzhd = encode(href, t.tys.view(), a()).unwrap_or_else(|e| panic!("encode fn head: {e}"));
        let mut facts = FnRowFacts::from_fn_head(&head, false, false);
        let input = ExtendedHeadInput {
            key: fn_key,
            kind: HeadViewKind::Fn,
            origin: DefOrigin::Item(lib_key),
            fn_facts: Some(facts),
            export_symbol: None,
            link_symbol: None,
            object_trait: None,
            adt: None,
            raw_bzhd: bzhd.as_slice(),
        };
        let ext = crate::must_ok(encode_extended_head(&input, a()), "encode BZHV");
        let view = HeadView::open_extended(ext.as_slice()).unwrap_or_else(|e| panic!("open BZHV: {e}"));
        let decoded = decode(view.raw_bzhd(), Some(text), &tys_empty(), a()).unwrap_or_else(|e| panic!("decode raw_bzhd: {e}"));
        let Head::Fn { head: back, .. } = &decoded else {
            panic!("expected Head::Fn");
        };
        let caps = crate::must_some(view.fn_facts(), "extended function facts").fn_using_caps();
        assert_eq!(caps, ConstUsingCaps::FS.union(ConstUsingCaps::NET));
        assert_eq!(back.front_function().fn_using_caps(), caps);
        let inherited = super::FnAuthority::inherit_from(&back.authority);
        assert_eq!(inherited.using_params(), head.authority.using_params());
        assert_eq!(inherited.using_caps(), caps);
        assert_eq!(inherited.effects(), head.authority.effects());
        assert_eq!(inherited.open_effect_base(), head.authority.open_effect_base());
        assert_eq!(back.positional_opt_out.as_slice(), head.positional_opt_out.as_slice());
        assert_eq!(back.param_callables.as_slice(), head.param_callables.as_slice());
        assert_eq!(back.param_defaults.as_slice(), head.param_defaults.as_slice());
        assert_eq!(back.default_scalars.as_slice(), head.default_scalars.as_slice());
        assert!(matches!(back.param_default(4), Some(blaze_build::ParamDefault::Scalar(5000))));
        assert_eq!(back.unsafe_hazards, head.unsafe_hazards);
        assert_eq!(back.authority.effects(), head.authority.effects());
        assert_eq!(back.authority.open_effect_base(), head.authority.open_effect_base());
        assert_eq!(back.linear_type_params, 0b01);
        assert_eq!(back.consumes_params, 0b01);
        assert_eq!(back.fn_ptr_effects.as_slice(), head.fn_ptr_effects.as_slice());
        assert_eq!(back.effect_type_params.as_slice(), head.effect_type_params.as_slice());

        // Six positional flags, a default column with one u128 payload, then
        // the callable column (two contracts, one row variable) and scoped grant.
        let signature = [head.header.bits(), 6, 0, 0, 0];
        let header = crate::must_some(bzhd.windows(signature.len()).position(|w| w == signature), "fn header");
        let contracts = [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2];
        let at = crate::must_some(bzhd.windows(contracts.len()).position(|w| w == contracts), "fn contracts");
        let [_, fs] = blaze_effects::EffectSet::FS.bits().to_le_bytes();
        for fn_facts in [Some(facts), None] {
            let valid = ExtendedHeadInput { fn_facts, ..input };
            for (offset, bad) in [
                (header, RUST.bits()),
                (at + 55, 0), // empty scoped hazards
                (at + 6, 2),  // invalid default flag
                (at + 33, 4), // unknown capture
                (at + 35, fs), // capability in the pure callable
            ] {
                let mut envelope = crate::must_ok(encode_extended_head(&valid, a()), "encode valid envelope");
                let start = envelope.len() - bzhd.len();
                *crate::must_some(envelope.get_mut(start + offset), "embedded field") = bad;
                let raw_bzhd = crate::must_some(envelope.get(start..), "corrupt payload");
                let corrupt = ExtendedHeadInput { raw_bzhd, ..valid };
                assert!(decode(raw_bzhd, Some(text), &t.tys, a()).is_err());
                assert!(encode_extended_head(&corrupt, a()).is_err());
                assert!(HeadView::open(&envelope).is_err());
            }
        }

        // Keeping the using parameter alone would erase the legacy network requirement.
        facts.using_caps = ConstUsingCaps::FS.bits();
        let forged = ExtendedHeadInput { fn_facts: Some(facts), ..input };
        assert!(matches!(encode_extended_head(&forged, a()), Err(E::Shape { .. })));

        let bare = ExtendedHeadInput { fn_facts: None, ..input };
        let mut bytes = crate::must_ok(encode_extended_head(&bare, a()), "encode BZHV without summary");
        let start = bytes.len() - bzhd.len();
        let version = crate::must_some(bytes.get_mut(start + 4..start + 8), "embedded version");
        version.copy_from_slice(&(super::VERSION - 1).to_le_bytes());
        assert!(matches!(HeadView::open(&bytes), Err(E::Version { format: "BZHD", expected: super::VERSION, .. })));
        let version = crate::must_some(bytes.get_mut(4..8), "envelope version");
        version.copy_from_slice(&(super::EXTENDED_HEAD_VERSION - 1).to_le_bytes());
        assert!(matches!(HeadView::open(&bytes), Err(E::Version { format: "BZHV", expected: super::EXTENDED_HEAD_VERSION, .. })));
    }

    /// Single-pass [`encode_with_digests_into`] reusing one [`EncodeScratch`] produces bytes,
    /// reader digest, and regions digest identical to the separate encoders.
    #[test]
    fn encode_with_digests_into_matches_separate_encode_and_digests() {
        let t = tys();
        let sig = ctor(&t);
        let r0 = every_part(&t, RRegion::Param(0));
        let r1 = every_part(&t, RRegion::Param(1));
        let cases = [
            HeadRef::Ctor { key: CTOR, sig: &sig, regions: None },
            HeadRef::Ctor { key: CTOR, sig: &sig, regions: Some(&r0) },
            HeadRef::Ctor { key: CTOR, sig: &sig, regions: Some(&r1) },
        ];
        let mut scratch = EncodeScratch::new_in(a());
        let mut payload: RecordBytes<'_> = RecordBytes::new_in(a());
        for head in cases {
            let start = payload.len();
            let (erased, regions) = encode_with_digests_into(head, t.tys.view(), &missing_origin, &mut scratch, &mut payload)
                .unwrap_or_else(|e| panic!("encode_with_digests_into: {e}"));
            let want_bytes = encode(head, t.tys.view(), a()).unwrap_or_else(|e| panic!("encode: {e}"));
            let want_erased = reader_digest(head, t.tys.view(), a()).unwrap_or_else(|e| panic!("reader_digest: {e}"));
            let want_regions = regions_digest(head, t.tys.view(), a()).unwrap_or_else(|e| panic!("regions_digest: {e}"));
            assert_eq!(&payload[start..], &want_bytes[..], "payload bytes differ");
            assert_eq!(erased, want_erased, "erased reader digest differs");
            assert_eq!(regions, want_regions, "regions digest differs");
        }
    }

    /// Changing `TraitHead::self_outlives_params` (`trait T<'a, 'b>: 'a` -> `: 'b`) or
    /// `HeadRef::Trait::super_lifetimes` (`trait Sub<'a, 'b>: Sup<'a>` -> `Sup<'b>`) leaves
    /// `reader_digest` (`Parts::Erased`) unchanged while moving `regions_digest`, and matches
    /// single-pass `encode_with_digests_into` + `decode` round-trip.
    #[test]
    fn trait_self_outlives_and_super_lifetimes_move_only_regions_digest() {
        let t = tys();
        let make_head = |param: u32| {
            let mut self_outlives_params = OwnedVec::new_in(a());
            self_outlives_params.push_in(param);
            TraitHead {
                generics: 1,
                all_self_defaults: true,
                capability: true,
                marks: CoherenceMarks::default(),
                defaults: OwnedVec::new_in(a()),
                assoc: OwnedVec::new_in(a()),
                fns: OwnedVec::new_in(a()),
                flags: tc::TraitFlags(tc::TraitFlags::LIFETIME_PARAMS),
                linear_type_params: 0,
                effect_type_params: OwnedVec::new_in(a()),
                members: OwnedVec::new_in(a()),
                self_outlives_params,
            }
        };
        let make_sl = |param: u32| {
            let mut edges = OwnedVec::new_in(a());
            edges.push_in((LibKey(ContentId([0x22; 32])), 0, 1));
            let mut args = OwnedVec::new_in(a());
            args.push_in(SuperLifetime::Param(param));
            SuperLifetimes { edges, args, alias_outlives: OwnedVec::new_in(a()) }
        };
        let key = LibKey(ContentId([0x11; 32]));
        let h0 = make_head(0);
        let h1 = make_head(1);
        let sl0 = make_sl(0);
        let sl1 = make_sl(1);
        fn ref_of<'h>(key: LibKey, head: &'h TraitHead, sl: &'h SuperLifetimes) -> HeadRef<'h, 'static> {
            HeadRef::Trait {
                key,
                head,
                extra: None,
                supers: &[],
                super_lifetimes: Some(sl),
                const_params: &[],
                preds: None,
                assoc_side: AssocSides::Rows(&[]),
                life: None,
                regions: None,
            }
        }
        let a_ref = ref_of(key, &h0, &sl0);
        let b_self = ref_of(key, &h1, &sl0);
        let b_super = ref_of(key, &h0, &sl1);
        let erased = |h| reader_digest(h, t.tys.view(), a()).unwrap_or_else(|e| panic!("erased: {e}"));
        let regions = |h| regions_digest(h, t.tys.view(), a()).unwrap_or_else(|e| panic!("regions: {e}"));

        assert_eq!(erased(a_ref), erased(b_self), "`Self: 'a` -> `Self: 'b` must not move erased digest");
        assert_ne!(regions(a_ref), regions(b_self), "`Self: 'a` -> `Self: 'b` must move regions digest");
        assert_eq!(erased(a_ref), erased(b_super), "supertrait lifetime edit must not move erased digest");
        assert_ne!(regions(a_ref), regions(b_super), "supertrait lifetime edit must move regions digest");

        let mut scratch = EncodeScratch::new_in(a());
        let mut payload: RecordBytes<'_> = RecordBytes::new_in(a());
        for hr in [a_ref, b_self, b_super] {
            let start = payload.len();
            let (e1, r1) = encode_with_digests_into(hr, t.tys.view(), &missing_origin, &mut scratch, &mut payload)
                .unwrap_or_else(|e| panic!("encode_with_digests_into: {e}"));
            assert_eq!(e1, erased(hr), "single-pass erased digest must match reader_digest");
            assert_eq!(r1, regions(hr), "single-pass regions digest must match regions_digest");
            let decoded = decode(&payload[start..], None, &tys_empty(), a()).unwrap_or_else(|e| panic!("decode: {e}"));
            assert_eq!(same(hr, decoded.as_ref(), t.tys.view()), None, "round-trip trait head must match");
        }
    }

    /// Parameter names and region annotations survive record replay. The name affects
    /// callers, but moving it by adding whitespace does not.
    #[test]
    fn fn_head_multi_region_return_and_param_round_trip() {
        let t = tys();
        let text = "unsafe fn pair(p: (u32 in r1, u32 in r2)) -> (u32 in r1, u32 in r2) { p }";
        let fn_key = ItemKey(0x6606_6606);
        let lib_key = LibKey(ContentId([0x66; 32]));
        let r1 = Name(0x1111);
        let r2 = Name(0x2222);
        let mut return_regions = OwnedVec::new_in(a());
        return_regions.push_in(r1);
        return_regions.push_in(r2);
        let mut param_regions = OwnedVec::new_in(a());
        param_regions.push_in((0u32, r1));
        param_regions.push_in((0u32, r2));
        let mut head = FnHead {
            lib: lib_key,
            text,
            text_prefix: None,
            text_inline: true,
            container: None,
            parent: 0,
            own: 0,
            declared: 0,
            self_param: false,
            header: FnPtrHeader { safety: Safety::Unsafe, ..RUST },
            c_variadic: false,
            qualifiers: crate::must_some(super::super::heads::FnQualifiers::from_bits(0), "empty function qualifiers"),
            const_unstable: None,
            allow_const_fn_unstable: OwnedVec::new_in(a()),
            cost: tc::CostContract::NONE,
            authority: super::FnAuthority::from_head(blaze_effects::ItemRow::Unmarked, None, super::UsingParams::new_in(a()), false),
            linear_type_params: 0,
            consumes_params: 0,
            param_views: OwnedVec::new_in(a()),
            fn_ptr_effects: OwnedVec::new_in(a()),
            effect_type_params: OwnedVec::new_in(a()),
            legacy_const_generics: OwnedVec::new_in(a()),
            inputs: OwnedVec::from_slice_in(&[t.r], a()),
            input_names: OwnedVec::from_slice_in(&[Some(Name::of("p"))], a()),
            positional_opt_out: OwnedVec::from_slice_in(&[false], a()),
            param_defaults: OwnedVec::new_in(a()),
            default_scalars: OwnedVec::new_in(a()),
            param_callables: OwnedVec::new_in(a()),
            unsafe_hazards: None,
            output: t.s,
            return_regions,
            param_regions,
            has_body: true,
            module: lib_key,
            params: OwnedVec::new_in(a()),
            consts: OwnedVec::new_in(a()),
            bounds: OwnedVec::new_in(a()),
            self_: SelfTy::None,
            self_assoc: OwnedVec::new_in(a()),
        };
        let href = HeadRef::Fn { key: fn_key, head: &head, preds: None, static_: None, regions: None, misses: &[] };
        let bytes = encode(href, t.tys.view(), a()).unwrap_or_else(|e| panic!("encode multi-region fn head: {e}"));
        let decoded = decode(&bytes, Some(text), &t.tys, a()).unwrap_or_else(|e| panic!("decode multi-region fn head: {e}"));
        assert_eq!(same(href, decoded.as_ref(), t.tys.view()), None);
        let Head::Fn { head: back, .. } = &decoded else {
            panic!("expected Head::Fn");
        };
        assert_eq!(back.return_regions.as_slice(), &[r1, r2]);
        assert_eq!(back.input_names.as_slice(), &[Some(Name::of("p"))]);
        assert_eq!(back.param_regions.as_slice(), &[(0, r1), (0, r2)]);

        head.text_inline = false;
        let external = HeadRef::Fn { key: fn_key, head: &head, preds: None, static_: None, regions: None, misses: &[] };
        let payload = crate::must_ok(encode(external, t.tys.view(), a()), "encode externally sourced head");
        crate::must_ok(super::check_embedded_head(&payload, fn_key, HeadViewKind::Fn, None), "validate external head");
        assert!(matches!(decode(&payload, None, &t.tys, a()), Err(E::NoText)));
        assert!(matches!(decode(&payload, Some(""), &t.tys, a()), Err(E::Text { .. })));
        let digest = |head: &FnHead<'_>| {
            let item = HeadRef::Fn { key: fn_key, head, preds: None, static_: None, regions: None, misses: &[] };
            crate::must_ok(reader_digest(item, t.tys.view(), a()), "parameter name digest")
        };
        let original = digest(&head);
        head.unsafe_hazards = Some(super::UnsafeHazards::Unscoped);
        assert_ne!(digest(&head), original);
        head.header = RUST;
        let safe = HeadRef::Fn { key: fn_key, head: &head, preds: None, static_: None, regions: None, misses: &[] };
        assert!(matches!(encode(safe, t.tys.view(), a()), Err(E::Shape { what: "unsafe hazards on a safe fn" })));
        head.header = FnPtrHeader { safety: Safety::Unsafe, ..RUST };
        head.unsafe_hazards = None;
        let scalar = crate::must_ok(t.tys.intern_shared(PNode::Uint(UintTy::U32)), "scalar default type");
        head.inputs = OwnedVec::from_slice_in(&[scalar], a());
        let required = digest(&head);
        head.default_scalars = OwnedVec::from_slice_in(&[Some(42)], a());
        head.param_defaults = OwnedVec::from_slice_in(&[true], a());
        assert_ne!(digest(&head), required);
        head.inputs = OwnedVec::from_slice_in(&[t.r], a());
        head.default_scalars = OwnedVec::new_in(a());
        head.param_defaults = OwnedVec::new_in(a());
        head.param_callables = OwnedVec::from_slice_in(&[Some((super::CallableCapture::Ref, super::EffectRowSet::PURE))], a());
        assert_ne!(digest(&head), original);
        for invalid in [blaze_effects::EffectSet::DEVICE.union(blaze_effects::EffectSet::BLOCK), blaze_effects::EffectSet::FS] {
            head.param_callables = OwnedVec::from_slice_in(&[Some((super::CallableCapture::Ref, super::EffectRowSet::concrete(invalid)))], a());
            let malformed = HeadRef::Fn { key: fn_key, head: &head, preds: None, static_: None, regions: None, misses: &[] };
            assert!(matches!(encode(malformed, t.tys.view(), a()), Err(E::Shape { what: "callable effect row" })));
        }
        head.param_callables = OwnedVec::new_in(a());
        head.positional_opt_out = OwnedVec::from_slice_in(&[true], a());
        assert_ne!(digest(&head), original);
        head.positional_opt_out = OwnedVec::from_slice_in(&[false], a());
        head.text = "unsafe fn pair( p: (u32 in r1, u32 in r2)) -> (u32 in r1, u32 in r2) { p }";
        assert_eq!(digest(&head), original);
        head.text = "unsafe fn pair( q: (u32 in r1, u32 in r2)) -> (u32 in r1, u32 in r2) { q }";
        head.input_names = OwnedVec::from_slice_in(&[Some(Name::of("q"))], a());
        assert_ne!(digest(&head), original);

        // Also verify `LinearMarks` bit 3 (`#[blaze::bump_alloc]`) survives byte encoding.
        let mut lm = super::super::heads::LinearMarks::default();
        assert!(!lm.bump_alloc());
        let bumped = crate::must_some(super::super::heads::LinearMarks::from_byte(1 << 3), "bump_alloc bit valid");
        assert!(bumped.bump_alloc());
        assert!(!bumped.linear());
        lm = bumped;
        assert_eq!(super::super::heads::LinearMarks::from_byte(lm.byte()), Some(bumped));
    }
}
