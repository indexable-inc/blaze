//! Untyped, per-file ZIR. Only source, edition and syntax extensions enter the lowering.
//! Parser events stream into flat columns; no syntax tree or semantic database is built.
//! Instruction and item handles are local to a slab. Cold spans never enter item hashes.
//!
//! [`ZirFile::parse`] is the eager AIR entry point; [`lower_file`] outlines function bodies
//! as raw token rows. [`ZirFile::lower_body`] produces a separate immutable body slab on demand.
//! The file's ZIR columns grow with the caller's allocator capability and store no allocator.
//! Scratch storage is guarded so parser recovery and unwinding release each column.
#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![feature(fn_traits, unboxed_closures)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

#[cfg(test)]
extern crate std;

pub mod body;
pub use body::{
    CallableCapture, FnMode, FnResultError, GenericParamIdx, IsPatternExpr, ParamIdx,
    TypeParamVariance, UnsafeHazard, UnsafeHazardSet, UnsafeHazards, ZirBody, ZirBodyView,
};

pub mod body_paths;
mod bp_tree;
pub mod chunk_split;
pub mod comptime;
pub mod comptime_item_for;
pub mod laws;
mod expand;
pub mod file_items;
pub mod fingerprint;
mod header;
mod lower;
pub mod names_digest;
pub mod nested;
pub(crate) mod opaque;
mod outline;
mod parallel;
mod record;
mod repr;
mod scratch;
mod split;
mod syntax;
#[cfg(test)]
mod tests;

pub use blaze_lex::SkipOptions;
use crate::syntax::wide;
use blaze_format::{Part as WirePart, Record, SchemaHash, declared::Reflected, schema_of};
use core::mem::size_of;
use blaze_own::cap::Vec;
pub use blaze_own::{Alloc, DropWith, LinearGuard};
pub use blaze_tokens::{Ctx, CtxNode, NodeRow};
pub use bp_tree::{BpTree, BpTreeBuilder, BpTreeError, BpTreeView};
pub use comptime::{
    ComptimeTypeCall, ZirComptimeForBlock, ZirComptimeForTemplateItem, expand_impl_for_to_slab,
    expand_impl_for_to_slab_with_verification,
    extract_comptime_for_blocks, extract_comptime_for_template_items, extract_comptime_type_alias,
    extract_explicit_impl_items, extract_impl_receiver_name, struct_repr_to_zir_metadata,
    synthesize_struct_slab, synthesized_item_detail_text,
};
pub use comptime_item_for::{
    ExpandedFileItemFors, ExpandedItemForSlab, ITEM_COMPTIME_FOR_DOMAIN, ItemComptimeForError,
    ItemForBinding, MAX_ITEM_FOR_EXPANDED, MAX_ITEM_FOR_NESTING, MAX_ITEM_FOR_TUPLE_ARITY,
    ZirItemComptimeForBlock, expand_file_item_comptime_fors, expand_item_comptime_for_to_slab,
    extract_item_comptime_for_blocks, parse_item_for_binding, substitute_type_bindings,
};
pub use laws::{
    ZirImplProof, ZirProofKind, ZirTraitLaw, extract_impl_proofs, extract_trait_laws,
};
pub use expand::{ExpansionInput, RenderedItems};
pub use file_items::{
    Assembled, ByBytes, ByTokens, CHAIN_DOMAIN, Children, Feed, TokenEntry, TokenOutline,
    TokenOutlineRefused, chain_at, chain_digest, head_of, item_chain, outline_parallel,
    outline_parallel_with_ranges, outline_token_record,
};
pub use fingerprint::{
    CutoffPlan, EarlyCutoffStats, FingerprintPolicy, ItemBodyHash, ItemCutoff, ItemDecision,
    ItemFingerprint, ItemIdentityKey, ItemSigHash, SpanMap, SpanMapView,
};
pub use header::{
    GenericsError, HeaderError, ImplHeader, declared_lifetimes, impl_delegate_expr, impl_header,
    impl_may_dangle_params,
};
pub use outline::{
    Bodies, ITEM_DOMAIN, NAMES_DOMAIN, Outline, OutlineErrors, OutlineItem, OutlineScratch, SIGNATURE_DOMAIN,
    SURFACE_DOMAIN, TokensRefused, outline, outline_auto_extensions, outline_fed_by, outline_hashed_by,
    outline_item, outline_tokens, outline_with, outline_with_extensions, visibility_with_source, written_visibility,
};
pub use parser::{Edition, Extensions, SyntaxKind, VerificationEnabled, word_kind};
pub use parallel::OutlinePar;
pub use record::{MAGIC, ZirRecord, ZirRecordError, ZirView};
pub use repr::{
    CheckedReprArgs, MAX_REPR_ALIGN, MAX_REPR_ALIGN_SHIFT, ReprArgError, ReprInt, WireRepr,
};
/// A mapped file and a file under construction share one column interface.
pub use record::ZirView as ZirFlatView;

// A parser word with zero contextual kind and edition contains only the kind.
const fn syntax_index(kind: SyntaxKind) -> usize {
    let [lo, hi, _, _] =
        parser::word(kind, SyntaxKind::TOMBSTONE, Edition::Edition2015).to_le_bytes();
    #[cfg(target_pointer_width = "64")]
    {
        usize::from_le_bytes([lo, hi, 0, 0, 0, 0, 0, 0])
    }
    #[cfg(target_pointer_width = "32")]
    {
        usize::from_le_bytes([lo, hi, 0, 0])
    }
    #[cfg(target_pointer_width = "16")]
    {
        usize::from_le_bytes([lo, hi])
    }
}

const SYNTAX_KINDS: usize = syntax_index(SyntaxKind::__LAST) + 1;

// The sentinel covers every discriminant, including transparent parser nodes.
const fn syntax_table<T: Copy>(default: T, mut entries: &[(SyntaxKind, T)]) -> [T; SYNTAX_KINDS] {
    let mut table = [default; SYNTAX_KINDS];
    while let Some((&(kind, value), rest)) = entries.split_first() {
        if let (_, [slot, ..]) = table.split_at_mut(syntax_index(kind)) {
            *slot = value;
        }
        entries = rest;
    }
    table
}

/// A result whose storage stays paired with the allocator that releases it.
pub type Guarded<'a, T> = scratch::Guarded<'a, T, false>;
pub use split::{
    Compress, OneByOne, PART_DOMAIN, Part, Resplit, SideBySide, Speculated, chunk_starts,
    common_prefix, common_suffix, join, join_with, part_digest, part_digests, resplit, resplit_with,
    speculate, speculate_with, split_top_level, split_top_level_par, split_top_level_par_with,
    split_top_level_with,
};
pub use syntax::{
    detect_blaze_extensions, detect_verification_enabled, parser_edition, place_bytes, skip_options,
    syntax_kind, syntax_settings, token_place,
};

/// No instruction, item, hygiene parent or expansion origin.
pub const NONE: u32 = u32::MAX;

/// Content key of the source bytes named by a FileItems record.
pub const FILE_ITEMS_DOMAIN: &str = "blaze v2 vfs file 1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ZirInst(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemIdx(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlabId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InstRef {
    pub slab: SlabId,
    pub inst: ZirInst,
}

const fn wire_size(n: usize) -> u64 {
    blaze_own::blaze_int::Cast::<usize, u64>::widen(n)
}

/// Half-open local instruction, token or string range (according to its column).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[repr(C)]
pub struct RangeU32 {
    pub start: u32,
    pub end: u32,
}

impl RangeU32 {
    const START: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("start");
    const END: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("end");
}

const _: () = assert!(
    size_of::<RangeU32>() == size_of::<u32>()
        + size_of::<u32>(),
    "RangeU32 has padding: order its fields by alignment",
);

impl blaze_format::declared::Declared for RangeU32 {
    const SCHEMA: SchemaHash = schema_of(&[
        WirePart::Str("RangeU32"),
        WirePart::U64(1),
        WirePart::Str("start"),
        WirePart::U64(wire_size(Self::START)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
        WirePart::Str("end"),
        WirePart::U64(wire_size(Self::END)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
    ]);
    type Layout = blaze_format::declared::Fields<(u32, (u32, ()))>;
}

const _: () = blaze_format::declared::assert_declared::<RangeU32>();

impl RangeU32 {
    pub fn as_range(self) -> core::ops::Range<usize> {
        wide(self.start)..wide(self.end)
    }
    pub fn is_empty(self) -> bool { self.start >= self.end }
    pub fn len(self) -> u32 { self.end.saturating_sub(self.start) }
}

/// Full item-relative byte span. Its instruction is in `span_overflow_inst`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[repr(C)]
pub struct ItemSpan {
    pub lo: u32,
    pub hi: u32,
}

impl ItemSpan {
    const LO: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("lo");
    const HI: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("hi");
}

const _: () = assert!(
    size_of::<ItemSpan>() == size_of::<u32>()
        + size_of::<u32>(),
    "ItemSpan has padding: order its fields by alignment",
);

impl blaze_format::declared::Declared for ItemSpan {
    const SCHEMA: SchemaHash = schema_of(&[
        WirePart::Str("ItemSpan"),
        WirePart::U64(1),
        WirePart::Str("lo"),
        WirePart::U64(wire_size(Self::LO)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
        WirePart::Str("hi"),
        WirePart::U64(wire_size(Self::HI)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
    ]);
    type Layout = blaze_format::declared::Fields<(u32, (u32, ()))>;
}

const _: () = blaze_format::declared::assert_declared::<ItemSpan>();
/// Origin of one raw expansion token, in the call's or definition's stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(C)]
pub struct Origin {
    word: u64,
}

impl Origin {
    const WORD: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("word");
}

const _: () = assert!(
    size_of::<Origin>() == size_of::<u64>(),
    "Origin has padding: order its fields by alignment",
);

impl blaze_format::declared::Declared for Origin {
    const SCHEMA: SchemaHash = schema_of(&[
        WirePart::Str("Origin"),
        WirePart::U64(2),
        WirePart::Str("word"),
        WirePart::U64(wire_size(Self::WORD)),
        WirePart::Schema(<u64 as Record>::SCHEMA),
    ]);
    type Layout = blaze_format::declared::Fields<(u64, ())>;
}

const _: () = blaze_format::declared::assert_declared::<Origin>();
impl Origin {
    pub fn from_token_origin(origin: blaze_expand::TokenOrigin) -> Self {
        Self { word: origin.to_word() }
    }

    pub fn token_origin(self) -> Option<blaze_expand::TokenOrigin> {
        blaze_expand::TokenOrigin::from_word(self.word)
    }
}

/// A location-sensitive builtin deferred until literal evaluation or presentation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(C)]
pub struct Hole {
    /// Raw token index. This also addresses literals inside opaque macro arguments.
    pub token: u32,
    kind: u32,
}

impl Hole {
    const TOKEN: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("token");
    const KIND: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("kind");
}

const _: () = assert!(
    size_of::<Hole>() == size_of::<u32>()
        + size_of::<u32>(),
    "Hole has padding: order its fields by alignment",
);

impl blaze_format::declared::Declared for Hole {
    const SCHEMA: SchemaHash = schema_of(&[
        WirePart::Str("Hole"),
        WirePart::U64(2),
        WirePart::Str("token"),
        WirePart::U64(wire_size(Self::TOKEN)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
        WirePart::Str("kind"),
        WirePart::U64(wire_size(Self::KIND)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
    ]);
    type Layout = blaze_format::declared::Fields<(u32, (u32, ()))>;
}

const _: () = blaze_format::declared::assert_declared::<Hole>();
impl Hole {
    pub fn new(token: u32, kind: blaze_expand::HoleOf) -> Self {
        use blaze_expand::HoleOf;
        let kind = match kind {
            HoleOf::Line => 0,
            HoleOf::Column => 1,
            HoleOf::File => 2,
            HoleOf::ModulePath => 3,
        };
        Self { token, kind }
    }

    pub fn kind(self) -> Option<blaze_expand::HoleOf> {
        blaze_expand::HoleOf::from_byte(u8::try_from(self.kind).ok()?)
    }
}

/// Hot tags are exactly one byte. `Syntax` preserves less common parser constructs with
/// their exact `SyntaxKind` in `data`; consumers never have to reparse them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ZirTag {
    Token = 0,
    Syntax = 1,
    Item = 2,
    Mod = 3,
    Use = 4,
    Glob = 5,
    MacroCall = 6,
    Attr = 7,
    CfgGate = 8,
    FnSig = 9,
    AdtSig = 10,
    TraitSig = 11,
    ImplHead = 12,
    Block = 13,
    MatchArm = 14,
    Closure = 15,
    Async = 16,
    UsingClause = 17,
    Refine = 18,
    Machine = 19,
    Bind = 20,
    Name = 21,
    Literal = 22,
    Call = 23,
    Binary = 24,
    Unary = 25,
    Return = 26,
    If = 27,
    Loop = 28,
    Match = 29,
    Borrow = 30,
    Field = 31,
    Index = 32,
    Assign = 33,
    Await = 34,
    LazyBody = 35,
    Pattern = 36,
    Array = 37,
    Slice = 38,
    Range = 39,
    Try = 40,
    PointerType = 41,
    Cast = 42,
    Capability = 43,
    Generic = 44,
    Where = 45,
    MatchGuard = 46,
    MethodCall = 47,
    Receiver = 48,
    Tuple = 49,
    Record = 50,
    RecordField = 51,
    PatternField = 52,
}

impl ZirTag {
    pub const fn byte(self) -> u8 {
        match self {
            Self::Token => 0,
            Self::Syntax => 1,
            Self::Item => 2,
            Self::Mod => 3,
            Self::Use => 4,
            Self::Glob => 5,
            Self::MacroCall => 6,
            Self::Attr => 7,
            Self::CfgGate => 8,
            Self::FnSig => 9,
            Self::AdtSig => 10,
            Self::TraitSig => 11,
            Self::ImplHead => 12,
            Self::Block => 13,
            Self::MatchArm => 14,
            Self::Closure => 15,
            Self::Async => 16,
            Self::UsingClause => 17,
            Self::Refine => 18,
            Self::Machine => 19,
            Self::Bind => 20,
            Self::Name => 21,
            Self::Literal => 22,
            Self::Call => 23,
            Self::Binary => 24,
            Self::Unary => 25,
            Self::Return => 26,
            Self::If => 27,
            Self::Loop => 28,
            Self::Match => 29,
            Self::Borrow => 30,
            Self::Field => 31,
            Self::Index => 32,
            Self::Assign => 33,
            Self::Await => 34,
            Self::LazyBody => 35,
            Self::Pattern => 36,
            Self::Array => 37,
            Self::Slice => 38,
            Self::Range => 39,
            Self::Try => 40,
            Self::PointerType => 41,
            Self::Cast => 42,
            Self::Capability => 43,
            Self::Generic => 44,
            Self::Where => 45,
            Self::MatchGuard => 46,
            Self::MethodCall => 47,
            Self::Receiver => 48,
            Self::Tuple => 49,
            Self::Record => 50,
            Self::RecordField => 51,
            Self::PatternField => 52,
        }
    }

    pub fn from_byte(value: u8) -> Option<Self> {
        match value {
            0 => Some(Self::Token),
            1 => Some(Self::Syntax),
            2 => Some(Self::Item),
            3 => Some(Self::Mod),
            4 => Some(Self::Use),
            5 => Some(Self::Glob),
            6 => Some(Self::MacroCall),
            7 => Some(Self::Attr),
            8 => Some(Self::CfgGate),
            9 => Some(Self::FnSig),
            10 => Some(Self::AdtSig),
            11 => Some(Self::TraitSig),
            12 => Some(Self::ImplHead),
            13 => Some(Self::Block),
            14 => Some(Self::MatchArm),
            15 => Some(Self::Closure),
            16 => Some(Self::Async),
            17 => Some(Self::UsingClause),
            18 => Some(Self::Refine),
            19 => Some(Self::Machine),
            20 => Some(Self::Bind),
            21 => Some(Self::Name),
            22 => Some(Self::Literal),
            23 => Some(Self::Call),
            24 => Some(Self::Binary),
            25 => Some(Self::Unary),
            26 => Some(Self::Return),
            27 => Some(Self::If),
            28 => Some(Self::Loop),
            29 => Some(Self::Match),
            30 => Some(Self::Borrow),
            31 => Some(Self::Field),
            32 => Some(Self::Index),
            33 => Some(Self::Assign),
            34 => Some(Self::Await),
            35 => Some(Self::LazyBody),
            36 => Some(Self::Pattern),
            37 => Some(Self::Array),
            38 => Some(Self::Slice),
            39 => Some(Self::Range),
            40 => Some(Self::Try),
            41 => Some(Self::PointerType),
            42 => Some(Self::Cast),
            43 => Some(Self::Capability),
            44 => Some(Self::Generic),
            45 => Some(Self::Where),
            46 => Some(Self::MatchGuard),
            47 => Some(Self::MethodCall),
            48 => Some(Self::Receiver),
            49 => Some(Self::Tuple),
            50 => Some(Self::Record),
            51 => Some(Self::RecordField),
            52 => Some(Self::PatternField),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ItemKind {
    Fn = 0,
    Struct = 1,
    Enum = 2,
    Union = 3,
    Trait = 4,
    Impl = 5,
    Mod = 6,
    Use = 7,
    Const = 8,
    Static = 9,
    Type = 10,
    MacroDef = 11,
    MacroCall = 12,
    ExternBlock = 13,
    ExternCrate = 14,
    Variant = 15,
    Field = 16,
    MacroRules = 17,
    TraitAlias = 18,
    Machine = 19,
}

impl ItemKind {
    pub const fn byte(self) -> u8 {
        match self {
            Self::Fn => 0,
            Self::Struct => 1,
            Self::Enum => 2,
            Self::Union => 3,
            Self::Trait => 4,
            Self::Impl => 5,
            Self::Mod => 6,
            Self::Use => 7,
            Self::Const => 8,
            Self::Static => 9,
            Self::Type => 10,
            Self::MacroDef => 11,
            Self::MacroCall => 12,
            Self::ExternBlock => 13,
            Self::ExternCrate => 14,
            Self::Variant => 15,
            Self::Field => 16,
            Self::MacroRules => 17,
            Self::TraitAlias => 18,
            Self::Machine => 19,
        }
    }

    pub fn from_byte(value: u8) -> Option<Self> {
        match value {
            0 => Some(Self::Fn),
            1 => Some(Self::Struct),
            2 => Some(Self::Enum),
            3 => Some(Self::Union),
            4 => Some(Self::Trait),
            5 => Some(Self::Impl),
            6 => Some(Self::Mod),
            7 => Some(Self::Use),
            8 => Some(Self::Const),
            9 => Some(Self::Static),
            10 => Some(Self::Type),
            11 => Some(Self::MacroDef),
            12 => Some(Self::MacroCall),
            13 => Some(Self::ExternBlock),
            14 => Some(Self::ExternCrate),
            15 => Some(Self::Variant),
            16 => Some(Self::Field),
            17 => Some(Self::MacroRules),
            18 => Some(Self::TraitAlias),
            19 => Some(Self::Machine),
            _ => None,
        }
    }
}

/// Bits in the item directory. These describe syntax, never evaluated `cfg` or resolution.
pub mod item_flags {
    pub const HAS_INNER_ITEMS: u16 = 1;
    pub const HAS_NON_INERT_ATTR: u16 = 2;
    pub const HAS_MACRO_CALL: u16 = 4;
    pub const CFG_GATED: u16 = 8;
    pub const LAZY_BODY: u16 = 16;
    pub(crate) const ALL: u16 =
        HAS_INNER_ITEMS | HAS_NON_INERT_ATTR | HAS_MACRO_CALL | CFG_GATED | LAZY_BODY;
}
/// Bits in hot instructions.
pub mod inst_flags {
    pub const PUBLIC: u8 = 1;
    pub const UNSAFE: u8 = 2;
    pub const CONST: u8 = 4;
    pub const ASYNC: u8 = 8;
    pub const PURE: u8 = 16;
    /// Explicit `comptime` on a function or parameter, independent of `const`.
    pub const COMPTIME: u8 = 32;
    pub const TOKEN: u8 = 64;
    /// An explicit `move` modifier on a closure or effect block.
    pub const MOVE: u8 = 128;
}

/// Syntactic representation hints. Multiple bits are retained even when a later
/// semantic check will reject their combination. `OTHER` requires inspecting the
/// original attribute tokens; an unrecognized hint never looks like no hint.
pub mod repr_flags {
    pub const C: u32 = 1 << 0;
    pub const RUST: u32 = 1 << 1;
    pub const TRANSPARENT: u32 = 1 << 2;
    pub const SIMD: u32 = 1 << 3;
    pub const SOA: u32 = 1 << 4;
    pub const WIRE: u32 = 1 << 5;
    pub const U8: u32 = 1 << 6;
    pub const U16: u32 = 1 << 7;
    pub const U32: u32 = 1 << 8;
    pub const U64: u32 = 1 << 9;
    pub const U128: u32 = 1 << 10;
    pub const USIZE: u32 = 1 << 11;
    pub const I8: u32 = 1 << 12;
    pub const I16: u32 = 1 << 13;
    pub const I32: u32 = 1 << 14;
    pub const I64: u32 = 1 << 15;
    pub const I128: u32 = 1 << 16;
    pub const ISIZE: u32 = 1 << 17;
    pub const OTHER: u32 = 1 << 18;
    pub const ALL: u32 = (1 << 19) - 1;
}

/// Compiler-owned Blaze attributes, never unresolved attribute macro calls.
/// Payloads and unknown attributes remain in the ordinary attribute token rows.
pub mod blaze_flags {
    pub const PURE: u32 = 1 << 0;
    pub const LINEAR: u32 = 1 << 1;
    pub const SANS_IO: u32 = 1 << 2;
    pub const CONSUMES: u32 = 1 << 3;
    pub const CAPABILITY: u32 = 1 << 4;
    pub const NOALLOC: u32 = 1 << 5;
    pub const NOPANIC: u32 = 1 << 6;
    pub const NONBLOCKING: u32 = 1 << 7;
    pub const HOT_LOOP: u32 = 1 << 8;
    pub const REFLECT: u32 = 1 << 9;
    pub const ARGS: u32 = 1 << 10;
    pub const OTHER: u32 = 1 << 11;
    pub const ALL: u32 = (1 << 12) - 1;
}

/// Unevaluated layout hints. Zero means absent for `align` and `packed`;
/// bare `packed` is one. Repeated numeric hints retain the largest value,
/// with `OTHER` set if their values disagree. Exact tokens are always kept.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[repr(C)]
pub struct ReprMetadata {
    pub flags: u32,
    pub align: u32,
    pub packed: u32,
}

impl ReprMetadata {
    const FLAGS: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("flags");
    const ALIGN: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("align");
    const PACKED: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("packed");
}

const _: () = assert!(
    size_of::<ReprMetadata>() == size_of::<u32>()
        + size_of::<u32>()
        + size_of::<u32>(),
    "ReprMetadata has padding: order its fields by alignment",
);

impl blaze_format::declared::Declared for ReprMetadata {
    const SCHEMA: SchemaHash = schema_of(&[
        WirePart::Str("ReprMetadata"),
        WirePart::U64(1),
        WirePart::Str("flags"),
        WirePart::U64(wire_size(Self::FLAGS)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
        WirePart::Str("align"),
        WirePart::U64(wire_size(Self::ALIGN)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
        WirePart::Str("packed"),
        WirePart::U64(wire_size(Self::PACKED)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
    ]);
    type Layout = blaze_format::declared::Fields<(u32, (u32, (u32, ())))>;
}

const _: () = blaze_format::declared::assert_declared::<ReprMetadata>();
/// Per-item syntactic metadata, independent of resolution, target and cfg.
/// Only attributes belonging to the item contribute; nested items and
/// conditional `cfg_attr` payloads do not leak into their parent's hints.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[repr(C)]
pub struct ItemMetadata {
    pub repr: ReprMetadata,
    pub blaze: u32,
}

impl ItemMetadata {
    const REPR: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("repr");
    const BLAZE: usize = Reflected::<Self>::checked_offset::<{ Reflected::<Self>::COUNT }>("blaze");
}

const _: () = assert!(
    size_of::<ItemMetadata>() == size_of::<ReprMetadata>()
        + size_of::<u32>(),
    "ItemMetadata has padding: order its fields by alignment",
);

impl blaze_format::declared::Declared for ItemMetadata {
    const SCHEMA: SchemaHash = schema_of(&[
        WirePart::Str("ItemMetadata"),
        WirePart::U64(1),
        WirePart::Str("repr"),
        WirePart::U64(wire_size(Self::REPR)),
        WirePart::Schema(<ReprMetadata as Record>::SCHEMA),
        WirePart::Str("blaze"),
        WirePart::U64(wire_size(Self::BLAZE)),
        WirePart::Schema(<u32 as Record>::SCHEMA),
    ]);
    type Layout = blaze_format::declared::Fields<(ReprMetadata, (u32, ()))>;
}

const _: () = blaze_format::declared::assert_declared::<ItemMetadata>();

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum MacroPlace { Item, Statement, Expression, Pattern, Type, Attribute, Derive }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacroCallExtra {
    pub path_inst: ZirInst,
    pub place: MacroPlace,
    pub delim: u8,
    pub tok_start: u32,
    pub tok_len: u32,
    pub hygiene_ctx: u32,
}
impl MacroCallExtra {
    pub const WORDS: usize = 6;
    pub fn decode(extra: &[u32]) -> Option<Self> {
        let &[path, place, delim, tok_start, tok_len, hygiene_ctx] = extra.get(..Self::WORDS)? else {
            return None;
        };
        tok_start.checked_add(tok_len)?;
        Some(Self {
            path_inst: ZirInst(path),
            place: match place {
                0 => MacroPlace::Item, 1 => MacroPlace::Statement,
                2 => MacroPlace::Expression, 3 => MacroPlace::Pattern,
                4 => MacroPlace::Type, 5 => MacroPlace::Attribute,
                6 => MacroPlace::Derive, _ => return None,
            },
            delim: u8::try_from(delim).ok()?, tok_start, tok_len, hygiene_ctx,
        })
    }
}

/// Failures are explicit and carry a source byte offset where relevant.
#[derive(Debug)]
pub enum ParseError {
    TooLarge,
    Utf8(core::str::Utf8Error),
    Syntax { byte: u32, message: parser::Message },
    Surface(blaze_surface::BuildError),
    SurfaceRecord(blaze_format::FormatError),
    NotBody(ItemIdx),
    BadExpansion(&'static str),
}

/// Mutable only while being built. Publication is an immutable [`ZirView`].
/// The hot footprint is `tags.len() * 10`; all other columns are cold or variable payloads.
#[blaze::linear]
pub struct ZirFile {
    pub tags: Vec<u8>,
    pub flags: Vec<u8>,
    pub data: Vec<u64>,
    pub extra: Vec<u32>,
    pub item_kind: Vec<u8>,
    pub item_flags: Vec<u16>,
    pub item_metadata: Vec<ItemMetadata>,
    pub item_parent: Vec<u32>,
    item_bp_bytes: Vec<u8>,
    pub item_name: Vec<u32>,
    pub item_disambig: Vec<u32>,
    pub item_sig_range: Vec<RangeU32>,
    pub item_body_range: Vec<RangeU32>,
    pub item_sig_hash: Vec<[u8; 32]>,
    pub item_body_hash: Vec<[u8; 32]>,
    pub inst_span_delta: Vec<u16>,
    pub span_overflow: Vec<ItemSpan>,
    pub span_overflow_inst: Vec<u32>,
    pub inst_item: Vec<u32>,
    pub item_file_starts: Vec<u32>,
    pub line_starts: Vec<u32>,
    pub strings: Vec<u8>,
    pub raw_tokens: Vec<u32>,
    pub token_ranges: Vec<RangeU32>,
    pub inst_tokens: Vec<RangeU32>,
    pub item_tokens: Vec<RangeU32>,
    pub item_sig_tokens: Vec<RangeU32>,
    pub hygiene: Vec<NodeRow>,
    pub token_inputs: Vec<RangeU32>,
    pub token_contexts: Vec<u32>,
    pub origin_map: Vec<Origin>,
    /// Rendered items keep holes in parser-token order for deferred body lookup.
    pub holes: Vec<Hole>,
    surface_record: Option<blaze_surface::OwnedFileItems>,
    surface_digest: [u8; 32],
    surface_names: Vec<[u8; 32]>,
    pub edition: Edition,
    pub extensions: Extensions,
    pub verification: VerificationEnabled,
    pub(crate) source_len: u32,
    rendered_expansion: bool,
}

impl ZirFile {
    /// Eagerly lower a source file, including its function bodies.
    pub fn parse(text: &str) -> Result<Self, ParseError> using alloc: Alloc<'_> {
        lower::parse(text, Edition::CURRENT, Extensions::NONE, detect_verification_enabled(text), false)
    }

    pub fn token_text(&self, index: usize) -> &str { self.view().token_text(index) }
    pub fn item_name_text(&self, index: usize) -> &str { self.view().item_name_text(index) }
    pub fn item_count(&self) -> usize { self.item_kind.len() }
    pub fn inst_count(&self) -> usize { self.tags.len() }
    pub fn item_metadata(&self, item: usize) -> ItemMetadata { self.item_metadata.get(item).copied().unwrap_or_default() }

    // The expander may provide holes in any order. Order them once when finalizing
    // rendered items. Eager fragments retain the expander's original sequence.
    fn order_rendered_holes(&mut self) {
        if self.rendered_expansion && self.holes.windows(2).any(|pair| matches!(pair, [a, b] if a.token > b.token)) {
            self.holes.sort_unstable_by_key(|hole| hole.token);
        }
    }

    /// Lower only the requested outlined function body. The parent remains byte-identical.
    /// A body slab has the same record schema as a file or macro expansion slab.
    pub fn lower_body(&self, item: ItemIdx) -> Result<ZirSlab, ParseError> using alloc: Alloc<'_> {
        let i = wide(item.0);
        if self.item_kind.get(i) != Some(&ItemKind::Fn.byte())
            || self.item_flags.get(i).copied().unwrap_or_default() & item_flags::LAZY_BODY == 0 {
            return Err(ParseError::NotBody(item));
        }
        let body = *self.item_body_range.get(i).ok_or(ParseError::NotBody(item))?;
        if body.is_empty() || self.tags.get(wide(body.start)) != Some(&ZirTag::LazyBody.byte()) {
            return Err(ParseError::NotBody(item));
        }
        let invalid = || ParseError::NotBody(item);
        let tokens = *self.inst_tokens.get(wide(body.start)).ok_or_else(invalid)?;
        let ranges = self.token_ranges.get(tokens.as_range()).ok_or_else(invalid)?;
        let words = self.raw_tokens.get(tokens.as_range()).ok_or_else(invalid)?;
        let lo = ranges.first().ok_or_else(invalid)?.start;
        let hi = ranges.last().ok_or_else(invalid)?.end;
        let bytes = self.strings.get(wide(lo)..wide(hi)).ok_or_else(invalid)?;
        let source = core::str::from_utf8(bytes).map_err(ParseError::Utf8)?;
        if hi > self.source_len { return Err(invalid()); }
        let parent = self.view();
        if let Some(surface) = parent.file_items() {
            if let Some(error) = surface.errors().find(|error| {
                error.origin == blaze_surface::ErrorOrigin::Lexer && (lo..hi).contains(&error.range.start)
            }) {
                return Err(ParseError::Syntax { byte: error.range.start.checked_sub(lo).ok_or_else(invalid)?,
                    message: parser::Message::Owned(surface.message(&error).into()) });
            }
        }
        let file = lower::fill_file(Self::empty(self.edition, self.extensions), |file| {
            file.rendered_expansion = self.rendered_expansion;
            file.verification = self.verification;
            file.source_len = hi.checked_sub(lo).ok_or_else(invalid)?;
            let mut previous = 0;
            for (range, &word) in ranges.iter().zip(words) {
                let local = RangeU32 {
                    start: range.start.checked_sub(lo).ok_or_else(invalid)?,
                    end: range.end.checked_sub(lo).ok_or_else(invalid)?,
                };
                if local.start < previous || local.is_empty() || source.get(local.as_range()).is_none()
                    || !body::valid_word(word)
                    || parser::word_kind(word).is_trivia()
                {
                    return Err(invalid());
                }
                previous = local.end;
                file.token_ranges.try_push(local).map_err(ParseError::refused)?;
            }
            file.strings.try_extend_from_slice(bytes).map_err(ParseError::allocation)?;
            file.raw_tokens.try_extend_from_slice(words).map_err(ParseError::allocation)?;
            if self.rendered_expansion {
                file.hygiene.try_extend_from_slice(&self.hygiene).map_err(ParseError::allocation)?;
                // These indexes are relative to the original expansion stream. Keep that coordinate
                // space even though the body owns only its slice of parser words.
                file.token_contexts.try_extend_from_slice(&self.token_contexts).map_err(ParseError::allocation)?;
                file.origin_map.try_extend_from_slice(&self.origin_map).map_err(ParseError::allocation)?;
                for token in tokens.start..tokens.end {
                    file.token_inputs.try_push(parent.token_input(token)
                        .ok_or(ParseError::BadExpansion("missing body token provenance"))?)
                        .map_err(ParseError::refused)?;
                }
                let first = self.holes.partition_point(|hole| hole.token < tokens.start);
                let end = self.holes.partition_point(|hole| hole.token < tokens.end);
                for hole in self.holes.get(first..end).ok_or_else(invalid)? {
                    if hole.token >= tokens.end { return Err(invalid()); }
                    let token = hole.token.checked_sub(tokens.start).ok_or_else(invalid)?;
                    file.holes.try_push(Hole { token, ..*hole }).map_err(ParseError::refused)?;
                }
            }
            Ok(())
        })?;
        let comptime = self.extensions != Extensions::ALL_BLAZE && fingerprint::has_comptime_qualifier(parent, i);
        let file = lower::lower_tokens(file, parser::TopEntryPoint::Expr, comptime)?;
        Ok(ZirSlab { file })
    }

    pub(crate) fn empty(edition: Edition, extensions: Extensions) -> Self {
        Self {
            tags: Vec::new(), flags: Vec::new(), data: Vec::new(), extra: Vec::new(),
            item_kind: Vec::new(), item_flags: Vec::new(), item_metadata: Vec::new(), item_parent: Vec::new(),
            item_bp_bytes: Vec::new(),
            item_name: Vec::new(), item_disambig: Vec::new(), item_sig_range: Vec::new(),
            item_body_range: Vec::new(), item_sig_hash: Vec::new(), item_body_hash: Vec::new(),
            inst_span_delta: Vec::new(), span_overflow: Vec::new(), span_overflow_inst: Vec::new(),
            inst_item: Vec::new(), item_file_starts: Vec::new(), line_starts: Vec::new(),
            strings: Vec::new(), raw_tokens: Vec::new(), token_ranges: Vec::new(),
            inst_tokens: Vec::new(), item_tokens: Vec::new(), item_sig_tokens: Vec::new(),
            hygiene: Vec::new(), token_inputs: Vec::new(), token_contexts: Vec::new(),
            origin_map: Vec::new(), holes: Vec::new(),
            surface_record: None, surface_digest: [0; 32], surface_names: Vec::new(),
            edition, extensions, verification: VerificationEnabled::Disabled, source_len: 0, rendered_expansion: false,
        }
    }
}

#[cfg(test)]
#[test]
fn deferred_bodies_select_only_their_own_rendered_holes() -> Result<(), &'static str> {
    use blaze_expand::{HoleOf, TokenOrigin};
    use crate::scratch::guard;

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let text = "fn a(){0u32} fn b(){} fn c(){0u32}";
        let places = [
            (0, 2, 0), (3, 4, 1), (4, 5, 2), (5, 6, 3), (6, 7, 4), (7, 11, 5), (11, 12, 6),
            (13, 15, 7), (16, 17, 8), (17, 18, 9), (18, 19, 10), (19, 20, 11), (20, 21, 12),
            (22, 24, 13), (25, 26, 14), (26, 27, 15), (27, 28, 16), (28, 29, 17),
            (29, 33, 18), (33, 34, 19),
        ];
        let tokens = blaze_expand::lex(text, blaze_expand::Edition::E2021, alloc)
            .map_err(|_| "lex rendered holes")?;
        let origins = places.iter().map(|&(_, _, index)| TokenOrigin::Def(index));
        let mut expansion = expand::test_expansion(tokens, origins, Some(18));
        expansion.holes.push(blaze_expand::Hole { token: 5, of: HoleOf::Column });
        let mut scratch = OutlineScratch::new_in(alloc);
        let slab = guard(ZirSlab::from_expansion(&expansion, Edition::Edition2021, Extensions::NONE, RenderedItems {
            text, columns: None, places: &places, scratch: &mut scratch,
        }).map_err(|_| "lower rendered expansion")?, alloc);
        let first = guard(slab.file.lower_body(ItemIdx(0)).map_err(|_| "lower first body")?, alloc);
        let middle = guard(slab.file.lower_body(ItemIdx(1)).map_err(|_| "lower middle body")?, alloc);
        let last = guard(slab.file.lower_body(ItemIdx(2)).map_err(|_| "lower last body")?, alloc);
        assert_eq!(first.view().holes, &[Hole::new(1, HoleOf::Column)]);
        assert!(middle.view().holes.is_empty());
        assert_eq!(last.view().holes, &[Hole::new(1, HoleOf::Line)]);
    }
    Ok(())
}

impl DropWith<Alloc<'_>> for ZirFile {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.tags.drop_with(alloc); self.flags.drop_with(alloc); self.data.drop_with(alloc);
        self.extra.drop_with(alloc); self.item_kind.drop_with(alloc); self.item_flags.drop_with(alloc);
        self.item_metadata.drop_with(alloc);
        self.item_bp_bytes.drop_with(alloc);
        self.item_parent.drop_with(alloc); self.item_name.drop_with(alloc); self.item_disambig.drop_with(alloc);
        self.item_sig_range.drop_with(alloc); self.item_body_range.drop_with(alloc);
        self.item_sig_hash.drop_with(alloc); self.item_body_hash.drop_with(alloc);
        self.inst_span_delta.drop_with(alloc); self.span_overflow.drop_with(alloc);
        self.span_overflow_inst.drop_with(alloc); self.inst_item.drop_with(alloc);
        self.item_file_starts.drop_with(alloc); self.line_starts.drop_with(alloc);
        self.strings.drop_with(alloc); self.raw_tokens.drop_with(alloc); self.token_ranges.drop_with(alloc);
        self.inst_tokens.drop_with(alloc); self.item_tokens.drop_with(alloc); self.item_sig_tokens.drop_with(alloc);
        self.hygiene.drop_with(alloc); self.token_inputs.drop_with(alloc); self.token_contexts.drop_with(alloc);
        self.origin_map.drop_with(alloc); self.holes.drop_with(alloc);
        self.surface_record.drop_with(alloc);
        self.surface_names.drop_with(alloc);
    }
}

/// The outlining entry point: function bodies stay token slices until requested.
pub fn lower_file(bytes: &[u8], edition: Edition, ext: Extensions) -> Result<ZirFile, ParseError>
using alloc: Alloc<'_> {
    if u32::try_from(bytes.len()).is_err() { return Err(ParseError::TooLarge); }
    let text = core::str::from_utf8(bytes).map_err(ParseError::Utf8)?;
    lower::parse(text, edition, ext, detect_verification_enabled(text), true)
}

/// An expansion or deferred body is a side slab, never a splice into the parent.
#[blaze::linear]
pub struct ZirSlab { pub file: ZirFile }
impl DropWith<Alloc<'_>> for ZirSlab {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) { self.file.drop_with(alloc); }
}
impl ZirSlab {
    pub fn view(&self) -> ZirView<'_> { self.file.view() }
}
