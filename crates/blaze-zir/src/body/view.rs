//! Owned in-memory columns and their borrowed body view.

use blaze_ids::ContentId;
use blaze_own::{Alloc, DropWith, cap};
pub use blaze_surface::Range;

use crate::{Guarded, scratch::guard};
use crate::body::form::{
    Attr, AttrMeta, BadRow, CallArgLabel, CallableCapture, CfgRead, ConstIdx, Diag, EffectEntry,
    EffectRowRef, Expr, ExprId, FmtPiece, FnMode, FormatArgs, GenericArg, GenericParam, LangItem,
    List, LocalItem, MachineItem, MachineState,
    MachineTransition, MacroCall, NONE, Name, NameIdx, Node, Pat, PatId, PathIdx, PathRef,
    RefinementPred, RowIdx, Scope, ScopeId, SegKind, Segment, Stmt, StmtId, TypeId, TypeRef,
    TypeParamVariance, Unhandled, UnionLiteral, UnsafeHazards, Variant, ViewClause, ViewField, Vis, unopt,
};

/// The number of words in the in-memory item head.
pub const HEAD_WORDS: usize = head::VERIFICATION + 1;

/// What a lowering is about, beyond its columns: the root of a body, or the parts of a
/// signature. Words by [`Head`]'s constants; lists are (start, len) pairs.
pub type Head = [u32; HEAD_WORDS];

/// The head's words.
pub mod head {
    /// [`crate::body::Mode`] as 0 (signature), 1 (body), 2 (anonymous constant), 3 (a lone type).
    pub const MODE: usize = 0;
    pub const EDITION: usize = 1;
    /// The item's parser kind, as its number; `u32::MAX` for an anonymous constant.
    pub const SYNTAX: usize = 2;
    /// [`crate::body::machine::sig`]'s flags.
    pub const FLAGS: usize = 3;
    /// Rows of `GenericParam`.
    pub const GENERICS: usize = 4;
    /// Rows of `WherePred`.
    pub const WHERE: usize = 6;
    /// Rows of `Attr`.
    pub const ATTRS: usize = 8;
    /// Rows of `Param` (a signature); in a body, the parameters' patterns in `ids`.
    pub const PARAMS: usize = 10;
    /// The return type, a type alias's or const's or static's type; a lone type's root.
    pub const TY: usize = 12;
    /// Rows of `Field` (struct, union) or `Variant` (enum).
    pub const FIELDS: usize = 13;
    /// In function bodies only, retain the positional parameter rows alongside the
    /// pattern ids in PARAMS. Function bodies never carry struct or enum fields.
    pub(crate) const BODY_PARAM_ROWS: usize = FIELDS;
    /// `Shape` of a struct.
    pub const SHAPE: usize = 15;
    /// Rows of `Bound`: supertraits, an associated type's or a trait alias's bounds.
    pub const BOUNDS: usize = 16;
    /// An impl's trait, a path type.
    pub const TRAIT: usize = 18;
    /// An impl's self type.
    pub const SELF_TY: usize = 19;
    /// The item's name.
    pub const NAME: usize = 20;
    /// The ABI string's range (an `extern` with none: start `u32::MAX - 1`).
    pub const ABI: usize = 21;
    /// `Vis` code and path.
    pub const VIS: usize = 23;
    /// Rows of `LocalItem` (assoc entries of a trait or impl).
    pub const ITEMS: usize = 25;
    /// A body's root expression.
    pub const ROOT: usize = 27;
    /// The row of the item's `#[repr(..)]`, if it has one.
    pub const REPR: usize = 28;
    /// 1 when the item's own `cfg` is false: nothing else is lowered.
    pub const CFG_OUT: usize = 29;
    /// The length of the item's text the body was lowered from: a view is made only with
    /// a text of this length.
    pub const ITEM_LEN: usize = 30;
    /// Item-relative offset of a function body's opening brace or a static's initializer `=`.
    /// Absent for declarations.
    pub const FN_TEXT_PREFIX: usize = 31;
    /// `requires(...)` precondition expression ids in `ids` (`start`, `len`).
    pub const REQUIRES: usize = 32;
    /// `ensures(...)` postcondition expression ids in `ids` (`start`, `len`).
    pub const ENSURES: usize = 34;
    /// Return-value binding pattern (`PatId`) for `ensures` (`-> (r: T)` or synthetic `result`), or `NONE`.
    pub const ENSURES_RET: usize = 36;
    /// Optional effect row (`RowIdx` of [`EffectRowRef`]) on a `fn` signature, or `NONE`.
    pub const EFFECT_ROW: usize = 37;
    /// Optional verified state machine (`RowIdx` of [`MachineItem`]) on a `machine` signature, or `NONE`.
    pub const MACHINE: usize = 38;
    /// Optional trait delegation expression byte range (`start`, `end`) for `impl Trait for T by <expr>`, or `NONE`.
    pub const DELEGATE: usize = 39;
    /// Termination measures in `ids` (start, len).
    pub const DECREASES: usize = 41;
    /// Recommended preconditions in `ids` (start, len).
    pub const RECOMMENDS: usize = 43;
    /// Parse-wide verification syntax gate, including reparsed expansions.
    pub const VERIFICATION: usize = 45;
}

/// A finished lowering and the item text used to interpret its ranges.
pub struct ZirBody<'a, 't> {
    pub columns: Columns<'a>,
    pub(crate) item: &'t str,
}

impl ZirBody<'_, '_> {
    /// Borrow the columns alongside their original item text.
    pub fn view(&self) -> ZirBodyView<'_> {
        self.columns.view(self.item)
    }
}

/// The columns while they are written: plain vectors in the lowering's allocator.
pub struct Columns<'a> {
    pub(crate) buffers: crate::scratch::Storage<'a, ColumnBuffers>,
    pub(crate) langs: u64,
    pub(crate) head: Head,
}

#[blaze::linear]
pub(crate) struct ColumnBuffers {
    pub(crate) exprs: cap::Vec<Node>,
    pub(crate) expr_ranges: cap::Vec<Range>,
    pub(crate) pats: cap::Vec<Node>,
    pub(crate) pat_ranges: cap::Vec<Range>,
    pub(crate) stmts: cap::Vec<Node>,
    pub(crate) types: cap::Vec<Node>,
    pub(crate) type_ranges: cap::Vec<Range>,
    pub(crate) type_scopes: cap::Vec<u32>,
    pub(crate) paths: cap::Vec<Node>,
    pub(crate) path_ranges: cap::Vec<Range>,
    pub(crate) rows: cap::Vec<Node>,
    pub(crate) row_ranges: cap::Vec<Range>,
    pub(crate) ids: cap::Vec<u32>,
    // Only nonempty argument lists with labels, ordered by start in ids.
    pub(crate) call_arg_labels: cap::Vec<(u32, List)>,
    pub(crate) names: cap::Vec<u64>,
    pub(crate) name_ranges: cap::Vec<Range>,
    // Sparse, ordered by NameIdx. Keep synthesized bytes outside the source
    // and expansion coordinate space used by diagnostics and hygiene.
    pub(crate) synthetic_names: cap::Vec<(NameIdx, usize, usize)>,
    pub(crate) synthetic_text: cap::Vec<u8>,
    pub(crate) scopes: cap::Vec<Node>,
    pub(crate) consts: cap::Vec<Range>,
    pub(crate) unhandled: cap::Vec<Node>,
    pub(crate) diags: cap::Vec<Node>,
    pub(crate) value_reads: cap::Vec<Node>,
    pub(crate) cfg: cap::Vec<Node>,
    pub(crate) expanded: cap::Vec<u8>,
    pub(crate) expansion_calls: cap::Vec<Range>,
    pub(crate) expansion_keys: cap::Vec<ContentId>,
    pub(crate) expansion_starts: cap::Vec<u32>,
    pub(crate) mark_starts: cap::Vec<u32>,
    pub(crate) mark_bytes: cap::Vec<u8>,
}

impl DropWith<Alloc<'_>> for ColumnBuffers {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self {
            exprs,
            expr_ranges,
            pats,
            pat_ranges,
            stmts,
            types,
            type_ranges,
            type_scopes,
            paths,
            path_ranges,
            rows,
            row_ranges,
            ids,
            call_arg_labels,
            names,
            name_ranges,
            synthetic_names,
            synthetic_text,
            scopes,
            consts,
            unhandled,
            diags,
            value_reads,
            cfg,
            expanded,
            expansion_calls,
            expansion_keys,
            expansion_starts,
            mark_starts,
            mark_bytes,
        } = self;
        exprs.drop_with(alloc);
        expr_ranges.drop_with(alloc);
        pats.drop_with(alloc);
        pat_ranges.drop_with(alloc);
        stmts.drop_with(alloc);
        types.drop_with(alloc);
        type_ranges.drop_with(alloc);
        type_scopes.drop_with(alloc);
        paths.drop_with(alloc);
        path_ranges.drop_with(alloc);
        rows.drop_with(alloc);
        row_ranges.drop_with(alloc);
        ids.drop_with(alloc);
        call_arg_labels.drop_with(alloc);
        names.drop_with(alloc);
        name_ranges.drop_with(alloc);
        synthetic_names.drop_with(alloc);
        synthetic_text.drop_with(alloc);
        scopes.drop_with(alloc);
        consts.drop_with(alloc);
        unhandled.drop_with(alloc);
        diags.drop_with(alloc);
        value_reads.drop_with(alloc);
        cfg.drop_with(alloc);
        expanded.drop_with(alloc);
        expansion_calls.drop_with(alloc);
        expansion_keys.drop_with(alloc);
        expansion_starts.drop_with(alloc);
        mark_starts.drop_with(alloc);
        mark_bytes.drop_with(alloc);
    }
}

impl<'a> Columns<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Columns<'a> {
        let buffers = ColumnBuffers {
            exprs: cap::Vec::new(),
            expr_ranges: cap::Vec::new(),
            pats: cap::Vec::new(),
            pat_ranges: cap::Vec::new(),
            stmts: cap::Vec::new(),
            types: cap::Vec::new(),
            type_ranges: cap::Vec::new(),
            type_scopes: cap::Vec::new(),
            paths: cap::Vec::new(),
            path_ranges: cap::Vec::new(),
            rows: cap::Vec::new(),
            row_ranges: cap::Vec::new(),
            ids: cap::Vec::new(),
            call_arg_labels: cap::Vec::new(),
            names: cap::Vec::new(),
            name_ranges: cap::Vec::new(),
            synthetic_names: cap::Vec::new(),
            synthetic_text: cap::Vec::new(),
            scopes: cap::Vec::new(),
            consts: cap::Vec::new(),
            unhandled: cap::Vec::new(),
            diags: cap::Vec::new(),
            value_reads: cap::Vec::new(),
            cfg: cap::Vec::new(),
            expanded: cap::Vec::new(),
            expansion_calls: cap::Vec::new(),
            expansion_keys: cap::Vec::new(),
            expansion_starts: cap::Vec::new(),
            mark_starts: cap::Vec::new(),
            mark_bytes: cap::Vec::new(),
        };
        Columns {
            buffers: crate::scratch::storage(buffers, alloc),
            langs: 0,
            head: [NONE; HEAD_WORDS],
        }
    }

    /// The view of these columns, lowered from `item`: only [`crate::body::ZirBody::view`] makes
    /// one, with the text it was lowered from.
    pub(crate) fn view<'s>(&'s self, item: &'s str) -> ZirBodyView<'s> {
        ZirBodyView {
            item,
            lens: Lens::of(item.len(), self.buffers.0.expanded.len()),
            expansion_starts: &self.buffers.0.expansion_starts,
            exprs: &self.buffers.0.exprs,
            expr_ranges: &self.buffers.0.expr_ranges,
            pats: &self.buffers.0.pats,
            pat_ranges: &self.buffers.0.pat_ranges,
            stmts: &self.buffers.0.stmts,
            types: &self.buffers.0.types,
            type_ranges: &self.buffers.0.type_ranges,
            type_scopes: &self.buffers.0.type_scopes,
            paths: &self.buffers.0.paths,
            path_ranges: &self.buffers.0.path_ranges,
            rows: &self.buffers.0.rows,
            row_ranges: &self.buffers.0.row_ranges,
            ids: &self.buffers.0.ids,
            call_arg_labels: &self.buffers.0.call_arg_labels,
            names: &self.buffers.0.names,
            name_ranges: &self.buffers.0.name_ranges,
            synthetic_names: &self.buffers.0.synthetic_names,
            synthetic_text: &self.buffers.0.synthetic_text,
            scopes: &self.buffers.0.scopes,
            consts: &self.buffers.0.consts,
            unhandled: &self.buffers.0.unhandled,
            diags: &self.buffers.0.diags,
            value_reads: &self.buffers.0.value_reads,
            cfg: &self.buffers.0.cfg,
            expanded: &self.buffers.0.expanded,
            expansion_calls: &self.buffers.0.expansion_calls,
            expansion_keys: &self.buffers.0.expansion_keys,
            mark_starts: &self.buffers.0.mark_starts,
            mark_bytes: &self.buffers.0.mark_bytes,
            langs: self.langs,
            head: self.head,
        }
    }
}

/// The two lengths that make a record's ranges its own: its item's text and its expansions'.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Lens {
    item_len: u32,
    expanded_len: u32,
}

impl Lens {
    /// While a lowering builds its columns: a range made then is only encoded (its bounds),
    /// never read through a view.
    pub(crate) const BUILDING: Lens = Lens { item_len: u32::MAX, expanded_len: u32::MAX };

    fn of(item_len: usize, expanded_len: usize) -> Lens {
        // An item's text and its expansions are each under 4 GiB: the lowering's ranges are
        // `u32` pairs, checked on entry to lowering.
        Lens { item_len: idx(item_len), expanded_len: idx(expanded_len) }
    }
}

fn idx(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// A range of a lowering's record: of the item's own text, or past its length, of the text
/// of the macro expansions lowered in place after it.
///
/// It has no way to cut text: no `of`, `get`, `Index`, bounds or conversion to a plain
/// [`Range`]. The one door is [`ZirBodyView::text_at`], which reads the item's text or the
/// expansions' as the range says. So a reader that slices the item's text with a range past
/// its end (the bug class this type closes: a panic, or the wrong bytes) cannot be written;
/// there is nothing to test, because the method does not exist. A position for a diagnostic
/// is [`ZirBodyView::site`] (item-relative, rule 71) or [`ZirBodyView::item_relative`].
///
/// It carries the two lengths of the view that made it, so a view recognises a range of
/// another record ([`TextAt::OtherView`]) rather than reading it as its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BodyRange {
    start: u32,
    end: u32,
    lens: Lens,
}

impl BodyRange {
    pub(crate) const fn new(r: Range, lens: Lens) -> BodyRange {
        BodyRange { start: r.start, end: r.end, lens }
    }

    /// A range the lowering makes while it builds: encoded, never read.
    pub(crate) const fn building(r: Range) -> BodyRange {
        BodyRange::new(r, Lens::BUILDING)
    }

    /// Its bounds, for the lowering that builds the text (inside this crate only).
    pub const fn raw(self) -> Range {
        Range::new(self.start, self.end)
    }

    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }

    /// Its length in bytes.
    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    /// The range from the first's start to the later end of both; `None` for ranges of two
    /// records, or of the item and of an expansion (no text spans both).
    pub fn cover(self, other: BodyRange) -> Option<BodyRange> {
        let item = self.lens.item_len;
        let same_side = (self.end <= item) == (other.end <= item);
        (self.lens == other.lens && same_side).then(|| BodyRange {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
            lens: self.lens,
        })
    }

    /// Whether it is of the expansions' text, not the item's.
    pub const fn in_expansion(self) -> bool {
        self.end > self.lens.item_len
    }
}

/// Why [`ZirBodyView::text_at`] gave no text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextAt {
    /// The range was made by another record's view.
    OtherView(BodyRange),
    /// The range is not a text of this record (past its end, across the item's end, or off a
    /// character's boundary): a record whose bytes are wrong.
    Malformed(BodyRange),
    /// The row asked for is not in the record.
    Row(BadRow),
}

// The view reports the offending input range or column. UTF-8 offsets would
// be relative to the selected slice, not to the source of the body.
fn expansion_utf8(bytes: &[u8], malformed: TextAt) -> Result<&str, TextAt> {
    let Ok(text) = core::str::from_utf8(bytes) else { return Err(malformed) };
    Ok(text)
}

impl From<BadRow> for TextAt {
    fn from(b: BadRow) -> TextAt {
        TextAt::Row(b)
    }
}

/// The outer error argument of a syntactic `Result<T, E>` return type, before resolution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnResultError {
    NotResult,
    /// `Result<T, _>`.
    Inferred { ok: TypeId, err: TypeId },
    /// `Result<T, A | B>`.
    ExplicitUnion { ok: TypeId, err: TypeId },
    /// Any other error type, including nested inference in `Vec<_>`.
    Explicit { ok: TypeId, err: TypeId },
}

impl FnResultError {
    pub const fn is_inferred(self) -> bool {
        match self {
            Self::Inferred { .. } => true,
            Self::NotResult | Self::ExplicitUnion { .. } | Self::Explicit { .. } => false,
        }
    }

    pub const fn is_explicit_union(self) -> bool {
        match self {
            Self::ExplicitUnion { .. } => true,
            Self::NotResult | Self::Inferred { .. } | Self::Explicit { .. } => false,
        }
    }
}

fn type_argument(node: Node) -> Result<Option<TypeId>, BadRow> {
    Ok(match GenericArg::decode(node)? {
        GenericArg::Type(ty) => Some(ty),
        GenericArg::Lifetime(_) | GenericArg::Const(_) | GenericArg::AssocType { .. }
        | GenericArg::AssocConst { .. } | GenericArg::AssocBound { .. } => None,
    })
}

/// A lowering read from its in-memory columns, with the item's text
/// it was lowered from. Rows decode when asked; a row that is no form of its column is a
/// [`BadRow`]. Every range it gives is a [`BodyRange`], read through [`ZirBodyView::text_at`].
#[derive(Clone, Copy)]
pub struct ZirBodyView<'b> {
    item: &'b str,
    lens: Lens,
    pub exprs: &'b [Node],
    expr_ranges: &'b [Range],
    pub pats: &'b [Node],
    pat_ranges: &'b [Range],
    pub stmts: &'b [Node],
    pub types: &'b [Node],
    type_ranges: &'b [Range],
    type_scopes: &'b [u32],
    pub paths: &'b [Node],
    path_ranges: &'b [Range],
    pub rows: &'b [Node],
    row_ranges: &'b [Range],
    pub ids: &'b [u32],
    call_arg_labels: &'b [(u32, List)],
    pub names: &'b [u64],
    name_ranges: &'b [Range],
    synthetic_names: &'b [(NameIdx, usize, usize)],
    synthetic_text: &'b [u8],
    pub scopes: &'b [Node],
    consts: &'b [Range],
    pub unhandled: &'b [Node],
    pub diags: &'b [Node],
    pub value_reads: &'b [Node],
    pub cfg: &'b [Node],
    expanded: &'b [u8],
    expansion_calls: &'b [Range],
    pub expansion_keys: &'b [ContentId],
    expansion_starts: &'b [u32],
    mark_starts: &'b [u32],
    mark_bytes: &'b [u8],
    pub langs: u64,
    pub head: Head,
}

impl<'b> ZirBodyView<'b> {
    /// The item's text the body was lowered from.
    pub fn item(&self) -> &'b str {
        self.item
    }

    /// A frozen function definition checks its text up to the opening brace, and a static
    /// definition up to its initializer's equals sign. Consts and declarations check all text.
    pub fn fn_text_prefix(&self, detail: blaze_surface::ItemDetail) -> Result<Option<u32>, TextAt> {
        use blaze_surface::ItemDetail;
        let delimiter = match detail {
            ItemDetail::Fn { .. } => b'{',
            ItemDetail::Static { .. } => b'=',
            ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait
            | ItemDetail::TraitAlias | ItemDetail::Impl | ItemDetail::Const { .. }
            | ItemDetail::TypeAlias | ItemDetail::Mod { .. } | ItemDetail::Use { .. }
            | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. }
            | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef | ItemDetail::MacroCall { .. }
            | ItemDetail::Variant { .. } | ItemDetail::Field { .. } | ItemDetail::Error
            | ItemDetail::Unhandled { .. } => return Ok(None),
        };
        let Some(end) = self.head_opt(head::FN_TEXT_PREFIX) else {
            return Ok(None);
        };
        let offset = crate::wide(end);
        if self.item.as_bytes().get(offset) != Some(&delimiter) {
            return Err(TextAt::Malformed(self.range(Range::new(0, end))));
        }
        Ok(Some(end))
    }

    pub(crate) fn lens(&self) -> Lens {
        self.lens
    }

    fn range(&self, r: Range) -> BodyRange {
        BodyRange::new(r, self.lens)
    }

    /// The text at `r`: the item's own, or of an expansion lowered in place. Total: a range
    /// of another record, or one this record cannot hold, is refused, never a panic.
    pub fn text_at(&self, r: BodyRange) -> Result<&'b str, TextAt> {
        if r.lens != self.lens {
            return Err(TextAt::OtherView(r));
        }
        let malformed = TextAt::Malformed(r);
        let item = self.lens.item_len;
        if r.start > r.end {
            return Err(malformed);
        }
        if r.end <= item {
            let start = crate::wide(r.start);
            let end = crate::wide(r.end);
            return self.item.get(start..end).ok_or(malformed);
        }
        let start = crate::wide(r.start.checked_sub(item).ok_or(malformed)?);
        let end = crate::wide(r.end - item);
        let bytes = self.expanded.get(start..end).ok_or(malformed)?;
        expansion_utf8(bytes, malformed)
    }

    /// `r` as a range of the item's text; `None` inside an expansion, which has no position
    /// of its own in the item (rule 71: see [`ZirBodyView::site`]).
    pub fn item_relative(&self, r: BodyRange) -> Option<Range> {
        (r.lens == self.lens && r.start <= r.end && !r.in_expansion()).then(|| r.raw())
    }

    /// Where `r` is in the item, for a diagnostic: `r` itself, or the range of the outermost
    /// macro call whose expansion holds it. Item-relative (rule 71): a file position exists
    /// only when printed.
    pub fn site(&self, r: BodyRange) -> Result<Range, TextAt> {
        if r.lens != self.lens {
            return Err(TextAt::OtherView(r));
        }
        let item = self.lens.item_len;
        let at = r.raw();
        // A node of the item's text that ends with a macro call (`x.map_err(|e| format!(..))`)
        // ends where the call's expansion ends: its site runs to the outermost call's end.
        if at.start < item && at.end > item {
            let tail = self.outermost(Range::new(at.end - 1, at.end), r)?;
            return Ok(Range::new(at.start, tail.end.max(at.start)));
        }
        self.outermost(at, r)
    }

    /// [`ZirBodyView::site`] of a body macro call's finding range (body/by_name.rs
    /// `MacroFinding::at`: a range of this record's text, past the item's length when the call is
    /// in an expansion lowered after it). The one door from a finding's plain range to its place.
    pub fn call_site(&self, at: Range) -> Result<Range, TextAt> {
        self.site(BodyRange::new(at, self.lens))
    }

    /// `at`, or the range of the outermost macro call whose expansion holds it.
    fn outermost(&self, mut at: Range, r: BodyRange) -> Result<Range, TextAt> {
        let item = self.lens.item_len;
        // Each call precedes the text it generated. Never follow malformed
        // parent links beyond the nesting depth accepted by the feed.
        let mut before = self.expansion_calls.len();
        for _ in 0..=super::EXPANSION_DEPTH {
            if at.start > at.end || at.end.saturating_sub(item) > self.lens.expanded_len {
                return Err(TextAt::Malformed(r));
            }
            if at.end <= item {
                return Ok(at);
            }
            let offset = at.start.checked_sub(item).ok_or(TextAt::Malformed(r))?;
            let held = self.expansion_starts.partition_point(|s| *s <= offset);
            before = held
                .checked_sub(1)
                .filter(|&j| j < before)
                .ok_or(TextAt::Malformed(r))?;
            at = *self.expansion_calls.get(before).ok_or(TextAt::Malformed(r))?;
        }
        Err(TextAt::Malformed(r))
    }

    /// The text of the expansions lowered in place, after the item's own.
    pub(crate) fn expanded(&self) -> &'b [u8] {
        self.expanded
    }

    /// The read list of the expansions: each body macro call's range, beside
    /// [`ZirBodyView::expansion_keys`].
    pub fn expansion_calls(&self) -> impl Iterator<Item = BodyRange> + 'b {
        let lens = self.lens;
        self.expansion_calls.iter().map(move |r| BodyRange::new(*r, lens))
    }

    /// The anonymous constants' ranges, in order.
    pub fn consts(&self) -> impl Iterator<Item = BodyRange> + 'b {
        let lens = self.lens;
        self.consts.iter().map(move |r| BodyRange::new(*r, lens))
    }

    /// The ABI string's range of an `extern "abi"` item; `None` with no `extern` or `extern`
    /// alone.
    pub fn abi(&self) -> Option<BodyRange> {
        let start = self.head_opt(head::ABI)?;
        if start == NONE - 1 {
            return None;
        }
        Some(self.range(Range::new(start, *self.head.get(head::ABI + 1)?)))
    }

    fn ranged(&self, column: &'static str, all: &[Range], i: u32) -> Result<BodyRange, BadRow> {
        Ok(self.range(at(column, all, i)?))
    }

    pub fn expr_range(&self, e: ExprId) -> Result<BodyRange, BadRow> {
        self.ranged("expr_ranges", self.expr_ranges, e.0)
    }

    pub fn pat_range(&self, p: PatId) -> Result<BodyRange, BadRow> {
        self.ranged("pat_ranges", self.pat_ranges, p.0)
    }

    pub fn type_range(&self, t: TypeId) -> Result<BodyRange, BadRow> {
        self.ranged("type_ranges", self.type_ranges, t.0)
    }

    /// The lexical block active when the lowering wrote this type, including
    /// pathless types in expansions. Nested paths and expressions finish before
    /// their parents, so their ranges are not ordered by starting byte.
    pub fn type_scope(&self, t: TypeId) -> Result<Option<ScopeId>, TextAt> {
        Ok(unopt(at("type_scopes", self.type_scopes, t.0)?).map(ScopeId))
    }

    pub fn path_range(&self, p: PathIdx) -> Result<BodyRange, BadRow> {
        self.ranged("path_ranges", self.path_ranges, p.0)
    }

    /// The mark of the word the path `p` starts at (blaze-expand `BodyWord::mark`; drive.md,
    /// "A token keeps its mark"): `None` for a path of the item's own text or one whose first
    /// word no expansion marked. Where the path resolves is `crate::body::mark_site::site_of` of
    /// it. A mark row whose bytes are no mark is a [`BadRow`], never `None`.
    pub fn mark_of_path(
        &self,
        p: PathIdx,
    ) -> Result<Option<crate::body::mark_site::TextMark>, BadRow> {
        self.mark_at(at("path_ranges", self.path_ranges, p.0)?.start)
    }

    /// The mark of the word the expression `e` starts at, as [`ZirBodyView::mark_of_path`] for a
    /// path: `None` for an expression of the item's own text or one whose first word no
    /// expansion marked (a token as written at the call). A block's is the mark of its `{` (or
    /// of the `unsafe`, `async`, `const` or label before it, written by the same macro), so the
    /// edition its tail's temporaries follow (rustc region.rs `resolve_block`:
    /// `blk.span.edition()`).
    pub fn mark_of_expr(
        &self,
        e: ExprId,
    ) -> Result<Option<crate::body::mark_site::TextMark>, BadRow> {
        self.mark_at(at("expr_ranges", self.expr_ranges, e.0)?.start)
    }

    /// The mark of the word the pattern `p` starts at, as [`ZirBodyView::mark_of_expr`]: the edition
    /// its binding modes follow (rustc's pattern migration errors by the span of the `mut`,
    /// `ref` or `&` they name).
    pub fn mark_of_pat(
        &self,
        p: PatId,
    ) -> Result<Option<crate::body::mark_site::TextMark>, BadRow> {
        self.mark_at(at("pat_ranges", self.pat_ranges, p.0)?.start)
    }

    /// The mark of the word starting at `start`, if a word starts there and an expansion
    /// marked it.
    fn mark_at(&self, start: u32) -> Result<Option<crate::body::mark_site::TextMark>, BadRow> {
        use blaze_expand::origin_column::MARK;
        let Ok(i) = self.mark_starts.binary_search(&start) else { return Ok(None) };
        let bad = BadRow { column: "mark_bytes", tag: u16::MAX };
        let bytes = self.mark_bytes.chunks_exact(MARK).nth(i).ok_or(bad)?;
        crate::body::mark_site::TextMark::from_bytes(bytes).map(Some).ok_or(bad)
    }

    /// Each marked word that starts inside `r` (a range of this view): its start relative to
    /// `r`'s start, so a place in [`ZirBodyView::text_at`] of `r`, and its mark, ascending. What a copy
    /// of an expansion's text out of the record keeps its marks by (blaze-ladder front2
    /// locals.rs: a local item a call in the body wrote; [`crate::body::mark_site::column_of_copy`]).
    /// A range of another view is `TextAt::OtherView`; a mark row whose bytes are no mark a
    /// `TextAt::Row`.
    pub fn marks_in<'x>(
        &self,
        r: BodyRange,
    ) -> Result<Guarded<'x, cap::Vec<(u32, crate::body::mark_site::TextMark)>>, TextAt> using alloc: Alloc<'x> {
        use blaze_expand::origin_column::MARK;
        if r.lens != self.lens {
            return Err(TextAt::OtherView(r));
        }
        let raw = r.raw();
        let first = self.mark_starts.partition_point(|&s| s < raw.start);
        let past = self.mark_starts.partition_point(|&s| s < raw.end);
        let bad = TextAt::Row(BadRow { column: "mark_bytes", tag: u16::MAX });
        if past > self.mark_bytes.len() / MARK {
            return Err(bad);
        }
        let count = past.checked_sub(first).ok_or(bad)?;
        let mut out = guard(cap::Vec::<(u32, crate::body::mark_site::TextMark)>::with_capacity(count.min(1024)), alloc);
        for i in first..past {
            let bytes = self.mark_bytes.chunks_exact(MARK).nth(i).ok_or(bad)?;
            let mark = crate::body::mark_site::TextMark::from_bytes(bytes).ok_or(bad)?;
            let start = self.mark_starts.get(i).ok_or(bad)?.checked_sub(raw.start).ok_or(bad)?;
            out.push((start, mark));
        }
        Ok(out.freeze())
    }

    /// The concatenated UTF-8 text of all expansions appended to this view (`expansion_text(0..)`),
    /// paired with every mark row inside that buffer (offsets relative to the start of the
    /// expanded buffer). Returns `Ok(None)` when the view recorded no marked expansion tokens.
    pub fn expanded_marks<'x>(
        &self,
    ) -> Result<Option<(&'b str, Guarded<'x, cap::Vec<(u32, crate::body::mark_site::TextMark)>>)>, TextAt> using alloc: Alloc<'x> {
        use blaze_expand::origin_column::{MARK, TextMark};
        if self.mark_starts.is_empty() {
            return Ok(None);
        }
        let bad = TextAt::Row(BadRow { column: "mark_bytes", tag: u16::MAX });
        let exp_str = expansion_utf8(self.expanded, bad)?;
        let item_len = self.lens.item_len;
        let first = self.mark_starts.partition_point(|&s| s < item_len);
        if first == self.mark_starts.len() { return Ok(None); }
        if self.mark_starts.len() > self.mark_bytes.len() / MARK { return Err(bad); }
        let count = self.mark_starts.len() - first;
        let mut out = guard(cap::Vec::<(u32, TextMark)>::with_capacity(count.min(1024)), alloc);
        for (i, &start) in self.mark_starts.iter().enumerate().skip(first) {
            let rel = start.checked_sub(item_len).ok_or(bad)?;
            if rel >= self.lens.expanded_len { return Err(bad); }
            let bytes = self.mark_bytes.chunks_exact(MARK).nth(i).ok_or(bad)?;
            let mark = TextMark::from_bytes(bytes).ok_or(bad)?;
            out.push((rel, mark));
        }
        if out.is_empty() { Ok(None) } else { Ok(Some((exp_str, out.freeze()))) }
    }

    /// The concatenated UTF-8 text of all expansions appended to this view.
    pub fn expanded_text(&self) -> Result<&'b str, TextAt> {
        expansion_utf8(self.expanded, TextAt::Row(BadRow { column: "expanded", tag: u16::MAX }))
    }

    /// The range of the row at `i` of the `rows` column (a list's `start + k`).
    pub fn row_range(&self, i: u32) -> Result<BodyRange, BadRow> {
        self.ranged("row_ranges", self.row_ranges, i)
    }

    pub fn name_range(&self, n: NameIdx) -> Result<BodyRange, BadRow> {
        self.ranged("name_ranges", self.name_ranges, n.0)
    }

    /// A name as written (`r#` kept), or its spelling supplied by lowering.
    pub fn name_text(&self, n: NameIdx) -> Result<&'b str, TextAt> {
        let range = self.name_range(n)?;
        if !range.is_empty() { return self.text_at(range); }
        let Ok(i) = self.synthetic_names.binary_search_by_key(&n, |&(id, ..)| id) else {
            return self.text_at(range);
        };
        let bad = TextAt::Malformed(range);
        let &(_, start, end) = self.synthetic_names.get(i).ok_or(bad)?;
        let bytes = self.synthetic_text.get(start..end).ok_or(bad)?;
        core::str::from_utf8(bytes).map_err(|_| bad)
    }

    /// Looks up the written UTF-8 text (stripping any `r#` prefix) for a hashed [`Name`] if a
    /// non-empty spelling appears in this view's `names` column.
    pub fn name_text_of(&self, name: Name) -> Result<Option<&'b str>, TextAt> {
        for (i, &h) in self.names.iter().enumerate() {
            if h == name.0 {
                let Ok(idx) = u32::try_from(i) else { return Ok(None) };
                let text = self.name_text(NameIdx(idx))?;
                let stripped = text.strip_prefix("r#").unwrap_or(text);
                if !stripped.is_empty() && Name::of(stripped) == name {
                    return Ok(Some(stripped));
                }
            }
        }
        Ok(None)
    }

    pub fn attr(&self, n: Node) -> Result<Attr, BadRow> {
        Attr::decode(n, self.lens)
    }

    /// Whether this variant carries a bare `#[cold]` marker.
    pub fn variant_is_cold(&self, variant: Variant) -> Result<bool, TextAt> {
        for &node in self.rows(variant.attrs)? {
            let attr = self.attr(node)?;
            if attr.meta == AttrMeta::Path && self.text_at(attr.path)?.trim() == "cold" {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn macro_call(&self, n: Node) -> Result<MacroCall, BadRow> {
        MacroCall::decode(n, self.lens)
    }

    pub fn format_args(&self, n: Node) -> Result<FormatArgs, BadRow> {
        FormatArgs::decode(n, self.lens)
    }

    pub fn fmt_piece(&self, n: Node) -> Result<FmtPiece, BadRow> {
        FmtPiece::decode(n, self.lens)
    }

    pub fn local_item(&self, n: Node) -> Result<LocalItem, BadRow> {
        LocalItem::decode(n, self.lens)
    }

    /// Positional parameter rows, including a receiver and excluding `using` capabilities.
    /// The body's PARAMS list still indexes pattern ids for body consumers.
    pub fn fn_param_rows(&self) -> Option<List> {
        if self.head_opt(head::SYNTAX)? != u32::from(u16::from(parser::SyntaxKind::FN)) {
            return None;
        }
        let mut list = match self.head_opt(head::MODE)? {
            0 => self.list(head::PARAMS),
            1 => self.list(head::BODY_PARAM_ROWS),
            2.. => return None,
        };
        let Ok(rows) = self.rows(list) else { return None };
        let mut positional = 0u32;
        for &row in rows {
            let Ok(param) = crate::body::Param::decode(row) else { return None };
            if param.is_using {
                break;
            }
            positional = positional.checked_add(1)?;
        }
        list.len = positional;
        Some(list)
    }

    /// Source of a parameter default in either a signature or a body.
    /// Defaults are independent of the callee's executable expression tree.
    pub fn param_default(&self, param: crate::body::ParamIdx) -> Option<BodyRange> {
        let Ok(row) = self.row(param) else { return None };
        let Ok(decoded) = crate::body::Param::decode(row) else { return None };
        if !decoded.flags.contains(crate::body::ParamFlags::HAS_DEFAULT) {
            return None;
        }
        let Ok(Pat::Bind { name, .. }) = self.pat(decoded.pat?) else { return None };
        if self.name(name).is_err() || decoded.ty.is_some_and(|ty| self.ty(ty).is_err()) {
            return None;
        }
        let Ok(range) = self.const_range(ConstIdx(row.c)) else { return None };
        (!range.is_empty() && self.text_at(range).is_ok()).then_some(range)
    }

    pub fn view_clause(&self, r: RowIdx) -> Result<ViewClause, BadRow> {
        ViewClause::decode(self.row(r)?)
    }

    pub fn view_field(&self, n: Node) -> Result<ViewField, BadRow> {
        ViewField::decode(n)
    }

    pub fn effect_row(&self, r: RowIdx) -> Result<EffectRowRef, BadRow> {
        let node = self.row(r)?;
        let row = EffectRowRef::decode(node)?;
        let mut tail = false;
        for &entry in self.rows(row.entries)? {
            let effect = self.effect_entry(entry)?;
            if tail {
                return Err(BadRow { column: "effect row tail", tag: node.tag });
            }
            self.name(effect.name)?;
            tail = effect.kind == crate::body::EffectEntryKind::RowVar;
        }
        if row.is_var && !tail {
            return Err(BadRow { column: "effect row variable", tag: node.tag });
        }
        Ok(row)
    }

    pub fn effect_entry(&self, n: Node) -> Result<EffectEntry, BadRow> {
        EffectEntry::decode(n)
    }

    /// Capture on a callable type. A bare fn pointer yields `Some(CallableCapture::None)`.
    /// Non-callable and malformed rows yield `None`.
    pub fn fn_ptr_capture(&self, ty: TypeId) -> Option<CallableCapture> {
        let Ok(node) = at("types", self.types, ty.0) else { return None };
        let Ok(TypeRef::FnPtr { params, ret, effects, .. }) = TypeRef::decode(node, self.lens)
        else { return None };
        let Ok(parameters) = self.rows(params) else { return None };
        for &row in parameters {
            let Ok(param) = crate::body::Param::decode(row) else { return None };
            if !param.variadic || param.ty.is_some() {
                let Some(param_ty) = param.ty else { return None };
                if self.ty(param_ty).is_err() {
                    return None;
                }
            }
        }
        if ret.is_some_and(|t| self.ty(t).is_err())
            || effects.is_some_and(|id| self.effect_row(id).is_err())
        {
            return None;
        }
        CallableCapture::decode(node.flags)
    }

    /// Effect row attached to a parenthesized path segment like `FnMut(A) -> B / e`.
    /// Pass a segment from [`Self::segments`]. Ordinary segments have no row.
    pub fn callable_path_effect_row(&self, segment: Node) -> Result<Option<EffectRowRef>, BadRow> {
        Segment::decode(segment)?;
        let Some(index) = unopt(segment.f) else { return Ok(None) };
        let row = self.effect_row(RowIdx(index))?;
        if !row.is_slash {
            return Err(BadRow { column: "callable path effects", tag: segment.tag });
        }
        Ok(Some(row))
    }

    /// Explicit `/` or `!` effect row on a `fn` signature, if present.
    pub fn fn_effect_row(&self) -> Result<Option<EffectRowRef>, BadRow> {
        match self.head_opt(head::EFFECT_ROW) {
            Some(r) => self.effect_row(RowIdx(r)).map(Some),
            None => Ok(None),
        }
    }

    /// Classify the written return type of a function signature without resolving aliases.
    /// Recognizes bare `Result`, `bstd::Result`, and the `result::Result` paths in core, std and bstd.
    pub fn fn_result_error(&self) -> Result<FnResultError, TextAt> {
        if self.head_opt(head::MODE) != Some(0)
            || self.head_opt(head::SYNTAX) != Some(u32::from(u16::from(parser::SyntaxKind::FN)))
        {
            return Ok(FnResultError::NotResult);
        }
        let Some(ret) = self.head_opt(head::TY) else { return Ok(FnResultError::NotResult) };
        let path = match self.ty(TypeId(ret))? {
            TypeRef::Path(idx) => self.path(idx)?,
            TypeRef::Ref { .. } | TypeRef::OutRef { .. } | TypeRef::Ptr { .. }
            | TypeRef::Tuple(_) | TypeRef::Array { .. } | TypeRef::Slice(_) | TypeRef::FnPtr { .. }
            | TypeRef::Dyn(_) | TypeRef::Impl(_) | TypeRef::Never | TypeRef::Infer
            | TypeRef::Macro(_) | TypeRef::For { .. } | TypeRef::Pat { .. } | TypeRef::Record(_)
            | TypeRef::Union(_) | TypeRef::InRegion { .. } | TypeRef::Refined { .. }
            | TypeRef::Error => return Ok(FnResultError::NotResult),
        };
        if path.lang.is_some() {
            return Ok(FnResultError::NotResult);
        }
        let Some((&last, prefix)) = self.rows(path.segments)?.split_last() else {
            return Ok(FnResultError::NotResult);
        };
        let result = Segment::decode(last)?;
        if !result.has_args || self.result_ident(result)? != Some("Result") {
            return Ok(FnResultError::NotResult);
        }
        let valid_prefix = match prefix {
            [] => !path.absolute,
            [root] => self.result_prefix_name(Segment::decode(*root)?, result)? == Some("bstd"),
            [root, module] => {
                let root = Segment::decode(*root)?;
                let module = Segment::decode(*module)?;
                matches!(self.result_prefix_name(root, module)?, Some("core" | "std" | "bstd"))
                    && self.result_prefix_name(module, result)? == Some("result")
            }
            [_, _, _, ..] => false,
        };
        if !valid_prefix {
            return Ok(FnResultError::NotResult);
        }
        let &[first, second] = self.rows(result.args)? else {
            return Ok(FnResultError::NotResult);
        };
        let (Some(ok), Some(err)) = (type_argument(first)?, type_argument(second)?) else {
            return Ok(FnResultError::NotResult);
        };
        let _ = self.ty(ok)?;
        Ok(match self.ty(err)? {
            TypeRef::Infer => FnResultError::Inferred { ok, err },
            TypeRef::Union(_) => FnResultError::ExplicitUnion { ok, err },
            TypeRef::Path(_) | TypeRef::Ref { .. } | TypeRef::OutRef { .. } | TypeRef::Ptr { .. }
            | TypeRef::Tuple(_) | TypeRef::Array { .. } | TypeRef::Slice(_) | TypeRef::FnPtr { .. }
            | TypeRef::Dyn(_) | TypeRef::Impl(_) | TypeRef::Never | TypeRef::Macro(_)
            | TypeRef::For { .. } | TypeRef::Pat { .. } | TypeRef::Record(_)
            | TypeRef::InRegion { .. } | TypeRef::Refined { .. } | TypeRef::Error => {
                FnResultError::Explicit { ok, err }
            }
        })
    }

    fn result_prefix_name(&self, segment: Segment, next: Segment) -> Result<Option<&'b str>, TextAt> {
        use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

        if segment.has_args || segment.args.len != 0 {
            return Ok(None);
        }
        // Lowering flattens both `.` and `::`. Synthetic names have empty ranges
        // and no written separator. Expanded names use the view's expansion text.
        let (Some(left), Some(right)) = (segment.name, next.name) else { return Ok(None) };
        let left = self.name_range(left)?;
        let right = self.name_range(right)?;
        if !left.is_empty() && !right.is_empty() {
            let gap = self.text_at(self.range(Range::new(left.end, right.start)))?;
            if gap != "::" {
                let trivia = |kind| matches!(kind,
                    TokenKind::Whitespace | TokenKind::LineComment { .. }
                    | TokenKind::BlockComment { terminated: true, .. }
                );
                let mut kinds = tokenize(gap, FrontmatterAllowed::No, Cpu::BASELINE).map(|t| t.kind);
                if kinds.find(|&kind| !trivia(kind)) != Some(TokenKind::Colon)
                    || kinds.next() != Some(TokenKind::Colon) || !kinds.all(trivia)
                {
                    return Ok(None);
                }
            }
        }
        self.result_ident(segment)
    }

    fn result_ident(&self, segment: Segment) -> Result<Option<&'b str>, TextAt> {
        match segment.kind {
            SegKind::Ident => {}
            SegKind::SelfMod | SegKind::Super | SegKind::Crate | SegKind::SelfTy
            | SegKind::DollarCrate | SegKind::Anchor => return Ok(None),
        }
        if segment.parenthesized || segment.return_notation {
            return Ok(None);
        }
        let Some(name) = segment.name else { return Ok(None) };
        let text = self.name_text(name)?;
        Ok(Some(text.strip_prefix("r#").unwrap_or(text)))
    }

    pub fn refinement_pred(&self, r: RowIdx) -> Result<RefinementPred, BadRow> {
        RefinementPred::decode(self.row(r)?, self.lens)
    }

    /// ZirBody verified state machine summary for a `machine Name { ... }` item, if present.
    pub fn machine_item(&self) -> Result<Option<MachineItem>, BadRow> {
        match self.head_opt(head::MACHINE) {
            Some(r) => MachineItem::decode(self.row(RowIdx(r))?).map(Some),
            None => Ok(None),
        }
    }

    pub fn machine_state(&self, n: Node) -> Result<MachineState, BadRow> {
        MachineState::decode(n)
    }

    pub fn machine_transition(&self, n: Node) -> Result<MachineTransition, BadRow> {
        MachineTransition::decode(n)
    }

    /// Optional trait delegation expression slice (`by <expr>`) on an `impl` signature.
    pub fn delegate_expr(&self) -> Option<&'b str> {
        let start = self.head_opt(head::DELEGATE)?;
        let end = self.head_opt(head::DELEGATE + 1)?;
        self.text_at(self.range(Range::new(start, end))).ok()
    }
}

fn at<T: Copy>(column: &'static str, all: &[T], i: u32) -> Result<T, BadRow> {
    let bad = BadRow { column, tag: u16::MAX };
    all.get(crate::wide(i)).copied().ok_or(bad)
}

fn slice<'b, T>(column: &'static str, all: &'b [T], l: List) -> Result<&'b [T], BadRow> {
    let bad = BadRow { column, tag: u16::MAX };
    let start = crate::wide(l.start);
    let len = crate::wide(l.len);
    let end = start.checked_add(len).ok_or(bad)?;
    all.get(start..end).ok_or(bad)
}

/// The written parts of `scrutinee is pat`, independent of its lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IsPatternExpr {
    pub scrutinee: ExprId,
    pub pat: PatId,
    pub in_condition_chain: bool,
}

impl<'b> ZirBodyView<'b> {
    /// Check provenance, both child references and the synthetic arm shape.
    /// Ordinary lets and matches never report `is` even with identical children.
    pub fn is_pattern_expr(&self, expr: ExprId) -> Option<IsPatternExpr> {
        use super::form::{Arm, IS_PATTERN, Lit};

        let row = self.exprs.get(crate::wide(expr.0))?;
        if row.flags & IS_PATTERN == 0 {
            return None;
        }
        let Ok(value) = Expr::decode(*row) else { return None };
        let parts = if let Expr::Let { pat, init } = value {
            IsPatternExpr { scrutinee: init, pat, in_condition_chain: true }
        } else if let Expr::Match { scrutinee, arms, .. } = value {
            let Ok([a, b]) = self.rows(arms) else { return None };
            let (Ok(yes), Ok(no)) = (Arm::decode(*a), Arm::decode(*b)) else { return None };
            if yes.body.0 >= expr.0 || no.body.0 >= expr.0
                || yes.guard.is_some() || no.guard.is_some()
                || yes.encode() != *a || no.encode() != *b
                || *self.pats.get(crate::wide(no.pat.0))? != Pat::Wild.encode()
                || *self.exprs.get(crate::wide(yes.body.0))? != Expr::Lit(Lit::Bool(true)).encode()
                || *self.exprs.get(crate::wide(no.body.0))? != Expr::Lit(Lit::Bool(false)).encode()
            {
                return None;
            }
            IsPatternExpr { scrutinee, pat: yes.pat, in_condition_chain: false }
        } else {
            return None;
        };
        if parts.scrutinee.0 >= expr.0 || matches!(self.expr(parts.scrutinee), Err(_) | Ok(Expr::Missing))
            || matches!(self.pat(parts.pat), Err(_) | Ok(Pat::Missing))
        {
            return None;
        }
        Some(parts)
    }

    pub fn expr(&self, e: ExprId) -> Result<Expr, BadRow> {
        Expr::decode(at("exprs", self.exprs, e.0)?)
    }

    pub fn pat(&self, p: PatId) -> Result<Pat, BadRow> {
        Pat::decode(at("pats", self.pats, p.0)?)
    }

    pub fn stmt(&self, s: StmtId) -> Result<Stmt, BadRow> {
        Stmt::decode(at("stmts", self.stmts, s.0)?)
    }

    pub fn ty(&self, t: TypeId) -> Result<TypeRef, BadRow> {
        TypeRef::decode(at("types", self.types, t.0)?, self.lens)
    }

    /// Literal members in source order. Their positions count ordinary types
    /// too, so callers can interleave them with the ids of [`TypeRef::Union`].
    pub fn union_literal_members(
        &self,
        ty: TypeId,
    ) -> Result<impl ExactSizeIterator<Item = Result<UnionLiteral, BadRow>> + 'b, BadRow> {
        let node = at("types", self.types, ty.0)?;
        let bad = BadRow { column: "union literals", tag: node.tag };
        let TypeRef::Union(types) = TypeRef::decode(node, self.lens)? else { return Err(bad) };
        let ids = self.ids(types)?;
        let members = List { start: node.c, len: node.d };
        let rows = self.rows(members)?;
        let ranges = slice("row_ranges", self.row_ranges, members)?;
        let union = self.type_range(ty)?.raw();
        let lens = self.lens;
        let mut next = 0;
        let mut start = union.start;
        Ok(rows.iter().zip(ranges).enumerate().map(move |(i, (&row, &range))| {
            let member = UnionLiteral::decode(row, BodyRange::new(range, lens))?;
            let preceding = crate::wide(member.position).checked_sub(i).ok_or(bad)?;
            if preceding > ids.len() || member.position < next
                || range.start < start || range.start >= range.end || range.end > union.end
            {
                return Err(bad);
            }
            next = member.position.checked_add(1).ok_or(bad)?;
            start = range.end;
            Ok(member)
        }))
    }

    pub fn path(&self, p: PathIdx) -> Result<PathRef, BadRow> {
        PathRef::decode(at("paths", self.paths, p.0)?)
    }

    /// Written or inferred variance for a type parameter. Other rows have no variance.
    pub fn generic_param_variance(&self, param: RowIdx) -> Option<TypeParamVariance> {
        let Ok(row) = self.row(param) else { return None };
        let Ok(GenericParam::Type { name, bounds, default, attrs }) = GenericParam::decode(row)
            else { return None };
        if self.name(name).is_err() || self.rows(bounds).is_err() || self.rows(attrs).is_err()
            || default.is_some_and(|ty| self.ty(ty).is_err())
        {
            return None;
        }
        TypeParamVariance::from_type_tag(row.flags)
    }

    pub fn row(&self, r: RowIdx) -> Result<Node, BadRow> {
        at("rows", self.rows, r.0)
    }

    pub fn rows(&self, l: List) -> Result<&'b [Node], BadRow> {
        slice("rows", self.rows, l)
    }

    pub fn ids(&self, l: List) -> Result<&'b [u32], BadRow> {
        slice("ids", self.ids, l)
    }

    /// Skip scanning calls when the whole body has no argument labels.
    pub fn has_call_arg_labels(&self) -> bool {
        !self.call_arg_labels.is_empty()
    }

    /// Rows of [`CallArgLabel`] in argument order for a call or method call.
    pub fn call_arg_labels(&self, args: List) -> List {
        // Empty lists can share their start with a later call.
        if args.len == 0 {
            return List::EMPTY;
        }
        let labels = self.call_arg_labels;
        let Ok(i) = labels.binary_search_by_key(&args.start, |&(start, _)| start) else {
            return List::EMPTY;
        };
        labels.get(i).map_or(List::EMPTY, |&(_, rows)| rows)
    }

    pub fn call_arg_label(&self, n: Node) -> Result<CallArgLabel, BadRow> {
        CallArgLabel::decode(n)
    }

    pub fn has_named_args(&self, args: List) -> bool {
        self.call_arg_labels(args).len != 0
    }

    /// Find a label by position in `ids(args)`, counting positional arguments too.
    pub fn call_arg_label_at(
        &self,
        args: List,
        arg_index: u32,
    ) -> Result<Option<CallArgLabel>, BadRow> {
        let mut rows = self.rows(self.call_arg_labels(args))?;
        loop {
            let (left, rest) = rows.split_at(rows.len() / 2);
            let Some((&node, right)) = rest.split_first() else { return Ok(None) };
            let label = self.call_arg_label(node)?;
            rows = match arg_index.cmp(&label.arg_index) {
                core::cmp::Ordering::Less => left,
                core::cmp::Ordering::Equal => return Ok(Some(label)),
                core::cmp::Ordering::Greater => right,
            };
        }
    }

    pub fn verification(&self) -> parser::VerificationEnabled {
        parser::VerificationEnabled::from_bool(self.head_opt(head::VERIFICATION) == Some(1))
    }

    pub fn fn_mode(&self) -> FnMode {
        super::machine::sig::fn_mode(self.head.get(head::FLAGS).copied().unwrap_or(NONE))
    }

    /// Hazard provenance of an unsafe function, in either lowering mode.
    pub fn fn_hazards(&self) -> Option<UnsafeHazards> {
        use super::machine::sig;
        let flags = self.head_opt(head::FLAGS)?;
        if self.head_opt(head::SYNTAX)? != u32::from(u16::from(parser::SyntaxKind::FN))
            || flags & (sig::SAFE | sig::UNSAFE) != sig::UNSAFE
        {
            return None;
        }
        UnsafeHazards::decode((flags & sig::HAZARD_MASK) >> sig::HAZARD_SHIFT)
    }

    /// Ordinary blocks and malformed rows have no unsafe provenance.
    pub fn block_hazards(&self, expr: ExprId) -> Option<UnsafeHazards> {
        let row = *self.exprs.get(crate::wide(expr.0))?;
        let Ok(Expr::Block { kind: crate::body::BlockKind::Unsafe, stmts, tail, scope }) =
            Expr::decode(row) else { return None };
        if self.scope(scope).is_err() || self.ids(stmts).is_err()
            || tail.is_some_and(|id| id == expr || self.expr(id).is_err())
        {
            return None;
        }
        UnsafeHazards::block_payload(row.e)
    }

    /// ZirBody `requires(...)` precondition expression ids for a function body.
    pub fn requires(&self) -> Result<&'b [u32], BadRow> {
        self.clause(head::REQUIRES)
    }

    /// ZirBody `ensures(...)` postcondition expression ids for a function body.
    pub fn ensures(&self) -> Result<&'b [u32], BadRow> {
        self.clause(head::ENSURES)
    }

    pub fn decreases(&self) -> Result<&'b [u32], BadRow> {
        self.clause(head::DECREASES)
    }

    pub fn recommends(&self) -> Result<&'b [u32], BadRow> {
        self.clause(head::RECOMMENDS)
    }

    fn clause(&self, word: usize) -> Result<&'b [u32], BadRow> {
        let l = self.list(word);
        if l.start == NONE || l.len == 0 {
            return Ok(&[]);
        }
        self.ids(l)
    }

    /// Return-value binding pattern for `ensures` (`-> (r: T)` or synthetic `result`), if any.
    pub fn ensures_ret(&self) -> Option<PatId> {
        self.head_opt(head::ENSURES_RET).map(PatId)
    }

    pub fn segments(&self, p: PathRef) -> Result<&'b [Node], BadRow> {
        self.rows(p.segments)
    }

    /// A name's hash, blaze-typeck's `Name`.
    pub fn name(&self, n: NameIdx) -> Result<u64, BadRow> {
        at("names", self.names, n.0)
    }

    pub fn const_range(&self, c: ConstIdx) -> Result<BodyRange, BadRow> {
        self.ranged("consts", self.consts, c.0)
    }

    pub fn scope(&self, s: ScopeId) -> Result<Scope, BadRow> {
        let scope = Scope::decode(at("scopes", self.scopes, s.0)?)?;
        // Scopes are appended on entry, before any of their children.
        if scope.parent.is_some_and(|parent| parent.0 >= s.0) {
            return Err(BadRow { column: "scopes", tag: u16::MAX });
        }
        Ok(scope)
    }

    /// Which text wrote the block scope `s`, and where its `{` is in it
    /// ([`crate::body::scope_origin`]).
    pub fn scope_origin(
        &self,
        s: ScopeId,
    ) -> Result<crate::body::scope_origin::ScopeOrigin, BadRow> {
        Ok(crate::body::scope_origin::ScopeOrigin::read(&at("scopes", self.scopes, s.0)?))
    }

    /// The text of expansion `j` alone: its words as appended, with the spaces between them.
    /// An offset of a [`crate::body::scope_origin::ScopeOrigin::Expansion`] or a
    /// [`crate::body::scope_origin::CallAt::Expansion`] is of this text.
    pub fn expansion_text(&self, j: u32) -> Result<&'b str, TextAt> {
        let bad = TextAt::Row(BadRow { column: "expansion_starts", tag: u16::MAX });
        let index = crate::wide(j);
        let start = crate::wide(*self.expansion_starts.get(index).ok_or(bad)?);
        let end = match self.expansion_starts.get(index.checked_add(1).ok_or(bad)?) {
            Some(&end) => crate::wide(end),
            None => self.expanded.len(),
        };
        let bytes = self.expanded.get(start..end).ok_or(bad)?;
        expansion_utf8(bytes, bad)
    }

    /// Where the call that made expansion `j` stands: in the item's own text, or in the text of
    /// the earlier expansion that wrote it. Expansions are appended whole and in order, so the
    /// text holding a byte past the item's is the last expansion starting at or before it:
    /// that is which appended text the call's bytes ARE, not a guess among calls. A call is
    /// read before the expansion it makes, so its writer's index is below `j`.
    pub fn expansion_call_at(&self, j: u32) -> Result<crate::body::scope_origin::CallAt, TextAt> {
        let bad = TextAt::Row(BadRow { column: "expansion_calls", tag: u16::MAX });
        super::expand::call_origin(self.lens.item_len, self.expansion_starts, self.expansion_calls, j).ok_or(bad)
    }

    pub fn unhandled(&self) -> impl Iterator<Item = Unhandled> + 'b {
        let lens = self.lens;
        self.unhandled.iter().map(move |n| Unhandled::decode(*n, lens))
    }

    pub fn diags(&self) -> impl Iterator<Item = Result<Diag, BadRow>> + 'b {
        let lens = self.lens;
        self.diags.iter().map(move |n| Diag::decode(*n, lens))
    }

    /// The identifier patterns' read list: each name asked of the world and its answer
    /// ([`crate::body::value_reads_hold`] asks them again).
    pub fn value_reads(
        &self,
    ) -> impl Iterator<Item = Result<(NameIdx, crate::body::ValueName), BadRow>> + 'b {
        // A row flagged `block_uses::BY_USES` is a question asked through a block's `use`s,
        // not the module's answer: `block_uses::reads_hold` reads those.
        self.value_reads.iter().filter(|n| n.flags & crate::body::block_uses::BY_USES == 0).map(
            |n| match crate::body::ValueName::of_code(n.tag) {
                Some(answer) => Ok((NameIdx(n.a), answer)),
                None => Err(BadRow { column: "value_reads", tag: n.tag }),
            },
        )
    }

    pub fn cfg_reads(&self) -> impl Iterator<Item = CfgRead> + 'b {
        self.cfg.iter().map(|n| CfgRead::decode(*n))
    }

    /// The lang items the body's desugarings name.
    pub fn langs(&self) -> impl Iterator<Item = LangItem> + 'b {
        let set = self.langs;
        LangItem::ALL.into_iter().filter(move |l| set & l.bit() != 0)
    }

    pub fn list(&self, word: usize) -> List {
        match self.head.get(word..) {
            Some([start, len, ..]) => List { start: *start, len: *len },
            Some([]) | Some([_]) | None => List::EMPTY,
        }
    }

    pub fn head_opt(&self, word: usize) -> Option<u32> {
        unopt(*self.head.get(word)?)
    }

    /// A body's root expression and its parameters' patterns.
    pub fn body(&self) -> Option<(ExprId, &'b [u32])> {
        let root = self.head_opt(head::ROOT)?;
        let Ok(params) = self.ids(self.list(head::PARAMS)) else { return None };
        Some((ExprId(root), params))
    }

    /// A lone type's root ([`crate::body::lower_type_text`]); `None` for any other record.
    pub fn type_root(&self) -> Option<TypeId> {
        if self.head_opt(head::MODE) != Some(3) {
            return None;
        }
        self.head_opt(head::TY).map(TypeId)
    }

    /// The item's visibility as written (`head::VIS`: a signature's; `Private` when none is
    /// written, and for a record with no item).
    pub fn vis(&self) -> Vis {
        self.item_visibility().map_or(Vis::Private, |(vis, _)| vis)
    }

    fn item_visibility(&self) -> Option<(Vis, bool)> {
        let [code, path, ..] = self.head.get(head::VIS..)? else { return None };
        let Ok(code) = u16::try_from(*code) else { return None };
        Vis::decode(code, *path)
    }

    /// Whether the item spells `pub(pkg)`. Lowering records this before stripping
    /// raw identifier prefixes. Both `pub(r#pkg)` and `pub(in pkg)` are path
    /// restrictions here. Use the outline for the missing `in` distinction.
    pub fn vis_is_pkg(&self) -> Option<bool> {
        let (vis, package) = self.item_visibility()?;
        self.checked_package(vis, package)
    }

    /// The same distinction for a field row, including tuple fields.
    pub fn field_vis_is_pkg(&self, n: Node) -> Option<bool> {
        let Ok((vis, package)) = crate::body::form::Field::visibility(n) else { return None };
        self.checked_package(vis, package)
    }

    fn checked_package(&self, vis: Vis, package: bool) -> Option<bool> {
        if let Vis::In(path) = vis {
            if self.path(path).is_err() {
                return None;
            }
        }
        Some(package)
    }

    /// Whether the item's own `cfg` turned it off.
    pub fn cfg_out(&self) -> bool {
        self.head_opt(head::CFG_OUT) == Some(1)
    }
}

#[cfg(test)]
mod tests {
    use super::{BadRow, Columns, FnResultError, GenericArg, TextAt, TypeId, head, idx};
    use crate::body::{
        Edition, NoModule, TestCfg, lower_body, lower_body_with_extensions, lower_signature,
        lower_signature_with_extensions,
    };
    use parser::Extensions;

    #[test]
    fn signature_metadata_rejects_mismatched_rows() -> Result<(), &'static str> {
        use crate::body::{CallableCapture, GenericParam, Param, RowIdx, TypeRef, NONE};

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f<'a, out T, comptime N: usize>(x: fn[move](T) = fallback) {}";
        let mut sig = lower_signature_with_extensions(src, Edition::E2024, Extensions::ALL_BLAZE, &mut TestCfg, alloc)
            .map_err(|_| "lower signature metadata")?;
        let param = RowIdx(sig.view().list(head::PARAMS).start);
        let row = sig.view().row(param).map_err(|_| "parameter row")?;
        let decoded = Param::decode(row).map_err(|_| "parameter")?;
        assert!(sig.view().param_default(param).is_some());
        assert_eq!(decoded.lifetime, None);
        for flags in [row.flags | 1, row.flags | 2, row.flags | (1 << 4)] {
            assert!(Param::decode(super::Node { flags, ..row }).is_err());
        }
        assert!(Param::decode(super::Node { c: NONE, ..row }).is_err());
        let slot = sig.columns.buffers.0.rows.get_mut(crate::wide(param.0)).ok_or("param")?;
        slot.c = NONE - 1;
        assert_eq!(sig.view().param_default(param), None);

        let ty = decoded.ty.ok_or("fn pointer")?;
        let Ok(TypeRef::FnPtr { params, .. }) = sig.view().ty(ty) else { return Err("fn pointer type") };
        assert_eq!(sig.view().fn_ptr_capture(ty), Some(CallableCapture::Move));
        let index = crate::wide(params.start);
        let slot = sig.columns.buffers.0.rows.get_mut(index).ok_or("pointer parameter")?;
        let original = slot.b;
        slot.b = NONE;
        assert_eq!(sig.view().fn_ptr_capture(ty), None);
        let slot = sig.columns.buffers.0.rows.get_mut(index).ok_or("pointer parameter")?;
        slot.b = NONE - 1;
        assert_eq!(sig.view().fn_ptr_capture(ty), None);
        sig.columns.buffers.0.rows.get_mut(index).ok_or("restore pointer parameter")?.b = original;
        assert_eq!(sig.view().fn_ptr_capture(ty), Some(CallableCapture::Move));
        let slot = sig.columns.buffers.0.types.get_mut(crate::wide(ty.0)).ok_or("type")?;
        slot.flags |= 1 << 14;
        assert!(sig.view().ty(ty).is_err());
        assert_eq!(sig.view().fn_ptr_capture(ty), None);

        let generics = sig.view().list(head::GENERICS);
        let lifetime = sig.view().row(RowIdx(generics.start)).map_err(|_| "lifetime row")?;
        assert!(matches!(GenericParam::decode(lifetime), Ok(GenericParam::Lifetime { .. })));
        assert!(GenericParam::decode(super::Node { flags: 1 << 8, ..lifetime }).is_err());
        let constant = RowIdx(generics.start.checked_add(2).ok_or("generic offset")?);
        let slot = sig.columns.buffers.0.rows.get_mut(crate::wide(constant.0)).ok_or("const")?;
        assert!(matches!(GenericParam::decode(*slot), Ok(GenericParam::Const { .. })));
        slot.flags |= 1 << 8;
        assert!(GenericParam::decode(*slot).is_err());
        assert_eq!(sig.view().generic_param_variance(constant), None);
        Ok(())
    }

    #[test]
    fn package_marker_requires_crate_visibility() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut sig = lower_signature_with_extensions(
            "pub(pkg) struct S(pub(pkg) u8);", Edition::E2024, Extensions::ALL_BLAZE, &mut TestCfg, alloc,
        ).map_err(|_| "lower package visibility")?;
        let view = sig.view();
        assert_eq!(view.vis_is_pkg(), Some(true));
        let &[mut field] = view.rows(view.list(head::FIELDS)).map_err(|_| "field rows")?
            else { return Err("expected one field") };
        assert_eq!(view.field_vis_is_pkg(field), Some(true));
        field.flags = (1 << 4) | 1;
        assert!(crate::body::Field::decode(field).is_err());
        assert_eq!(view.field_vis_is_pkg(field), None);
        sig.columns.head[head::VIS] = u32::from(field.flags);
        assert_eq!(sig.view().vis_is_pkg(), None);
        Ok(())
    }

    #[test]
    fn body_metadata_rejects_bad_hazards_and_is_arms() -> Result<(), &'static str> {
        use crate::body::{ExprId, machine::sig};

        let alloc = blaze_own::testing::heap().alloc();
        let src = "unsafe(ffi) fn f() { unsafe(ptr) { x is Some(v) } }";
        let mut body = lower_body_with_extensions(
            src, Edition::E2024, Extensions::ALL_BLAZE, &mut TestCfg, &mut NoModule, alloc,
        )
            .map_err(|_| "lower body metadata")?;
        let view = body.view();
        assert!(view.fn_hazards().is_some());
        let block = (0..idx(view.exprs.len())).map(ExprId)
            .find(|id| view.block_hazards(*id).is_some()).ok_or("unsafe block")?;
        let boolean = (0..idx(view.exprs.len())).map(ExprId)
            .find(|id| view.is_pattern_expr(*id).is_some()).ok_or("is match")?;
        let flags = view.head[head::FLAGS] & !sig::HAZARD_MASK;
        for invalid in [1, 0x100, 0x201, 0x300] {
            body.columns.head[head::FLAGS] = flags | (invalid << sig::HAZARD_SHIFT);
            assert_eq!(body.view().fn_hazards(), None);
            body.columns.buffers.0.exprs.get_mut(block.ix()).ok_or("block")?.e = invalid;
            assert!(body.view().expr(block).is_err());
            assert_eq!(body.view().block_hazards(block), None);
        }
        body.columns.buffers.0.exprs.get_mut(boolean.ix()).ok_or("match")?.c = 1;
        assert_eq!(body.view().is_pattern_expr(boolean), None);
        Ok(())
    }

    #[test]
    fn result_error_rejects_invalid_ok_type_id() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f() -> Result<u8, _> { todo!() }";
        let mut sig = lower_signature(src, Edition::E2024, &mut TestCfg, alloc)
            .map_err(|_| "lower signature")?;
        let Ok(FnResultError::Inferred { ok, .. }) = sig.view().fn_result_error() else {
            return Err("expected inferred error");
        };
        let valid = GenericArg::Type(ok).encode();
        let rows = &mut sig.columns.buffers.0.rows;
        let first = rows.iter_mut().find(|row| **row == valid).ok_or("missing ok argument")?;
        *first = GenericArg::Type(TypeId(u32::MAX)).encode();
        assert_eq!(
            sig.view().fn_result_error(),
            Err(TextAt::Row(BadRow { column: "types", tag: u16::MAX })),
        );
        Ok(())
    }

    #[test]
    fn delegation_reads_only_valid_view_ranges() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut columns = Columns::new_in(alloc);
        let text = "by self.inner";
        assert_eq!(columns.view(text).delegate_expr(), None);
        columns.head[head::DELEGATE] = 3;
        columns.head[head::DELEGATE + 1] = idx(text.len());
        assert_eq!(columns.view(text).delegate_expr(), Some("self.inner"));
        columns.head[head::DELEGATE + 1] += 1;
        assert_eq!(columns.view(text).delegate_expr(), None);
    }

    #[test]
    fn type_scope_tracks_nested_blocks_even_without_paths() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f() { let a: [u8; A]; { let b: [_; B]; } let c: [u8; C]; }";
        let body = lower_body(src, Edition::E2024, &mut TestCfg, &mut NoModule, alloc)
            .map_err(|_| "lower nested blocks")?;
        let view = body.view();
        let count = u32::try_from(view.types.len()).map_err(|_| "type count overflow")?;
        let scope_of = |written: &str| {
            for ty in (0..count).map(TypeId) {
                let range = view.type_range(ty).map_err(|_| "type range")?;
                if view.text_at(range).map_err(|_| "type text")? == written {
                    return view.type_scope(ty).map_err(|_| "scope row")?.ok_or("missing block");
                }
            }
            Err("missing written type")
        };
        let outer = scope_of("[u8; A]")?;
        let inner = view.scope(scope_of("[_; B]")?).map_err(|_| "inner block")?;
        assert_eq!(inner.parent, Some(outer));
        assert_eq!(scope_of("[u8; C]")?, outer);
        assert!(view.type_scope(TypeId(u32::MAX)).is_err());
        Ok(())
    }
}
